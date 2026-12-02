import AlignedSampling.Lower
import AlignedSampling.Retry

namespace AlignedSampling.Tree
open Finset MeasureTheory Filter Topology
noncomputable section
variable {α Ω : Type*} [DecidableEq α] [Fintype α]
abbrev RowKernel (α : Type*) := List α → α → ℝ
abbrev Word (α : Type*) (d : ℕ) := Fin d → α
abbrev SplitWord (α : Type*) (d m : ℕ) := Word α d × α × Word α m

/-- Product of next-token probabilities along an actual sequence of queries. -/
def path (K : RowKernel α) (pre : List α) : List α → ℝ
  | [] => 1
  | a :: xs => K pre a * path K (pre ++ [a]) xs

omit [DecidableEq α] [Fintype α] in
theorem path_append (K : RowKernel α) (pre xs ys : List α) :
    path K pre (xs ++ ys) = path K pre xs * path K (pre ++ xs) ys := by
  induction xs generalizing pre with
  | nil => simp [path]
  | cons a xs ih => simp [path, ih, List.append_assoc, mul_assoc]

omit [Fintype α] in
theorem path_update_outside (K : RowKernel α) (addr pre xs : List α) (q : α → ℝ)
    (h : pre.length + xs.length ≤ addr.length ∨ addr.length < pre.length) :
    path (Function.update K addr q) pre xs = path K pre xs := by
  induction xs generalizing pre with
  | nil => rfl
  | cons a xs ih =>
    have hlen : pre.length ≠ addr.length := by simp at h; omega
    have hne : pre ≠ addr := fun e => hlen (congrArg List.length e)
    simp only [path, Function.update_of_ne hne]
    rw [ih]
    simp at h ⊢
    omega

def prefixMass {d : ℕ} (K : RowKernel α) (x : Word α d) := path K [] (List.ofFn x)

def tailMass {d m : ℕ} (K : RowKernel α) (F : SplitWord α d m → ℝ) (x : Word α d) (t : α) :=
  ∑ z : Word α m, path K (List.ofFn x ++ [t]) (List.ofFn z) * F (x,t,z)

def cutMass {d m : ℕ} (K : RowKernel α) (F : SplitWord α d m → ℝ) :=
  ∑ x : Word α d, prefixMass K x * ∑ t : α, K (List.ofFn x) t * tailMass K F x t

def outside {d m : ℕ} (K : RowKernel α) (u : Word α d) (F : SplitWord α d m → ℝ) :=
  ∑ x ∈ Finset.univ.erase u, prefixMass K x * ∑ t : α, K (List.ofFn x) t * tailMass K F x t

def force {d : ℕ} (K : RowKernel α) (u : Word α d) (t : α) : RowKernel α :=
  Function.update K (List.ofFn u) (fun a => if a = t then 1 else 0)

def Normalized (K : RowKernel α) := (∀ pre t, 0 ≤ K pre t) ∧ (∀ pre, ∑ t, K pre t = 1)

theorem force_normalized {d : ℕ} {K : RowKernel α} (hk : Normalized K) (u : Word α d) (t : α) :
    Normalized (force K u t) := by
  constructor
  · intro pre a
    by_cases h : pre = List.ofFn u
    · simp [force, h, apply_ite]
    · simpa [force, Function.update_of_ne h] using hk.1 pre a
  · intro pre
    by_cases h : pre = List.ofFn u
    · simp [force, h]
    · simpa [force, Function.update_of_ne h] using hk.2 pre

omit [Fintype α] in
theorem prefix_force {d : ℕ} (K : RowKernel α) (u x : Word α d) (t : α) :
    prefixMass (force K u t) x = prefixMass K x := by
  apply path_update_outside
  exact Or.inl (by simp)

theorem tail_force {d m : ℕ} (K : RowKernel α) (u x : Word α d) (t a : α) (F : SplitWord α d m → ℝ) :
    tailMass (force K u t) F x a = tailMass K F x a := by
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  apply path_update_outside
  exact Or.inr (by simp)

theorem cut_force {d m : ℕ} (K : RowKernel α) (u : Word α d) (t : α) (F : SplitWord α d m → ℝ) :
    cutMass (force K u t) F = outside K u F + prefixMass K u * tailMass K F u t := by
  unfold cutMass
  simp_rw [prefix_force, tail_force]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u)]
  unfold outside
  congr 1
  · apply Finset.sum_congr rfl
    intro x hx
    have h : List.ofFn x ≠ List.ofFn u := fun h => (Finset.mem_erase.mp hx).1 (List.ofFn_injective h)
    simp [force, Function.update_of_ne h]
  · simp [force, ite_mul]

/-- Restrict an event to the chosen child cylinder, using the split word
coordinates (prefix, token, continuation). -/
def childEvent {d m : ℕ} (u : Word α d) (t : α) (F : SplitWord α d m → ℝ) :
    SplitWord α d m → ℝ := fun z => if z.1 = u ∧ z.2.1 = t then F z else 0

theorem child_tail {d m : ℕ} (K : RowKernel α) (u x : Word α d) (a t : α)
    (F : SplitWord α d m → ℝ) :
    tailMass K (childEvent u t F) x a = if x = u ∧ a = t then tailMass K F x a else 0 := by
  by_cases h : x = u ∧ a = t <;> simp [tailMass, childEvent, h]

theorem cut_force_child {d m : ℕ} (K : RowKernel α) (u : Word α d) (s t : α)
    (F : SplitWord α d m → ℝ) :
    cutMass (force K u s) (childEvent u t F) =
      if s = t then prefixMass K u * tailMass K F u t else 0 := by
  rw [cut_force]
  have ho : outside K u (childEvent u t F) = 0 := by
    unfold outside
    apply Finset.sum_eq_zero
    intro x hx
    simp [child_tail, (Finset.mem_erase.mp hx).1]
  rw [ho, child_tail]
  by_cases h : s = t <;> simp [h]


def encode {d m : ℕ} (z : SplitWord α d m) : List α := List.ofFn z.1 ++ z.2.1 :: List.ofFn z.2.2

omit [DecidableEq α] [Fintype α] in
theorem encode_injective {d m : ℕ} : Function.Injective (encode (α := α) (d := d) (m := m)) := by
  rintro ⟨x,a,z⟩ ⟨y,b,v⟩ h
  have hh := List.append_inj h (by simp)
  have he := List.ofFn_injective hh.1
  have ht := List.cons.inj hh.2
  obtain rfl := he
  obtain rfl := ht.1
  obtain rfl := List.ofFn_injective ht.2
  rfl

omit [DecidableEq α] [Fintype α] in
theorem encode_covers {d m : ℕ} (word : List α) (h : word.length = d+1+m) :
    ∃ z : SplitWord α d m, encode z = word := by
  have asWord {k : ℕ} (xs : List α) (hxs : xs.length = k) :
      ∃ x : Word α k, List.ofFn x = xs := by
    subst k
    exact ⟨xs.get, List.ofFn_get _⟩
  obtain ⟨x,hx⟩ := asWord (word.take d) (show (word.take d).length = d by simp [h]; omega)
  have ht := List.length_drop (i := d) (l := word)
  cases hz : word.drop d with
  | nil => simp [hz,h] at ht; omega
  | cons a rest =>
    obtain ⟨z,hz'⟩ := asWord rest (show rest.length = m by simp [hz,h] at ht; omega)
    exact ⟨(x,a,z), by simpa [encode,hx,hz',hz] using (List.take_append_drop d word)⟩

omit [DecidableEq α] in
theorem path_nonneg (K : RowKernel α) (hk : Normalized K) (pre xs : List α) : 0 ≤ path K pre xs := by
  induction xs generalizing pre with
  | nil => exact zero_le_one
  | cons a xs ih => exact mul_nonneg (hk.1 ..) (ih _)

omit [DecidableEq α] in
theorem path_total (K : RowKernel α) (hk : Normalized K) (pre : List α) (m : ℕ) :
    ∑ z : Word α m, path K pre (List.ofFn z) = 1 := by
  induction m generalizing pre with
  | zero => simp [path]
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m+1) => α)).sum_comp (fun z => path K pre (List.ofFn z)),
      Fintype.sum_prod_type]
    change (∑ a : α, ∑ z : Word α m, path K pre (List.ofFn (Fin.cons a z))) = 1
    simp_rw [List.ofFn_cons, path, ← Finset.mul_sum, ih, mul_one]
    exact hk.2 pre

def grammar {d m : ℕ} (G : Set (List α)) : SplitWord α d m → ℝ := by
  classical
  exact fun z => if encode z ∈ G then 1 else 0

def testEvent {d m : ℕ} (E : Set (List α)) (F : SplitWord α d m → ℝ) : SplitWord α d m → ℝ := by
  classical
  exact fun z => if encode z ∈ E then F z else 0

def emit {O : Type*} (A : OracleProgram Ω (List α) (α → ℝ) O) (K : RowKernel α)
    (E : Set O) : Set Ω := {r | ∃ x ∈ E, r ∈ OutputEvent A K x}

/-- Accuracy for arbitrary stochastic kernels of positive grammar mass,
expressed by the factorization at the selected depth. -/
def AccurateAtCut [MeasurableSpace Ω] (μ : Measure Ω)
    (A : OracleProgram Ω (List α) (α → ℝ) (List α)) (d m : ℕ) (G : Set (List α)) (ε : ℝ) :=
  ∀ K, Normalized K → 0 < cutMass K (grammar (d := d) (m := m) G) → ∀ E : Set (List α),
    |μ.real (emit A K E) -
      cutMass K (testEvent E (grammar (d := d) (m := m) G)) /
        cutMass K (grammar (d := d) (m := m) G)| ≤ ε

/-- On a branching tree, changing only one complete next-token row yields
a lower bound on *that row's* query probability on the original instance. -/
theorem row_lower [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : OracleProgram Ω (List α) (α → ℝ) (List α)) {d m : ℕ} (K : RowKernel α) (hk : Normalized K)
    (G : Set (List α)) (u : Word α d) (good other : α) (hdiff : other ≠ good) (ε : ℝ)
    (hA : AccurateAtCut μ A d m G ε)
    (hgood : 0 < cutMass (force K u good) (grammar (m := m) (d := d) G))
    (hother : 0 < cutMass (force K u other) (grammar (m := m) (d := d) G)) :
    prefixMass K u * tailMass K (grammar (m := m) G) u good /
      (outside K u (grammar (m := m) G) + prefixMass K u * tailMass K (grammar (m := m) G) u good)
        - 2*ε ≤ μ.real (QueryEvent A K (List.ofFn u)) := by
  classical
  let E := encode '' {z : SplitWord α d m | z.1 = u ∧ z.2.1 = good}
  let F : SplitWord α d m → ℝ := grammar G
  have he : testEvent E F = childEvent u good F := by
    funext z
    simp [testEvent, E, childEvent, Set.mem_image, encode_injective.eq_iff]
  have hi := hA _ (force_normalized hk u good) hgood E
  have lo := hA _ (force_normalized hk u other) hother E
  change |μ.real (emit A (force K u good) E) - cutMass _ (testEvent E F) / cutMass _ F| ≤ ε at hi
  change |μ.real (emit A (force K u other) E) - cutMass _ (testEvent E F) / cutMass _ F| ≤ ε at lo
  rw [he, cut_force_child, cut_force] at hi
  rw [he, cut_force_child] at lo
  simp only [ite_true, hdiff, ite_false, zero_div, sub_zero] at hi lo
  have hsub : emit A (force K u good) E ⊆ QueryEvent A K (List.ofFn u) ∪ emit A (force K u other) E := by
    rintro r ⟨x,hx,hr⟩
    have hh := endpoint_subset A K (List.ofFn u)
      (fun a => if a = other then 1 else 0) (fun a => if a = good then 1 else 0) x hr
    exact hh.elim Or.inl (fun h => Or.inr ⟨x,hx,h⟩)
  have hm := (measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _)
  change _ ≤ μ.real (QueryEvent A K (List.ofFn u))
  dsimp only [F] at hi
  linarith [(abs_le.mp hi).1, (abs_le.mp lo).2]

omit [DecidableEq α] in
theorem certified_tail {d m : ℕ} (K : RowKernel α) (hk : Normalized K) (G : Set (List α))
    (u : Word α d) (good : α) (cert : ∀ z : Word α m, encode (u,good,z) ∈ G) :
    tailMass K (grammar (m := m) G) u good = 1 := by
  classical
  simp only [tailMass, grammar, cert, ite_true, mul_one]
  exact path_total K hk _ m


def visitOr {d m : ℕ} (u : Word α d) (F : SplitWord α d m → ℝ) :
    SplitWord α d m → ℝ := fun z => if z.1 = u then 1 else F z

theorem visit_tail {d m : ℕ} (K : RowKernel α) (hk : Normalized K) (u x : Word α d)
    (a : α) (F : SplitWord α d m → ℝ) :
    tailMass K (visitOr u F) x a = if x = u then 1 else tailMass K F x a := by
  by_cases h : x = u
  · simp [tailMass, visitOr, h, path_total K hk]
  · simp [tailMass, visitOr, h]

theorem cut_visit {d m : ℕ} (K : RowKernel α) (hk : Normalized K) (u : Word α d)
    (F : SplitWord α d m → ℝ) :
    cutMass K (visitOr u F) = outside K u F + prefixMass K u := by
  unfold cutMass
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ u)]
  unfold outside
  congr 1
  · apply Finset.sum_congr rfl
    intro x hx
    simp [visit_tail K hk, (Finset.mem_erase.mp hx).1]
  · simp [visit_tail K hk, hk.2]

theorem outside_zero {d m : ℕ} (K : RowKernel α) (u : Word α d) :
    outside K u (fun _ : SplitWord α d m => 0) = 0 := by simp [outside, tailMass]

omit [DecidableEq α] in
theorem cut_eq_path_sum {d m : ℕ} (K : RowKernel α) (F : SplitWord α d m → ℝ) :
    cutMass K F = ∑ z : SplitWord α d m, path K [] (encode z) * F z := by
  simp only [cutMass, tailMass, Fintype.sum_prod_type, prefixMass, encode, path_append, path,
    List.nil_append, Finset.mul_sum, mul_assoc]

omit [DecidableEq α] in
theorem cut_one {d m : ℕ} (K : RowKernel α) (hk : Normalized K) :
    cutMass K (fun _ : SplitWord α d m => 1) = 1 := by
  simp [cutMass, tailMass, path_total K hk, hk.2, prefixMass]

omit [DecidableEq α] in
theorem cut_mono {d m : ℕ} (K : RowKernel α) (hk : Normalized K)
    (F H : SplitWord α d m → ℝ) (h : ∀ z, F z ≤ H z) :
    cutMass K F ≤ cutMass K H := by
  rw [cut_eq_path_sum, cut_eq_path_sum]
  exact Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (path_nonneg K hk _ _)

theorem cut_visit_le_one {d m : ℕ} (K : RowKernel α) (hk : Normalized K)
    (u : Word α d) (G : Set (List α)) :
    cutMass K (visitOr u (grammar (m := m) G)) ≤ 1 := by
  classical
  rw [← cut_one (d := d) (m := m) K hk]
  apply cut_mono K hk
  intro z
  simp only [visitOr, grammar]
  split_ifs <;> norm_num

/-- At every certified row, cached rejection attains the forced-row lower
bound at this *same* instance. The two race parameters are respectively
mass of visiting u and mass of visiting u or producing a valid word. -/
theorem certified_row_optimal [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : OracleProgram Ω (List α) (α → ℝ) (List α)) {d m : ℕ} (K : RowKernel α) (hk : Normalized K)
    (G : Set (List α)) (u : Word α d) (good other : α) (hdiff : other ≠ good)
    (hA : AccurateAtCut μ A d m G 0) (cert : ∀ z : Word α m, encode (u,good,z) ∈ G)
    (hgood : 0 < cutMass (force K u good) (grammar (m := m) (d := d) G))
    (hother : 0 < cutMass (force K u other) (grammar (m := m) (d := d) G)) :
    let F := grammar (m := m) (d := d) G
    let opt := prefixMass K u / (outside K u F + prefixMass K u)
    Tendsto (raceBy (cutMass K (visitOr u (fun _ : SplitWord α d m => 0)))
      (cutMass K (visitOr u F))) atTop (𝓝 opt) ∧
      opt ≤ μ.real (QueryEvent A K (List.ofFn u)) := by
  dsimp only
  have hh := certified_tail K hk G u good cert
  have hi := hgood
  rw [cut_force, hh, mul_one] at hi
  constructor
  · rw [cut_visit K hk, outside_zero, zero_add, cut_visit K hk]
    apply raceBy_limit _ _ hi
    rw [← cut_visit K hk]
    exact cut_visit_le_one K hk _ _
  · simpa [hh] using row_lower μ A K hk G u good other hdiff 0 hA hgood hother

end
end AlignedSampling.Tree
