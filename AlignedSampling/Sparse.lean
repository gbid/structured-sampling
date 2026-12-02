import AlignedSampling.Lower

/-! A sharper positive-error minimax frontier when there is at most one
additional viable branch. The anchor and all branches are grammatical. -/
namespace AlignedSampling
open Finset MeasureTheory
noncomputable section
variable {ι Ω : Type*} [DecidableEq ι] [Fintype ι]

/-- The extra accepting prefix is absent or at the specified index. Its
queried value is 1. Other queried prefixes give 0. -/
def sparseOracle : Option ι → ι → ℝ
  | none => fun _ => 0
  | some i => Function.update (fun _ => 0) i 1

/-- r is b/(a+b); r < 1 is realizable with positive anchor mass. -/
def sparseTarget (r : ℝ) (world x : Option ι) : ℝ :=
  (if x = none then 1-r else 0) + (if x = world then r else 0)

/-- A finite-event definition of TV accuracy. -/
def sparseAccurate [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Program Ω ι (Option ι)) (r ε : ℝ) :=
  ∀ world (E : Finset (Option ι)),
    |∑ x ∈ E, (μ.real (OutputEvent A (sparseOracle world) x) - sparseTarget r world x)| ≤ ε

theorem sparse_lower [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Program Ω ι (Option ι)) (r ε : ℝ) (hA : sparseAccurate μ A r ε) :
    (Fintype.card ι : ℝ)*r - (Fintype.card ι + 1 : ℝ)*ε ≤
      distinctCost μ A (sparseOracle none) := by
  let base (i : ι) := μ.real (OutputEvent A (sparseOracle none) (some i))
  have hs : ∑ i, base i ≤ ε := by
    have hh := (abs_le.mp (hA none (Finset.univ.map Function.Embedding.some))).2
    simpa [base, sparseTarget] using hh
  have coord (i : ι) : r-ε ≤ μ.real (QueryEvent A (sparseOracle none) i) + base i := by
    have hh := (abs_le.mp (hA (some i) {some i})).1
    simp [sparseTarget] at hh
    have hz : Function.update (sparseOracle (ι := ι) none) i 0 = sparseOracle none := by
      ext j
      by_cases hj : j = i <;> simp [sparseOracle, Function.update, hj]
    have hm := (measureReal_mono (μ := μ)
      (endpoint_subset A (sparseOracle none) i 0 1 (some i))).trans (measureReal_union_le _ _)
    rw [hz] at hm
    change μ.real (OutputEvent A (sparseOracle (some i)) (some i)) ≤
      μ.real (QueryEvent A (sparseOracle none) i) + base i at hm
    linarith
  have totalBound := Finset.sum_le_sum (s := Finset.univ) (fun i _ => coord i)
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Finset.sum_add_distrib] at totalBound
  unfold distinctCost
  nlinarith

/-- The inspection component of the mixed sampler. Stop early at a mark. -/
def scan (w : ι → ℝ) : List ι → Option ι × ℕ
  | [] => (none, 0)
  | j :: js =>
    if w j = 1 then (some j, 1)
    else let tail := scan w js; (tail.1, tail.2 + 1)

omit [Fintype ι] in
theorem scan_zero (js : List ι) : scan (sparseOracle none) js = (none, js.length) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    change scan (fun _ => 0) js = _ at ih
    simp [scan, sparseOracle, ih]

omit [Fintype ι] in
theorem scan_mark (i : ι) (js : List ι) (hi : i ∈ js) :
    (scan (sparseOracle (some i)) js).1 = some i := by
  induction js with
  | nil => simp at hi
  | cons j js ih =>
    by_cases hj : j = i
    · simp [scan, sparseOracle, hj]
    · have htail : i ∈ js := (List.mem_cons.mp hi).resolve_left (Ne.symm hj)
      simpa [scan, sparseOracle, Function.update_of_ne hj] using ih htail

omit [DecidableEq ι] [Fintype ι] in
theorem scan_count (w : ι → ℝ) (js : List ι) : (scan w js).2 ≤ js.length := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    by_cases hj : w j = 1 <;> simp [scan, hj, ih]

omit [Fintype ι] in
/-- Untrusted advice can rank candidate prefixes. A true mark at rank k
costs exactly k reads during the inspection branch. -/
theorem scan_rank (i : ι) (before after : List ι) (h : i ∉ before) :
    scan (sparseOracle (some i)) (before ++ i :: after) = (some i, before.length + 1) := by
  induction before with
  | nil => simp [scan, sparseOracle]
  | cons j js ih =>
    have hj : j ≠ i := by rintro rfl; exact h (List.mem_cons_self ..)
    have ht : i ∉ js := fun hm => h (List.mem_cons_of_mem _ hm)
    have hh := ih ht
    simp only [sparseOracle] at hh
    simp [scan, sparseOracle, Function.update_of_ne hj, hh]

theorem scan_all (world : Option ι) :
    (scan (sparseOracle world) (Finset.univ : Finset ι).toList).1 = world := by
  cases world with
  | none => rw [scan_zero]
  | some i => exact scan_mark i _ (by simp)

theorem scan_baseline_cost :
    (scan (sparseOracle (ι := ι) none) Finset.univ.toList).2 = Fintype.card ι := by
  rw [scan_zero]
  simp

/-- With probability 1-r emit the anchor. Otherwise guess a uniform world
with probability g, or query every branch and return the actual world. -/
def sparseMix (r g : ℝ) (world x : Option ι) : ℝ :=
  (if x = none then 1-r else 0) + (if x = world then r*(1-g) else 0) +
    r*g/(Fintype.card ι + 1 : ℝ)

def sparseError (ι : Type*) [Fintype ι] (r g : ℝ) :=
  (Fintype.card ι : ℝ)*r*g/(Fintype.card ι + 1 : ℝ)

theorem sparse_event_formula (r g : ℝ) (world : Option ι) (E : Finset (Option ι)) :
    ∑ x ∈ E, (sparseMix r g world x - sparseTarget r world x) =
      (E.card : ℝ) * (r*g/(Fintype.card ι + 1 : ℝ)) -
      (if world ∈ E then r*g else 0) := by
  have he (x : Option ι) : sparseMix r g world x - sparseTarget r world x =
      r*g/(Fintype.card ι + 1 : ℝ) - (if x = world then r*g else 0) := by
    unfold sparseMix sparseTarget
    by_cases h : x = world <;> simp [h]
    ring
  simp_rw [he]
  simp [Finset.sum_sub_distrib]

theorem sparse_mix_TV (r g : ℝ) (hr : 0 ≤ r) (hg : 0 ≤ g)
    (world : Option ι) (E : Finset (Option ι)) :
    |∑ x ∈ E, (sparseMix r g world x - sparseTarget r world x)| ≤ sparseError ι r g := by
  rw [sparse_event_formula]
  let n : ℝ := Fintype.card ι
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hn1 : 0 < n+1 := by linarith
  have he0 : 0 ≤ (E.card : ℝ) := Nat.cast_nonneg _
  have he1 : (E.card : ℝ) ≤ n+1 := by
    have h := Finset.card_le_univ E
    simpa [n] using (show (E.card : ℝ) ≤ (Fintype.card (Option ι) : ℝ) by exact_mod_cast h)
  change |(E.card : ℝ)*(r*g/(n+1)) - (if world ∈ E then r*g else 0)| ≤ n*r*g/(n+1)
  have hk := mul_nonneg hr hg
  by_cases h : world ∈ E
  · have hl : 1 ≤ (E.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨world, h⟩
    simp only [h, ite_true]
    apply abs_le.mpr
    constructor
    · field_simp [hn1]
      nlinarith [mul_nonneg (sub_nonneg.mpr hl) hk]
    · field_simp [hn1]
      nlinarith [mul_nonneg (sub_nonneg.mpr he1) hk, mul_nonneg hn hk]
  · have hc : E.card < Fintype.card (Option ι) :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ E, fun he => h (he ▸ mem_univ world)⟩)
    have hle : (E.card : ℝ) ≤ n := by
      simp only [Fintype.card_option] at hc
      change (E.card : ℝ) ≤ (Fintype.card ι : ℝ)
      exact_mod_cast Nat.lt_succ_iff.mp hc
    simp only [h, ite_false, sub_zero, abs_of_nonneg (mul_nonneg he0 (div_nonneg hk hn1.le))]
    field_simp [hn1]
    nlinarith [mul_nonneg (sub_nonneg.mpr hle) hk]

theorem sparse_mix_attains (r g : ℝ) (hr : 0 ≤ r) (hg : 0 ≤ g) (world : Option ι) :
    |∑ x ∈ ({world} : Finset (Option ι)), (sparseMix r g world x - sparseTarget r world x)| =
      sparseError ι r g := by
  rw [sparse_event_formula]
  simp only [Finset.card_singleton, Nat.cast_one, one_mul, Finset.mem_singleton, ite_true]
  have h : r*g/(Fintype.card ι + 1 : ℝ) - r*g = -(sparseError ι r g) := by
    unfold sparseError
    field_simp
    ring
  rw [h, abs_neg, abs_of_nonneg]
  unfold sparseError
  positivity

omit [DecidableEq ι] in
theorem sparse_frontier (r g : ℝ) :
    (Fintype.card ι : ℝ) * (r*(1-g)) =
      (Fintype.card ι : ℝ)*r - (Fintype.card ι + 1 : ℝ)*sparseError ι r g := by
  unfold sparseError
  field_simp

omit [DecidableEq ι] in
/-- Choose the mixing coefficient for any requested error. The zero-query
regime begins at n*r/(n+1). -/
theorem sparse_budget [Nonempty ι] (r ε : ℝ) (hr : 0 < r) (hε : 0 ≤ ε) :
    ∃ g : ℝ, 0 ≤ g ∧ g ≤ 1 ∧ sparseError ι r g ≤ ε ∧
      (Fintype.card ι : ℝ)*(r*(1-g)) =
        max 0 ((Fintype.card ι : ℝ)*r - (Fintype.card ι + 1 : ℝ)*ε) := by
  let n : ℝ := Fintype.card ι
  have hn : 0 < n := by
    change (0 : ℝ) < (Fintype.card ι : ℝ)
    exact_mod_cast Fintype.card_pos (α := ι)
  have hn1 : 0 < n+1 := by linarith
  let cap := n*r/(n+1)
  have hc : 0 < cap := div_pos (mul_pos hn hr) hn1
  by_cases h : ε ≤ cap
  · have hg := div_nonneg hε hc.le
    have hg1 := (div_le_one hc).mpr h
    have he : sparseError ι r (ε/cap) = ε := by
      change n*r*(ε/(n*r/(n+1)))/(n+1) = ε
      field_simp
    refine ⟨ε/cap, hg, hg1, he.le, ?_⟩
    rw [sparse_frontier, he]
    apply (max_eq_right _).symm
    change 0 ≤ n*r-(n+1)*ε
    exact sub_nonneg.mpr (by simpa [mul_comm] using (le_div_iff₀ hn1).mp h)
  · refine ⟨1, zero_le_one, le_rfl, ?_, ?_⟩
    · simpa [sparseError, cap, n] using (le_of_not_ge h)
    · simp only [sub_self, mul_zero]
      apply (max_eq_left _).symm
      change n*r-(n+1)*ε ≤ 0
      exact sub_nonpos.mpr (by simpa [mul_comm] using (div_le_iff₀ hn1).mp (le_of_not_ge h))

end
end AlignedSampling
