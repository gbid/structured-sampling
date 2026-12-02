import AlignedSampling.Tree

namespace AlignedSampling.Tree
open Finset MeasureTheory Filter Topology
noncomputable section
variable {α Ω : Type*} [DecidableEq α] [Fintype α]

def containsToken (mark : α) : Set (List α) := {w | mark ∈ w}

omit [DecidableEq α] [Fintype α] in
theorem path_pos (K : RowKernel α) (hpos : ∀ pre a, 0 < K pre a) (pre xs : List α) :
    0 < path K pre xs := by
  induction xs generalizing pre with
  | nil => exact zero_lt_one
  | cons a xs ih => exact mul_pos (hpos ..) (ih _)

theorem marker_force_positive {d m : ℕ} (K : RowKernel α) (hk : Normalized K)
    (hpos : ∀ pre a, 0 < K pre a) (mark : α) (u : Word α d) (s : α) (hl : 0 < d+m) :
    0 < cutMass (force K u s) (grammar (d := d) (m := m) (containsToken mark)) := by
  classical
  let x : Word α d := fun _ => mark
  let z : Word α m := fun _ => mark
  let word : SplitWord α d m := (x,s,z)
  have hword : encode word ∈ containsToken mark := by
    change mark ∈ List.ofFn x ++ s :: List.ofFn z
    by_cases hd : 0 < d
    · exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨⟨0,hd⟩,rfl⟩)
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨⟨0,by omega⟩,rfl⟩))
  have hr : 0 < force K u s (List.ofFn x) s := by
    by_cases hx : List.ofFn x = List.ofFn u
    · simp [force, hx]
    · simpa [force, Function.update_of_ne hx] using hpos (List.ofFn x) s
  have hp : 0 < path (force K u s) [] (encode word) := by
    change 0 < path (force K u s) [] (List.ofFn x ++ s :: List.ofFn z)
    rw [path_append]
    change 0 < prefixMass (force K u s) x * (force K u s ([] ++ List.ofFn x) s *
      path (force K u s) (([] ++ List.ofFn x) ++ [s]) (List.ofFn z))
    simp only [prefix_force, List.nil_append]
    rw [show path (force K u s) (List.ofFn x ++ [s]) (List.ofFn z) =
      path K (List.ofFn x ++ [s]) (List.ofFn z) from path_update_outside _ _ _ _ _ (Or.inr (by simp))]
    exact mul_pos (path_pos K hpos ..) (mul_pos hr (path_pos K hpos ..))
  rw [cut_eq_path_sum]
  apply lt_of_lt_of_le (b := path (force K u s) [] (encode word) * grammar (containsToken mark) word)
  · simpa [grammar, hword] using hp
  · apply Finset.single_le_sum (f := fun v : SplitWord α d m =>
      path (force K u s) [] (encode v) * grammar (containsToken mark) v) _ (mem_univ word)
    intro v _
    apply mul_nonneg (path_nonneg _ (force_normalized hk u s) ..)
    simp only [grammar]
    split <;> norm_num

def rowCost {d : ℕ} (m : ℕ) (K : RowKernel α) (G : Set (List α)) (u : Word α d) :=
  prefixMass K u / (outside K u (grammar (m := m) G) + prefixMass K u)

def cacheBy {d : ℕ} (m : ℕ) (K : RowKernel α) (G : Set (List α)) (u : Word α d) :=
  raceBy (cutMass K (visitOr u (fun _ : SplitWord α d m => 0)))
    (cutMass K (visitOr u (grammar (m := m) G)))

theorem marker_row_optimal [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : OracleProgram Ω (List α) (α → ℝ) (List α)) {d m : ℕ} (K : RowKernel α) (hk : Normalized K)
    (hpos : ∀ pre a, 0 < K pre a) (mark other : α) (hdiff : other ≠ mark) (u : Word α d)
    (hl : 0 < d+m) (hA : AccurateAtCut μ A d m (containsToken mark) 0) :
    Tendsto (cacheBy m K (containsToken mark) u) atTop (𝓝 (rowCost m K (containsToken mark) u)) ∧
    rowCost m K (containsToken mark) u ≤ μ.real (QueryEvent A K (List.ofFn u)) := by
  apply certified_row_optimal μ A K hk _ u mark other hdiff hA
  · intro z
    exact List.mem_append_right _ (List.mem_cons_self ..)
  · exact marker_force_positive K hk hpos mark u mark hl
  · exact marker_force_positive K hk hpos mark u other hl

/-- At fixed horizon T, the truncated cached-rejection expected query
count converges to the exact optimum, simultaneously over *all* rows. -/
theorem marker_tree_optimal [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : OracleProgram Ω (List α) (α → ℝ) (List α)) (T : ℕ) (hT : 2 ≤ T)
    (K : RowKernel α) (hk : Normalized K) (hpos : ∀ pre a, 0 < K pre a)
    (mark other : α) (hdiff : other ≠ mark)
    (hA : ∀ d m, d+1+m = T → AccurateAtCut μ A d m (containsToken mark) 0) :
    let G := containsToken mark
    let opt := ∑ d : Fin T, ∑ u : Word α d, rowCost (T-d-1) K G u
    Tendsto (fun n => ∑ d : Fin T, ∑ u : Word α d, cacheBy (T-d-1) K G u n) atTop (𝓝 opt) ∧
    opt ≤ ∑ d : Fin T, ∑ u : Word α d, μ.real (QueryEvent A K (List.ofFn u)) := by
  dsimp only
  have row (d : Fin T) (u : Word α d) := marker_row_optimal μ A K hk hpos mark other hdiff u
    (m := T-d-1) (by have := d.isLt; omega) (hA _ _ (by have := d.isLt; omega))
  constructor
  · exact tendsto_finsetSum _ fun d _ => tendsto_finsetSum _ fun u _ => (row d u).1
  · exact Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun u _ => (row d u).2

/-- Two differently labeled guaranteed continuations make both forced
worlds feasible, even with zero-probability rows and unreachable prefixes. -/
theorem two_certified_optimal [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : OracleProgram Ω (List α) (α → ℝ) (List α)) {d m : ℕ} (K : RowKernel α) (hk : Normalized K)
    (G : Set (List α)) (u : Word α d) (t s : α) (hdiff : s ≠ t)
    (hG : 0 < cutMass K (grammar (d := d) (m := m) G)) (hA : AccurateAtCut μ A d m G 0)
    (ht : ∀ z : Word α m, encode (u,t,z) ∈ G) (hs : ∀ z : Word α m, encode (u,s,z) ∈ G) :
    Tendsto (cacheBy m K G u) atTop (𝓝 (rowCost m K G u)) ∧
    rowCost m K G u ≤ μ.real (QueryEvent A K (List.ofFn u)) := by
  classical
  have h : cutMass K (grammar (d := d) (m := m) G) ≤ cutMass K (visitOr u (grammar (m := m) G)) := by
    apply cut_mono K hk
    intro z
    simp only [visitOr, grammar]
    split_ifs <;> norm_num
  have hu := hG.trans_le h
  rw [cut_visit K hk] at hu
  apply certified_row_optimal μ A K hk G u t s hdiff hA ht
  · simpa only [cut_force, certified_tail K hk G u t ht, mul_one] using hu
  · simpa only [cut_force, certified_tail K hk G u s hs, mul_one] using hu

/-- With two accepted trigger symbols the optimum holds on *every* kernel
of positive valid mass, including deterministic and zero-support branches. -/
theorem two_marker_tree_optimal [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : OracleProgram Ω (List α) (α → ℝ) (List α)) (T : ℕ)
    (K : RowKernel α) (hk : Normalized K) (t s : α) (hdiff : s ≠ t)
    (hG : ∀ d m, d+1+m = T →
      0 < cutMass K (grammar (d := d) (m := m) (containsToken t ∪ containsToken s)))
    (hA : ∀ d m, d+1+m = T → AccurateAtCut μ A d m (containsToken t ∪ containsToken s) 0) :
    let G := containsToken t ∪ containsToken s
    let opt := ∑ d : Fin T, ∑ u : Word α d, rowCost (T-d-1) K G u
    Tendsto (fun n => ∑ d : Fin T, ∑ u : Word α d, cacheBy (T-d-1) K G u n) atTop (𝓝 opt) ∧
    opt ≤ ∑ d : Fin T, ∑ u : Word α d, μ.real (QueryEvent A K (List.ofFn u)) := by
  dsimp only
  let G := containsToken t ∪ containsToken s
  have row (d : Fin T) (u : Word α d) :
      Tendsto (cacheBy (T-d-1) K G u) atTop (𝓝 (rowCost (T-d-1) K G u)) ∧
        rowCost (T-d-1) K G u ≤ μ.real (QueryEvent A K (List.ofFn u)) := by
    have eqT : d.val+1+(T-d-1) = T := by have := d.isLt; omega
    apply two_certified_optimal μ A K hk G u t s hdiff (hG _ _ eqT) (hA _ _ eqT)
    · intro z
      exact Or.inl (List.mem_append_right _ (List.mem_cons_self ..))
    · intro z
      exact Or.inr (List.mem_append_right _ (List.mem_cons_self ..))
  constructor
  · exact tendsto_finsetSum _ fun d _ => tendsto_finsetSum _ fun u _ => (row d u).1
  · exact Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun u _ => (row d u).2

end
end AlignedSampling.Tree
