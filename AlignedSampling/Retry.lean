import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Marginals of ordinary exact rejection with a cache of prefix queries. -/
namespace AlignedSampling
open Finset Filter Topology
noncomputable section

/-- Favourable mass t, total decisive mass d. Each other trial starts over. -/
def raceBy (t d : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => t + (1-d)*raceBy t d n

theorem raceBy_eq (t d : ℝ) (hd : 0 < d) (n : ℕ) :
    raceBy t d n = (1-(1-d)^n)*(t/d) := by
  induction n with
  | zero => simp [raceBy]
  | succ n ih =>
    rw [raceBy, ih, pow_succ]
    field_simp
    ring

theorem raceBy_limit (t d : ℝ) (hd : 0 < d) (h1 : d ≤ 1) :
    Tendsto (raceBy t d) atTop (𝓝 (t/d)) := by
  have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr h1)
    (show 1-d < 1 by linarith)
  simp_rw [funext (raceBy_eq t d hd)]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hh |>.mul_const (t/d)

variable {X : Type*} [DecidableEq X] [Fintype X]

def setMass (p : X → ℝ) (E : Finset X) := ∑ x ∈ E, p x

/-- A trial is decisive if it visits this prefix (C), or if it gives
a valid output (G) without visiting it. A cache pays only the first visit. -/
theorem cached_prefix_limit (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (G C : Finset X) (hG : 0 < setMass p G) :
    Tendsto (raceBy (setMass p C) (setMass p (C ∪ G))) atTop
      (𝓝 (setMass p C / (setMass p G + setMass p C - setMass p (C ∩ G)))) := by
  have mono {s t : Finset X} (h : s ⊆ t) : setMass p s ≤ setMass p t :=
    Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hp i)
  have hlo : 0 < setMass p (C ∪ G) := hG.trans_le (mono Finset.subset_union_right)
  have hhi : setMass p (C ∪ G) ≤ 1 := (mono (Finset.subset_univ _)).trans_eq h1
  have he : setMass p (C ∪ G) = setMass p G + setMass p C - setMass p (C ∩ G) := by
    have hg : setMass p (C ∪ G) + setMass p (C ∩ G) = setMass p C + setMass p G :=
      Finset.sum_union_inter
    linarith
  rw [← he]
  exact raceBy_limit _ _ hlo hhi

omit [DecidableEq X] in
/-- For a valid terminal word x, the first accepted proposal has its
conditional probability. The same calculation with t=d gives termination. -/
theorem cached_output_limit (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1)
    (G : Finset X) (hG : 0 < setMass p G) (x : G) :
    Tendsto (raceBy (p x) (setMass p G)) atTop (𝓝 (p x / setMass p G)) := by
  apply raceBy_limit _ _ hG
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G)
    (fun j _ _ => hp j)).trans_eq h1

end
end AlignedSampling
