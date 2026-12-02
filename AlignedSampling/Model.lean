import AlignedSampling.Sparse
import AlignedSampling.Trace

namespace AlignedSampling
open Finset MeasureTheory
noncomputable section
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- First-token probabilities in a horizon-two realization. The root law
is public. The second-token kernel is Bernoulli with parameter validNext. -/
def rootProb (a : ℝ) (b : ι → ℝ) (x : Option ι) := mass a b x / total a b

def validNext (b w : ι → ℝ) : Option ι → ℝ
  | none => 1
  | some i => w i / b i

omit [DecidableEq ι] in
theorem root_normalized {a : ℝ} {b : ι → ℝ} (ha : 0 < a) (hb : ∀ i, 0 ≤ b i) :
    ∑ x, rootProb a b x = 1 := by
  simp only [rootProb, ← Finset.sum_div, Fintype.sum_option, mass]
  exact div_self (add_pos_of_pos_of_nonneg ha (Finset.sum_nonneg fun i _ => hb i)).ne'

omit [DecidableEq ι] [Fintype ι] in
theorem validNext_bounds {b w : ι → ℝ} (hw : Admissible b w) (x : Option ι) :
    0 ≤ validNext b w x ∧ validNext b w x ≤ 1 := by
  cases x with
  | none => exact ⟨zero_le_one, le_rfl⟩
  | some i =>
    have hb := (hw i).1.trans (hw i).2
    exact ⟨div_nonneg (hw i).1 hb, div_le_one_of_le₀ (hw i).2 hb⟩

omit [DecidableEq ι] in
theorem valid_joint {a : ℝ} {b w : ι → ℝ} (hw : Admissible b w) (x : Option ι) :
    rootProb a b x * validNext b w x = mass a w x / total a b := by
  cases x with
  | none => simp [rootProb, validNext, mass]
  | some i =>
    by_cases h : b i = 0
    · have hwi : w i = 0 := le_antisymm ((hw i).2.trans_eq h) (hw i).1
      simp [rootProb, validNext, mass, h, hwi]
    · simp [rootProb, validNext, mass]
      field_simp

omit [DecidableEq ι] in
theorem two_token_conditioned {a : ℝ} {b w : ι → ℝ} (ha : 0 < a) (hw : Admissible b w)
    (x : Option ι) :
    rootProb a b x * validNext b w x / (∑ y, rootProb a b y * validNext b w y) =
      mass a w x / total a w := by
  simp_rw [valid_joint hw]
  rw [← Finset.sum_div, Fintype.sum_option]
  have hB : 0 < total a b := add_pos_of_pos_of_nonneg ha
    (Finset.sum_nonneg fun i _ => (hw i).1.trans (hw i).2)
  change _ / (total a w / total a b) = _
  field_simp [hB.ne']

/-- The output and the query comparison of the *same* adaptive trace
evaluator, expressed against the horizon-two conditional law. -/
theorem operational_optimal {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : Program Ω ι (Option ι)) (a : ℝ) (b w : ι → ℝ)
    (ha : 0 < a) (hw : Admissible b w) (hA : Accurate μ A a b 0) :
    (∀ x, traceValue a b w univ (fun y _ => if y = x then 1 else 0) =
      rootProb a b x * validNext b w x / (∑ y, rootProb a b y * validNext b w y)) ∧
    (∀ i, traceValue a b w univ (fun _ Q => if i ∈ Q then 1 else 0) = need a b w i ∧
      need a b w i ≤ μ.real (QueryEvent A w i)) := by
  constructor
  · intro x
    rw [trace_output, outProb_exact ha (fun i => (hw i).1) (fun i => (hw i).2), two_token_conditioned ha hw]
  · intro i
    rw [trace_hit ha (fun j => (hw j).1) (fun j => (hw j).2),
      hitProb_exact ha (fun j => (hw j).1) (fun j => (hw j).2) _ _ (mem_univ i)]
    exact ⟨rfl, by simpa using coordinate_lower μ A a b w 0 hw hA i⟩

/-- Each depth-d binary prefix except the distinguished anchor is a possible
site for the hidden extra accepting continuation. -/
abbrev BinaryBranch (d : ℕ) := {u : Fin d → Bool // u ≠ (fun _ => false)}

theorem binary_card (d : ℕ) : Fintype.card (BinaryBranch d) = 2^d - 1 := by
  classical
  unfold BinaryBranch
  rw [Fintype.card_subtype_compl]
  simp

theorem binary_frontier_lower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (d : ℕ)
    (A : Program Ω (BinaryBranch d) (Option (BinaryBranch d))) (r ε : ℝ)
    (hA : sparseAccurate μ A r ε) :
    ((2^d-1 : ℕ) : ℝ)*r - (((2^d-1 : ℕ) : ℝ)+1)*ε ≤
      distinctCost μ A (sparseOracle none) := by
  simpa only [binary_card] using sparse_lower μ A r ε hA

end
end AlignedSampling
