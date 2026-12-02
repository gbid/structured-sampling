import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

/-! A capped star has a known strictly positive anchor and one independently
queryable branch per coordinate. Completing the second token reveals that
branch's valid mass. Arithmetic and private randomness are free. -/
namespace AlignedSampling
noncomputable section
open Finset MeasureTheory
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- At `none` the mass is public. At `some i` one query reveals `w i`. -/
def mass (a : ℝ) (w : ι → ℝ) : Option ι → ℝ
  | none => a
  | some i => w i

def total (a : ℝ) (w : ι → ℝ) := a + ∑ i, w i

def slack (b w : ι → ℝ) (S : Finset ι) := ∑ i ∈ S, (b i - w i)

/-- A proposal uses the cap on unseen coordinates and the exact weight on
seen ones. This expression also equals total true mass plus unseen slack. -/
def envelope (a : ℝ) (b w : ι → ℝ) (S : Finset ι) :=
  a + ∑ i, (if i ∈ S then b i else w i)

theorem envelope_eq (a : ℝ) (b w : ι → ℝ) (S : Finset ι) :
    envelope a b w S = total a w + slack b w S := by
  classical
  unfold envelope total slack
  have hh : ∑ i ∈ S, (b i - w i) = ∑ i, if i ∈ S then b i - w i else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [hh, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S <;> simp [hi]

omit [DecidableEq ι] in
private theorem positive_total {a : ℝ} {w : ι → ℝ} (ha : 0 < a) (hw : ∀ i, 0 ≤ w i) :
    0 < total a w := add_pos_of_pos_of_nonneg ha (Finset.sum_nonneg fun i _ => hw i)

omit [DecidableEq ι] [Fintype ι] in
private theorem slack_nonneg {b w : ι → ℝ} (hb : ∀ i, w i ≤ b i) (S : Finset ι) :
    0 ≤ slack b w S := Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hb i)

/-- Marginal probability of returning x. In one proposal the direct accepted
mass is mass(x); rejecting unseen j has mass b(j)-w(j), and reveals j. -/
noncomputable def outProb (a : ℝ) (b w : ι → ℝ) (x : Option ι) (S : Finset ι) : ℝ :=
  (mass a w x + ∑ j : S, (b j - w j) * outProb a b w x (S.erase j)) / envelope a b w S
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem j.property

/-- Probability of a future query to i. Sampling an unseen i reveals it
whether its proposal is subsequently accepted or rejected. -/
noncomputable def hitProb (a : ℝ) (b w : ι → ℝ) (i : ι) (S : Finset ι) : ℝ :=
  if i ∈ S then
    (b i + ∑ j : S.erase i, (b j - w j) * hitProb a b w i (S.erase j)) / envelope a b w S
  else 0
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem (Finset.mem_of_mem_erase j.property)

theorem outProb_exact {a : ℝ} {b w : ι → ℝ} (ha : 0 < a)
    (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, w i ≤ b i) (x : Option ι) (S : Finset ι) :
    outProb a b w x S = mass a w x / total a w := by
  induction S using Finset.strongInductionOn
  rename_i S ih
  ·
    rw [outProb, envelope_eq]
    have hsum : (∑ j : S, (b j - w j) * outProb a b w x (S.erase j)) =
        slack b w S * (mass a w x / total a w) := by
      unfold slack
      rw [Finset.sum_mul]
      conv_rhs => rw [← Finset.sum_coe_sort]
      exact Finset.sum_congr rfl fun j _ => by rw [ih _ (Finset.erase_ssubset j.property)]
    rw [hsum]
    have hW := positive_total ha hw
    have hE := add_pos_of_pos_of_nonneg hW (slack_nonneg hb S)
    field_simp [ne_of_gt hW, ne_of_gt hE]

def need (a : ℝ) (b w : ι → ℝ) (i : ι) :=
  b i / (total a w + (b i - w i))

theorem hitProb_exact {a : ℝ} {b w : ι → ℝ} (ha : 0 < a)
    (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, w i ≤ b i) (i : ι) (S : Finset ι) (hi : i ∈ S) :
    hitProb a b w i S = need a b w i := by
  induction S using Finset.strongInductionOn
  rename_i S ih
  ·
    rw [hitProb, envelope_eq]
    simp only [hi, ite_true]
    have hsum : (∑ j : S.erase i, (b j - w j) * hitProb a b w i (S.erase j)) =
        slack b w (S.erase i) * need a b w i := by
      unfold slack
      rw [Finset.sum_mul]
      conv_rhs => rw [← Finset.sum_coe_sort]
      apply Finset.sum_congr rfl
      intro j _
      have hj := Finset.mem_erase.mp j.property
      rw [ih _ (Finset.erase_ssubset hj.2) (Finset.mem_erase.mpr ⟨Ne.symm hj.1, hi⟩)]
    rw [hsum]
    have hs : slack b w (S.erase i) + (b i - w i) = slack b w S :=
      Finset.sum_erase_add _ _ hi
    have hW := positive_total ha hw
    have hE := add_pos_of_pos_of_nonneg hW (slack_nonneg hb S)
    have hI := add_pos_of_pos_of_nonneg hW (sub_nonneg.mpr (hb i))
    unfold need
    field_simp [ne_of_gt hE, ne_of_gt hI]
    nlinarith [congrArg (fun z : ℝ => b i * z) hs]

end
end AlignedSampling
