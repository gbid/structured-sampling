import AlignedSampling.Upper

namespace AlignedSampling
open Finset
noncomputable section
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Queries made by accepting the proposal on this very step. -/
def acceptedReads (S : Finset ι) : Option ι → Finset ι
  | none => ∅
  | some i => if i ∈ S then {i} else ∅

/-- Finite joint trace semantics. A successful proposal carries its output
and any query needed to validate it. A rejected proposal records the read,
updates the envelope, and continues. R is a terminal test or reward. -/
def traceValue (a : ℝ) (b w : ι → ℝ) (S : Finset ι)
    (R : Option ι → Finset ι → ℝ) : ℝ :=
  ((∑ x, mass a w x * R x (acceptedReads S x)) +
    ∑ j : S, (b j - w j) * traceValue a b w (S.erase j)
        (fun x Q => R x (insert (j : ι) Q))) / envelope a b w S
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem j.property

theorem trace_output (a : ℝ) (b w : ι → ℝ) (S : Finset ι) (x : Option ι) :
    traceValue a b w S (fun y _ => if y = x then 1 else 0) = outProb a b w x S := by
  induction S using Finset.strongInductionOn
  rename_i S ih
  rw [traceValue, outProb]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 2
  exact Finset.sum_congr rfl fun j _ => by rw [ih _ (Finset.erase_ssubset j.property)]

theorem trace_one {a : ℝ} {b w : ι → ℝ} (ha : 0 < a) (hw : ∀ i, 0 ≤ w i)
    (hb : ∀ i, w i ≤ b i) (S : Finset ι) : traceValue a b w S (fun _ _ => 1) = 1 := by
  induction S using Finset.strongInductionOn
  rename_i S ih
  rw [traceValue]
  have hs : (∑ j : S, (b j - w j) * traceValue a b w (S.erase j) (fun _ _ => 1)) =
      slack b w S := by
    unfold slack
    conv_rhs => rw [← Finset.sum_coe_sort]
    exact Finset.sum_congr rfl fun j _ => by rw [ih _ (Finset.erase_ssubset j.property), mul_one]
  rw [hs, envelope_eq]
  simp only [mul_one, Fintype.sum_option, mass]
  have hn : 0 < total a w + slack b w S := add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg ha (Finset.sum_nonneg fun i _ => hw i))
    (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hb i))
  change (total a w + slack b w S) / _ = _
  exact div_self hn.ne'

theorem trace_nonneg {a : ℝ} {b w : ι → ℝ} (ha : 0 < a) (hw : ∀ i, 0 ≤ w i)
    (hb : ∀ i, w i ≤ b i) (S : Finset ι) (R : Option ι → Finset ι → ℝ)
    (hR : ∀ x Q, 0 ≤ R x Q) : 0 ≤ traceValue a b w S R := by
  induction S using Finset.strongInductionOn generalizing R
  rename_i S ih
  rw [traceValue, envelope_eq]
  apply div_nonneg
  · apply add_nonneg
    · apply Finset.sum_nonneg
      intro x _
      apply mul_nonneg _ (hR _ _)
      cases x with
      | none => exact ha.le
      | some i => exact hw i
    · apply Finset.sum_nonneg
      intro j _
      exact mul_nonneg (sub_nonneg.mpr (hb j))
        (ih _ (Finset.erase_ssubset j.property) _ (fun x Q => hR x _))
  · exact add_nonneg (add_nonneg ha.le (Finset.sum_nonneg fun i _ => hw i))
      (Finset.sum_nonneg fun i _ => sub_nonneg.mpr (hb i))

/-- If i is already known, no subsequent query is charged to i. -/
theorem trace_known (a : ℝ) (b w : ι → ℝ) (S : Finset ι) (i : ι) (hi : i ∉ S) :
    traceValue a b w S (fun _ Q => if i ∈ Q then 1 else 0) = 0 := by
  induction S using Finset.strongInductionOn
  rename_i S ih
  rw [traceValue]
  have ha (x : Option ι) : i ∉ acceptedReads S x := by
    cases x with
    | none => simp [acceptedReads]
    | some j =>
      by_cases hj : j ∈ S
      · have : i ≠ j := by rintro rfl; exact hi hj
        simp [acceptedReads, hj, this]
      · simp [acceptedReads, hj]
  have hr (j : S) : traceValue a b w (S.erase j)
      (fun _ Q => if i ∈ insert (j : ι) Q then 1 else 0) = 0 := by
    have hij : i ≠ (j : ι) := by rintro h; exact hi (h ▸ j.property)
    simp only [Finset.mem_insert, hij, false_or]
    exact ih _ (Finset.erase_ssubset j.property) (fun h => hi (Finset.mem_of_mem_erase h))
  simp only [ha, ite_false, hr, mul_zero, Finset.sum_const_zero, add_zero, zero_div]

theorem trace_hit {a : ℝ} {b w : ι → ℝ} (ha : 0 < a) (hw : ∀ i, 0 ≤ w i)
    (hb : ∀ i, w i ≤ b i) (S : Finset ι) (i : ι) :
    traceValue a b w S (fun _ Q => if i ∈ Q then 1 else 0) = hitProb a b w i S := by
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases hi : i ∈ S
  · rw [traceValue, hitProb]
    simp only [hi, ite_true]
    have accepted (x : Option ι) : (i ∈ acceptedReads S x) ↔ x = some i := by
      cases x with
      | none => simp [acceptedReads]
      | some j =>
        by_cases hj : j ∈ S
        · simp [acceptedReads, hj, eq_comm]
        · have : j ≠ i := by rintro rfl; exact hj hi
          simp [acceptedReads, hj, this]
    simp only [accepted, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    let term (j : ι) := (b j - w j) * traceValue a b w (S.erase j)
      (fun _ Q => if i ∈ insert j Q then 1 else 0)
    change (w i + ∑ j : S, term j) / _ = _
    rw [Finset.sum_coe_sort, ← Finset.sum_erase_add _ term hi]
    have he : term i = b i - w i := by
      simp [term, trace_one ha hw hb]
    have hrest : (∑ j ∈ S.erase i, term j) =
        ∑ j : S.erase i, (b j - w j) * hitProb a b w i (S.erase j) := by
      conv_lhs => rw [← Finset.sum_coe_sort]
      apply Finset.sum_congr rfl
      intro j _
      have h := Finset.mem_erase.mp j.property
      simp only [term, Finset.mem_insert, Ne.symm h.1, false_or]
      rw [ih _ (Finset.erase_ssubset h.2)]
    rw [he, hrest]
    ring
  · rw [trace_known a b w S i hi, hitProb]
    simp [hi]

end
end AlignedSampling
