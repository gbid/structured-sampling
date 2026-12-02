import AlignedSampling.Upper

namespace AlignedSampling
open MeasureTheory Finset
noncomputable section
variable {ι Ω V O : Type*} [DecidableEq ι]

/-- Once the entire private random tape has been fixed, the next instruction
is a function of the completed queries. A halt instruction gives an output. -/
abbrev OracleProgram (Ω ι V O : Type*) := Ω → List (ι × V) → Sum O ι

abbrev Program (Ω ι O : Type*) := OracleProgram Ω ι ℝ O

/-- Bounded observations suffice even for algorithms having unbounded stopping times. -/
def run (A : OracleProgram Ω ι V O) (r : Ω) (w : ι → V) :
    ℕ → List (ι × V) → Option O × Finset ι
  | 0, _ => (none, ∅)
  | n+1, h => match A r h with
    | .inl x => (some x, ∅)
    | .inr j =>
      let next := run A r w n ((j, w j) :: h)
      (next.1, insert j next.2)

theorem run_local (A : OracleProgram Ω ι V O) (r : Ω) (u v : ι → V) (i : ι)
    (agree : ∀ j, j ≠ i → u j = v j) (n : ℕ) (h : List (ι × V))
    (unread : i ∉ (run A r u n h).2) : run A r u n h = run A r v n h := by
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    cases hk : A r h with
    | inl x => simp [run, hk]
    | inr j =>
      simp only [run, hk, Finset.mem_insert, not_or] at unread
      simp only [run, hk]
      rw [ih _ unread.2, agree j (Ne.symm unread.1)]

def OutputEvent (A : OracleProgram Ω ι V O) (w : ι → V) (x : O) : Set Ω :=
  {r | ∃ n, (run A r w n []).1 = some x}

def QueryEvent (A : OracleProgram Ω ι V O) (w : ι → V) (i : ι) : Set Ω :=
  {r | ∃ n, i ∈ (run A r w n []).2}

/-- Endpoint outputs can disagree only on tapes that query the changed
coordinate in the middle instance. All three worlds use the same tape. -/
theorem endpoint_subset (A : OracleProgram Ω ι V O) (w : ι → V) (i : ι) (lo hi : V) (x : O) :
    OutputEvent A (Function.update w i hi) x ⊆
      QueryEvent A w i ∪ OutputEvent A (Function.update w i lo) x := by
  intro r hr
  rcases hr with ⟨n, hn⟩
  by_cases h : i ∈ (run A r w n []).2
  · exact Or.inl ⟨n, h⟩
  · have eqn (t : V) : run A r w n [] = run A r (Function.update w i t) n [] :=
      run_local A r w _ i (fun j hj => (Function.update_of_ne hj _ _).symm) n [] h
    exact Or.inr ⟨n, by rw [← eqn lo, eqn hi]; exact hn⟩

variable [Fintype ι] [MeasurableSpace Ω]

def Admissible (b w : ι → ℝ) := ∀ j, 0 ≤ w j ∧ w j ≤ b j

/-- Singleton error follows from TV error. It suffices for the bound. -/
def Accurate (μ : Measure Ω) (A : Program Ω ι (Option ι)) (a : ℝ) (b : ι → ℝ) (ε : ℝ) :=
  ∀ u, Admissible b u → ∀ i, |μ.real (OutputEvent A u (some i)) -
    u i / total a u| ≤ ε

theorem total_update (a : ℝ) (w : ι → ℝ) (i : ι) (t : ℝ) :
    total a (Function.update w i t) = total a w + (t - w i) := by
  classical
  unfold total
  let S := (Finset.univ : Finset ι).erase i
  have eqsum : (∑ j ∈ S, Function.update w i t j) = ∑ j ∈ S, w j := by
    exact Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ w (Finset.mem_univ i)]
  change a + ((∑ j ∈ S, Function.update w i t j) + _) = _
  rw [eqsum, Function.update_self]
  ring

/-- Every ε-accurate adaptive sampler, including those with arbitrary fixed
untrusted advice, must pay this coordinate-wise lower bound at every w. -/
theorem coordinate_lower (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Program Ω ι (Option ι)) (a : ℝ) (b w : ι → ℝ) (ε : ℝ)
    (hw : Admissible b w) (hA : Accurate μ A a b ε) (i : ι) :
    need a b w i - 2*ε ≤ μ.real (QueryEvent A w i) := by
  let endpoint (t : ℝ) := Function.update w i t
  have adm (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ b i) : Admissible b (endpoint t) := by
    intro j
    by_cases hj : j = i
    · subst j
      simpa [endpoint] using And.intro ht ht'
    · simpa [endpoint, Function.update_of_ne hj] using hw j
  have h0 := hA _ (adm 0 le_rfl ((hw i).1.trans (hw i).2)) i
  have h1 := hA _ (adm (b i) ((hw i).1.trans (hw i).2) le_rfl) i
  simp only [endpoint, Function.update_self, zero_div, sub_zero] at h0
  simp only [endpoint, Function.update_self, total_update] at h1
  have hm := (measureReal_mono (μ := μ) (endpoint_subset A w i 0 (b i) (some i))).trans
    (measureReal_union_le _ _)
  unfold need
  linarith [(abs_le.mp h0).2, (abs_le.mp h1).1]

/-- Expected number of distinct oracle locations read. For measurable query
events this is the usual expectation of the sum of their indicators. -/
def distinctCost (μ : Measure Ω) (A : Program Ω ι O) (w : ι → ℝ) :=
  ∑ i, μ.real (QueryEvent A w i)

theorem instance_lower (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Program Ω ι (Option ι)) (a : ℝ) (b w : ι → ℝ) (ε : ℝ)
    (hw : Admissible b w) (hA : Accurate μ A a b ε) :
    ∑ i, max 0 (need a b w i - 2*ε) ≤ distinctCost μ A w := by
  apply Finset.sum_le_sum
  intro i _
  exact max_le measureReal_nonneg (coordinate_lower μ A a b w ε hw hA i)

/-- The cached-envelope sampler simultaneously minimizes every coordinate's
read probability among all exact algorithms. -/
theorem star_optimal (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Program Ω ι (Option ι)) (a : ℝ) (b w : ι → ℝ)
    (ha : 0 < a) (hw : Admissible b w) (hA : Accurate μ A a b 0) :
    (∑ i, hitProb a b w i univ) ≤ distinctCost μ A w := by
  apply Finset.sum_le_sum
  intro i _
  rw [hitProb_exact ha (fun j => (hw j).1) (fun j => (hw j).2) _ _ (mem_univ i)]
  simpa using coordinate_lower μ A a b w 0 hw hA i

end
end AlignedSampling
