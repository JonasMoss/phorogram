module

public import SharpCount.Pinning

/-! # The path stays near zero with positive probability

The first half of Lemma 12 of the note. `stay_prob`: the path stays near zero over j blocks with
probability at least (3/8)^j. In every block the sign of the increment is opposite to the sign of
the current value.

`sig S` is the information in the increments with index in S. Disjoint index sets give independent
events. -/

open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount.Mesh
open GeneralPilot SharpRisk

/-! ### Independence -/

/-- The σ-algebra of the increments with index in S. -/
@[instance_reducible] def sig (S : Set ℕ) : MeasurableSpace (ℕ → ℝ) :=
  ⨆ l ∈ S, MeasurableSpace.comap (fun g : ℕ → ℝ => g l) inferInstance

theorem sig_le (S : Set ℕ) : sig S ≤ (inferInstance : MeasurableSpace (ℕ → ℝ)) :=
  iSup₂_le fun l _ => (measurable_pi_apply l).comap_le

theorem sig_mono {S T : Set ℕ} (h : S ⊆ T) : sig S ≤ sig T := biSup_mono fun _ hl => h hl

theorem sig_eval {S : Set ℕ} {l : ℕ} (h : l ∈ S) : Measurable[sig S] fun g : ℕ → ℝ => g l :=
  Measurable.mono (comap_measurable (fun g : ℕ → ℝ => g l))
    (le_iSup₂_of_le (f := fun l (_ : l ∈ S) => MeasurableSpace.comap (fun g : ℕ → ℝ => g l)
      inferInstance) l h le_rfl) le_rfl

theorem sig_sum {S : Set ℕ} {s : Finset ℕ} (h : ∀ l ∈ s, l ∈ S) :
    Measurable[sig S] fun g : ℕ → ℝ => ∑ l ∈ s, g l :=
  @Finset.measurable_fun_sum _ _ _ _ _ _ (sig S) _ s fun l hl => sig_eval (h l hl)

theorem sig_path (δ : ℝ) {S : Set ℕ} {i j : ℕ} (hij : i ≤ j) (h : ∀ l, i ≤ l → l < j → l ∈ S) :
    Measurable[sig S] fun g => path δ g j - path δ g i := by
  have e : (fun g => path δ g j - path δ g i) = fun g => √δ * ∑ l ∈ Finset.Ico i j, g l := by
    ext g; exact path_sub δ g hij
  rw [e]
  exact (measurable_const_mul (√δ)).comp (sig_sum fun l hl => by
    rw [Finset.mem_Ico] at hl; exact h l hl.1 hl.2)

/-- Bounds for a quantity known from S are events known from S. -/
theorem sig_abs_le {S : Set ℕ} {f : (ℕ → ℝ) → ℝ} (hf : Measurable[sig S] f) (u : ℝ) :
    MeasurableSet[sig S] {g | |f g| ≤ u} := by
  have e : {g | |f g| ≤ u} = f ⁻¹' Icc (-u) u := by
    ext g; exact (abs_le (a := f g) (b := u))
  rw [e]; exact hf measurableSet_Icc

theorem sig_nonneg {S : Set ℕ} {f : (ℕ → ℝ) → ℝ} (hf : Measurable[sig S] f) :
    MeasurableSet[sig S] {g | 0 ≤ f g} := by
  have e : {g | 0 ≤ f g} = f ⁻¹' Ici 0 := rfl
  rw [e]; exact hf measurableSet_Ici

theorem sig_forall {S : Set ℕ} {D : ℕ → Prop} {A : ℕ → Set (ℕ → ℝ)}
    (h : ∀ d, D d → MeasurableSet[sig S] (A d)) :
    MeasurableSet[sig S] {g | ∀ d, D d → g ∈ A d} := by
  have e : {g | ∀ d, D d → g ∈ A d} = ⋂ d, ⋂ _ : D d, A d := by ext g; simp
  rw [e]
  exact MeasurableSet.iInter fun d => MeasurableSet.iInter fun hd => h d hd

/-- Events that depend on disjoint sets of increments are independent. -/
theorem sig_indep {S T : Set ℕ} (h : Disjoint S T) {A B : Set (ℕ → ℝ)}
    (hA : MeasurableSet[sig S] A) (hB : MeasurableSet[sig T] B) :
    gaussLaw.real (A ∩ B) = gaussLaw.real A * gaussLaw.real B := by
  have h1 : iIndepFun (fun (l : ℕ) (g : ℕ → ℝ) => g l) gaussLaw :=
    iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun _ x => x)
      fun _ => measurable_id
  have h2 := indep_iSup_of_disjoint (fun l => (measurable_pi_apply l).comap_le) h1 h
  have h3 := (Indep_iff _ _ _).1 h2 A B hA hB
  rw [measureReal_def, h3, ENNReal.toReal_mul]; rfl

/-- The probability of an event about the increments is invariant under permutations. -/
theorem comp_prob {σ : ℕ → ℕ} (h : Function.Injective σ) {A : Set (ℕ → ℝ)}
    (hA : MeasurableSet A) : gaussLaw.real {g | (fun l => g (σ l)) ∈ A} = gaussLaw.real A := by
  have hm : Measurable fun (g : ℕ → ℝ) l => g (σ l) := by fun_prop
  conv_rhs => rw [← gaussLaw_comp h]
  rw [measureReal_def, measureReal_def, Measure.map_apply hm hA]; rfl

/-- Change of signs. -/
theorem sign_law (s : ℕ → Prop) [DecidablePred s] :
    gaussLaw.map (fun g l => if s l then -g l else g l) = gaussLaw := by
  have h := Measure.infinitePi_map_pi (μ := fun _ : ℕ => gaussianReal 0 1)
    (f := fun l x => if s l then -x else x) (fun l => by split_ifs <;> fun_prop)
  rw [gaussLaw, h]
  congr 1
  ext1 l
  split_ifs
  · rw [gaussianReal_map_neg, neg_zero]
  · exact Measure.map_id

theorem neg_prob {A : Set (ℕ → ℝ)} (hA : MeasurableSet A) :
    gaussLaw.real {g | (fun l => -g l) ∈ A} = gaussLaw.real A := by
  have h := sign_law fun _ => True
  simp only [ite_true] at h
  have hm : Measurable fun (g : ℕ → ℝ) l => -g l := by fun_prop
  conv_rhs => rw [← h]
  rw [measureReal_def, measureReal_def, Measure.map_apply hm hA]; rfl

/-! ### One block -/

/-- Partial sum of the first d increments. -/
def psum (δ : ℝ) (g : ℕ → ℝ) (d : ℕ) : ℝ := √δ * ∑ l ∈ Finset.range d, g l

theorem psum_eq (δ : ℝ) (g : ℕ → ℝ) (d : ℕ) : psum δ g d = path δ g d - path δ g 0 := by
  rw [psum, path, path]; simp

theorem psum_measurable (δ : ℝ) (d : ℕ) : Measurable fun g => psum δ g d := by
  unfold psum; fun_prop

/-- The partial sums over a dyadic block are small. -/
theorem block_max {δ : ℝ} (hδ : 0 < δ) (J : ℕ) {t : ℝ} (ht : 0 < t) :
    gaussLaw.real {g | ∃ d ≤ 2^J, t < |psum δ g d|} ≤ 170 * fourth * (2^J*δ)^2/t^4 := by
  obtain ⟨h1, h2⟩ := dya_moment J
  have h0 : √δ^4 = δ^2 := by rw [show √δ^4 = (√δ^2)^2 by ring, Real.sq_sqrt hδ.le]
  refine le_trans (measureReal_mono fun g hg => ?_) (markov (F := fun g => δ^2 * dya J g)
    (fun g => mul_nonneg (sq_nonneg _) (dya_nonneg J g)) (h1.const_mul _) (pow_pos ht 4) ?_)
  · obtain ⟨d, hd, hlt⟩ := hg
    change t^4 < δ^2 * dya J g
    calc t^4 < |psum δ g d|^4 := by gcongr
      _ = δ^2 * (∑ l ∈ Finset.range d, g l)^4 := by
        rw [Even.pow_abs (by decide), psum, mul_pow, h0]
      _ ≤ _ := by gcongr; exact dya_bound J g hd
  · rw [integral_const_mul]
    calc _ ≤ δ^2 * (170 * fourth * 4^J) := by gcongr
      _ = _ := by
        have : ((2:ℝ)^J)^2 = 4^J := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        rw [mul_pow, this]; ring

/-- The partial sums over a block are small and the total has a given sign. -/
def Down (δ t : ℝ) (I : ℕ) : Set (ℕ → ℝ) := {g | (∀ d ≤ I, |psum δ g d| ≤ t) ∧ psum δ g I ≤ 0}

def Up (δ t : ℝ) (I : ℕ) : Set (ℕ → ℝ) := {g | (∀ d ≤ I, |psum δ g d| ≤ t) ∧ 0 ≤ psum δ g I}

theorem down_measurable (δ t : ℝ) (I : ℕ) : MeasurableSet (Down δ t I) := by
  have e : Down δ t I = (⋂ d, ⋂ _ : d ≤ I, {g | |psum δ g d| ≤ t}) ∩ {g | psum δ g I ≤ 0} := by
    ext g; simp [Down]
  rw [e]
  have h (d : ℕ) := psum_measurable δ d
  exact (MeasurableSet.iInter fun d => MeasurableSet.iInter fun _ =>
    measurableSet_le (h d).norm measurable_const).inter (measurableSet_le (h I) measurable_const)

theorem up_eq (δ t : ℝ) (I : ℕ) : Up δ t I = {g | (fun l => -g l) ∈ Down δ t I} := by
  ext g
  have h (d : ℕ) : psum δ (fun l => -g l) d = -psum δ g d := by
    unfold psum; rw [Finset.sum_neg_distrib, mul_neg]
  simp only [Up, Down, mem_ofPred_eq, h, abs_neg, Left.neg_nonpos_iff]

theorem up_measurable (δ t : ℝ) (I : ℕ) : MeasurableSet (Up δ t I) := by
  rw [up_eq]
  exact (show Measurable fun (g : ℕ → ℝ) l => -g l by fun_prop) (down_measurable δ t I)

theorem sign_prob {δ : ℝ} (hδ : 0 < δ) {J : ℕ} {t : ℝ} (ht : 0 < t)
    (h : 170 * fourth * (2^J*δ)^2/t^4 ≤ 1/4) :
    3/8 ≤ gaussLaw.real (Down δ t (2^J)) ∧ 3/8 ≤ gaussLaw.real (Up δ t (2^J)) := by
  have h1 : gaussLaw.real (Up δ t (2^J)) = gaussLaw.real (Down δ t (2^J)) := by
    rw [up_eq]; exact neg_prob (down_measurable _ _ _)
  have h2 : (univ : Set (ℕ → ℝ)) ⊆ {g | ∃ d ≤ 2^J, t < |psum δ g d|} ∪
      (Down δ t (2^J) ∪ Up δ t (2^J)) := by
    intro g _
    by_cases hg : ∃ d ≤ 2^J, t < |psum δ g d|
    · exact .inl hg
    · push Not at hg
      rcases le_total (psum δ g (2^J)) 0 with h3 | h3
      · exact .inr (.inl ⟨hg, h3⟩)
      · exact .inr (.inr ⟨hg, h3⟩)
  have h3 := (measureReal_mono (μ := gaussLaw) h2).trans (measureReal_union_le _ _)
  have h4 := measureReal_union_le (μ := gaussLaw) (Down δ t (2^J)) (Up δ t (2^J))
  have h5 := block_max hδ J ht
  rw [probReal_univ] at h3
  constructor <;> linarith

/-! ### Staying near zero -/

/-- The sums up to j blocks stay below 2t, and the last one is below t. -/
def Stay (δ t : ℝ) (I j : ℕ) : Set (ℕ → ℝ) :=
  {g | (∀ d ≤ j*I, |psum δ g d| ≤ 2*t) ∧ |psum δ g (j*I)| ≤ t}

theorem psum_sig (δ : ℝ) {S : Set ℕ} {d : ℕ} (h : ∀ l < d, l ∈ S) :
    Measurable[sig S] fun g => psum δ g d := by
  simp only [psum_eq]
  exact sig_path δ (Nat.zero_le d) fun l _ hl => h l hl

theorem stay_sig (δ t : ℝ) (I j : ℕ) : MeasurableSet[sig (Iio (j*I))] (Stay δ t I j) := by
  have h (d : ℕ) (hd : d ≤ j*I) (u : ℝ) :
      MeasurableSet[sig (Iio (j*I))] {g | |psum δ g d| ≤ u} :=
    sig_abs_le (psum_sig δ fun l hl => Set.mem_Iio.2 (hl.trans_le hd)) u
  exact MeasurableSet.inter (sig_forall (D := (· ≤ j*I)) fun d hd => h d hd (2*t)) (h _ le_rfl t)

theorem shift_sig {A : Set (ℕ → ℝ)} (i : ℕ) (hA : MeasurableSet A) :
    MeasurableSet[sig (Ici i)] {g | (fun l => g (i+l)) ∈ A} := by
  have h : @Measurable _ _ (sig (Ici i)) _ fun (g : ℕ → ℝ) l => g (i+l) :=
    @Measurable.of_eval _ _ _ (sig (Ici i)) _ _ fun l => sig_eval (Nat.le_add_right i l)
  exact h hA

theorem psum_add (δ : ℝ) (g : ℕ → ℝ) (i d : ℕ) :
    psum δ g (i+d) = psum δ g i + psum δ (fun l => g (i+l)) d := by
  unfold psum; rw [Finset.sum_range_add, mul_add]

theorem stay_prob {δ : ℝ} (hδ : 0 < δ) {J : ℕ} {t : ℝ} (ht : 0 < t)
    (h : 170 * fourth * (2^J*δ)^2/t^4 ≤ 1/4) (j : ℕ) :
    (3/8)^j ≤ gaussLaw.real (Stay δ t (2^J) j) := by
  obtain ⟨hd, hu⟩ := sign_prob hδ ht h
  set I := 2^J
  induction j with
  | zero =>
    have : Stay δ t I 0 = univ := by
      ext g; simp [Stay, psum, ht.le]
    rw [this, probReal_univ, pow_zero]
  | succ j ih =>
    let Pos : Set (ℕ → ℝ) := {g | 0 ≤ psum δ g (j*I)}
    have hPos : MeasurableSet[sig (Iio (j*I))] Pos :=
      sig_nonneg (psum_sig δ fun l hl => Set.mem_Iio.2 hl)
    have hS := stay_sig δ t I j
    have hdis : Disjoint (Iio (j*I)) (Ici (j*I)) := Iio_disjoint_Ici le_rfl
    have hinj : Function.Injective fun l => j*I+l := add_right_injective _
    have e1 := sig_indep hdis (MeasurableSet.inter hS hPos)
      (shift_sig (j*I) (down_measurable δ t I))
    have e2 := sig_indep hdis (MeasurableSet.inter hS (MeasurableSet.compl hPos))
      (shift_sig (j*I) (up_measurable δ t I))
    rw [comp_prob hinj (down_measurable δ t I)] at e1
    rw [comp_prob hinj (up_measurable δ t I)] at e2
    have hsub : (Stay δ t I j ∩ Pos ∩ {g | (fun l => g (j*I+l)) ∈ Down δ t I}) ∪
        (Stay δ t I j ∩ Posᶜ ∩ {g | (fun l => g (j*I+l)) ∈ Up δ t I}) ⊆ Stay δ t I (j+1) := by
      have key (g : ℕ → ℝ) (h1 : g ∈ Stay δ t I j)
          (h2 : ∀ d ≤ I, |psum δ (fun l => g (j*I+l)) d| ≤ t)
          (h3 : |psum δ g (j*I) + psum δ (fun l => g (j*I+l)) I| ≤ t) :
          g ∈ Stay δ t I (j+1) := by
        refine ⟨fun d hd => ?_, by rwa [add_mul, one_mul, psum_add]⟩
        rcases le_total d (j*I) with h4 | h4
        · exact h1.1 d h4
        · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h4
          rw [psum_add]
          have h5 := h2 r (by rw [add_mul, one_mul] at hd; omega)
          linarith [abs_add_le (psum δ g (j*I)) (psum δ (fun l => g (j*I+l)) r), h1.2]
      rintro g (⟨⟨h1, h2⟩, h3, h4⟩ | ⟨⟨h1, h2⟩, h3, h4⟩)
      · refine key g h1 h3 ?_
        have h5 := (abs_le.1 h1.2)
        have h6 := (abs_le.1 (h3 I le_rfl))
        have h7 : 0 ≤ psum δ g (j*I) := h2
        exact abs_le.2 ⟨by linarith, by linarith⟩
      · refine key g h1 h3 ?_
        have h5 := (abs_le.1 h1.2)
        have h6 := (abs_le.1 (h3 I le_rfl))
        have h7 : psum δ g (j*I) < 0 := not_le.1 h2
        exact abs_le.2 ⟨by linarith, by linarith⟩
    have hdj : Disjoint (Stay δ t I j ∩ Pos ∩ {g | (fun l => g (j*I+l)) ∈ Down δ t I})
        (Stay δ t I j ∩ Posᶜ ∩ {g | (fun l => g (j*I+l)) ∈ Up δ t I}) :=
      Set.disjoint_left.2 fun g h1 h2 => h2.1.2 h1.1.2
    have hm2 : MeasurableSet (Stay δ t I j ∩ Posᶜ ∩ {g | (fun l => g (j*I+l)) ∈ Up δ t I}) :=
      ((sig_le _ _ hS).inter (sig_le _ _ hPos).compl).inter
        (sig_le _ _ (shift_sig (j*I) (up_measurable δ t I)))
    have h5 := measureReal_mono (μ := gaussLaw) hsub
    rw [measureReal_union hdj hm2, e1, e2] at h5
    have h6 := measureReal_inter_add_sdiff (μ := gaussLaw) (s := Stay δ t I j)
      (sig_le _ _ hPos)
    rw [sdiff_eq] at h6
    have h7 : gaussLaw.real (Stay δ t I j ∩ Pos) * (3/8) ≤
        gaussLaw.real (Stay δ t I j ∩ Pos) * gaussLaw.real (Down δ t I) := by gcongr
    have h8 : gaussLaw.real (Stay δ t I j ∩ Posᶜ) * (3/8) ≤
        gaussLaw.real (Stay δ t I j ∩ Posᶜ) * gaussLaw.real (Up δ t I) := by gcongr
    rw [pow_succ]
    linarith

end OracleCount.SharpCount.Mesh
