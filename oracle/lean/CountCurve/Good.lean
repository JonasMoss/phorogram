import CountCurve.Frame

/-! # One event of high probability on which all block sums are close to the curve -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
namespace OracleCount.CountCurve
open Penalised Penalised.Local GeneralPilot SharpRisk

variable {f : ℝ → ℝ} {c : ℝ} {w : ℕ → ℝ}

structure Good (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (w c : ℝ) (J : ℕ)
    (W : Fin (blocks w J) → Path) (Q : Finset (ℝ × ℝ)) (σ : ℝ) : Prop where
  frame : Frame f X w J (blocks w J) W σ
  insert : InsertCount X w (ends w J (blocks w J)) σ
  values : ∀ x ∈ Q, |blockValue f n (fun i : Fin (blocks w J) => node w J i) w x.1 x.2 J
    (fun i (_ : Unit) => W i) () - curveAt (sl f c) (ext f) x.1 x.2 J| ≤ σ
  ones : |spend (fun i : Fin (blocks w J) => blockSlope f n (node w J i) w J)
    (fun i => f (node w J i)) W w (fun _ => ones J) - flat (sl f c) (ext f) 0| ≤ σ

theorem ends_separated {w : ℝ} {J : ℕ} (hw : 0 < w) (hJ : 6 ≤ J) (h : w*J ≤ 1) :
    SeparatedCuts w (ends w J (blocks w J)) := by
  have hJ' : (6:ℝ) ≤ J := by exact_mod_cast hJ
  have hd : 6*w ≤ w*J := by rw [mul_comm]; gcongr
  obtain ⟨h1, -⟩ := strip_len hw (by omega) h
  have aux : ∀ i j : ℕ, i < j → 6*w ≤ node w J j - node w J i := fun i j hij => by
    have := node_le (J := J) hw (Nat.succ_le_of_lt hij)
    rw [Nat.succ_eq_add_one, node_succ] at this
    linarith
  refine ⟨fun z hz => ?_, fun z hz y hy hne => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨i1, i2⟩ := Finset.mem_Icc.mp hi
    have h3 := aux 0 i i1
    have h4 := node_le (J := J) hw i2
    have h5 : node w J 0 = 0 := by simp [node]
    constructor <;> linarith
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    rcases lt_trichotomy i j with hij | rfl | hij
    · rw [abs_sub_comm]; exact (aux i j hij).trans (le_abs_self _)
    · exact (hne rfl).elim
    · exact (aux j i hij).trans (le_abs_self _)

theorem good_likely (h : FactorFour.Density f) (hc : 0 < c)
    (hw : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)*w n) atTop (𝓝 c)) {σ ζ : ℝ} (hσ : 0 < σ)
    (hζ : 0 < ζ) : ∃ J₀ : ℕ, ∀ J, J₀ ≤ J → ∀ Q : Finset (ℝ × ℝ), (∀ x ∈ Q, |x.2| ≤ 1/2) →
    ∀ᶠ n : ℕ in atTop, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (_ : IsProbabilityMeasure μ) (X : Ω → Fin n → ℝ) (P : Fin (blocks (w n) J) → Ω → Path),
      MeasurePreserving X μ (iidLaw (densLaw f) n) ∧
      μ.real {ω | ¬Good f (X ω) (w n) c J (fun i => P i ω) Q σ} ≤ ζ := by
  have H := h.h1
  obtain ⟨m, M, Θ, hm, -, -, hbd⟩ := slopes_bounded h hc hw
  obtain ⟨C, hC, hones⟩ := ones_likely h hc hw
  obtain ⟨ρ, hρ, hins⟩ := insert_likely H hc hw hσ (show 0 < ζ/5 by positivity)
  obtain ⟨N, hN⟩ := exists_nat_ge (max (1/ρ) ((C/(σ*(ζ/5)))^2))
  refine ⟨N+6, fun J hJ Q hQ => ?_⟩
  have hJ6 : 6 ≤ J := by omega
  have hJ0 : 0 < J := by omega
  have hJ' : (0:ℝ) < J := by exact_mod_cast hJ0
  have hNJ : max (1/ρ) ((C/(σ*(ζ/5)))^2) ≤ J := hN.trans (by exact_mod_cast (show N ≤ J by omega))
  have hJρ : 1/(J:ℝ) ≤ ρ := by
    have := (le_max_left _ _).trans hNJ
    rw [div_le_iff₀ hρ] at this
    rw [div_le_iff₀ hJ']; linarith
  have hJC : C/(√J*σ) ≤ ζ/5 := by
    have h1 : C/(σ*(ζ/5)) ≤ √J := Real.le_sqrt_of_sq_le ((le_max_right _ _).trans hNJ)
    rw [div_le_iff₀ (by positivity)] at h1 ⊢
    linarith
  have hsmall := width_window hc (show 0 < 1/(J:ℝ) by positivity) hw
  have hgeom : ∀ᶠ n in atTop, (∀ i : Fin (blocks (w n) J), 0 ≤ node (w n) J i) ∧
      (∀ i : Fin (blocks (w n) J), node (w n) J i+w n*J ≤ 1) ∧
      (∀ i : Fin (blocks (w n) J), m ≤ f (node (w n) J i)) ∧
      (∀ i j : Fin (blocks (w n) J), i<j → node (w n) J i+w n*J ≤ node (w n) J j) := by
    filter_upwards [hsmall, hbd] with n hn hb
    obtain ⟨-, hpos, h2, -⟩ := hn
    rw [le_div_iff₀ hJ'] at h2
    obtain ⟨n1, n2, n3, -⟩ := node_ok hpos hJ0 h2
    exact ⟨n1, n2, fun i => (hb J _ hJ0 (n1 i) (n2 i)).1, n3⟩
  let e := ζ/(5*(Q.card+1))
  have he : 0 < e := by positivity
  have hval := (Finset.eventually_all Q).mpr fun x hx =>
    value_likely h hc (hQ x hx) hJ0 hw x.1 hσ he
  filter_upwards [hsmall, hins, hval, hones J hJ0 σ hσ,
    strip_likely h hc hw J (show 0 < σ/(2*J) by positivity) (show 0 < ζ/5 by positivity),
    close_coupling (k := fun n => blocks (w n) J) (x := fun n i => node (w n) J i)
      H hc hm hJ0 hw hgeom hσ (show 0 < ζ/5 by positivity)] with n hn h1 h2 h3 h4 h5
  obtain ⟨Ω, mΩ, μ, hμ, X, P, hX, hP, hi, hclose⟩ := h5
  refine ⟨Ω, mΩ, μ, hμ, X, P, hX, ?_⟩
  obtain ⟨-, hpos, hwJ, -⟩ := hn
  rw [le_div_iff₀ hJ'] at hwJ
  obtain ⟨-, -, -, n4⟩ := node_ok hpos hJ0 hwJ
  obtain ⟨s1, s2⟩ := strip_len hpos hJ0 hwJ
  have := H.prob
  have : IsProbabilityMeasure (iidLaw (densLaw f) n) := by unfold iidLaw; infer_instance
  have pull : ∀ S : Set (Fin n → ℝ), μ.real (X ⁻¹' S) ≤ (iidLaw (densLaw f) n).real S := fun S => by
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    rw [← hX.map_eq]; exact Measure.le_map_apply hX.measurable.aemeasurable S
  have b1 := (pull _).trans (h1 _ (ends_separated hpos hJ6 hwJ) (by
    have a1 : ((ends (w n) J (blocks (w n) J)).card:ℝ) ≤ blocks (w n) J := by
      exact_mod_cast ends_card _ _ _
    refine le_trans ?_ hJρ
    rw [le_div_iff₀ hJ']
    calc _ ≤ w n * (blocks (w n) J) * J := by gcongr
      _ ≤ 1 := by linarith))
  have b2 := (pull _).trans (h4 (node (w n) J (blocks (w n) J)) (by unfold node; positivity)
    (by have : 0 < w n*J := by positivity
        linarith) s2.le)
  have b3 := (h3 hP).trans hJC
  let V := fun x : ℝ × ℝ => {ω | σ < |blockValue f n (fun i => node (w n) J i) (w n) x.1 x.2 J P ω -
        curveAt (sl f c) (ext f) x.1 x.2 J|}
  have b4 : μ.real (⋃ x ∈ Q, V x) ≤ ζ/5 := by
    refine (measureReal_biUnion_finset_le Q V).trans ((Finset.sum_le_sum fun x hx =>
      h2 x hx hP hi).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    simp only [e]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [show (0:ℝ) ≤ Q.card from Nat.cast_nonneg _]
  have hsub : {ω | ¬Good f (X ω) (w n) c J (fun i => P i ω) Q σ} ⊆
      ((({ω | ¬CloseAll f (fun i : Fin (blocks (w n) J) => node (w n) J i) (w n) J (X ω) P ω σ} ∪
        X ⁻¹' {X | ¬InsertCount X (w n) (ends (w n) J (blocks (w n) J)) σ}) ∪
        X ⁻¹' {X | ¬StripOK f X (w n) (node (w n) J (blocks (w n) J)) (σ/(2*J))}) ∪
        {ω | σ < |spend (fun i : Fin (blocks (w n) J) =>
          blockSlope f n (node (w n) J i) (w n) J) (fun i => f (node (w n) J i))
          (fun i => P i ω) (w n) (fun _ => ones J) - flat (sl f c) (ext f) 0|}) ∪
        ⋃ x ∈ Q, V x := by
    intro ω hω
    by_contra hno
    simp only [mem_union, not_or, mem_ofPred_eq, mem_preimage, not_not, mem_iUnion, not_exists,
      not_lt, V] at hno
    obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩ := hno
    exact hω ⟨⟨hpos, by omega, s1, s2.le, g1, g3⟩, g2, fun x hx => g5 x hx, g4⟩
  refine (measureReal_mono hsub).trans ?_
  have u1 := measureReal_union_le (μ := μ) (((({ω | ¬CloseAll f (fun i : Fin (blocks (w n) J) =>
      node (w n) J i) (w n) J (X ω) P ω σ} ∪
        X ⁻¹' {X | ¬InsertCount X (w n) (ends (w n) J (blocks (w n) J)) σ}) ∪
        X ⁻¹' {X | ¬StripOK f X (w n) (node (w n) J (blocks (w n) J)) (σ/(2*J))}) ∪
        {ω | σ < |spend (fun i : Fin (blocks (w n) J) =>
          blockSlope f n (node (w n) J i) (w n) J) (fun i => f (node (w n) J i))
          (fun i => P i ω) (w n) (fun _ => ones J) - flat (sl f c) (ext f) 0|})) (⋃ x ∈ Q, V x)
  refine u1.trans ?_
  refine (add_le_add ((measureReal_union_le _ _).trans (add_le_add
    ((measureReal_union_le _ _).trans (add_le_add
      ((measureReal_union_le _ _).trans (add_le_add hclose b1)) b2)) b3)) b4).trans (le_of_eq ?_)
  ring

end OracleCount.CountCurve
