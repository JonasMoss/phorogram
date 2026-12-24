module

public import CountGap.UpMove
public import CountGap.UpMax
import Mathlib.Tactic

/-! # From one path to the mean

`risk_step`: the bound `tree_le` holds for the paths with V ≤ R, where V is the maximum of the
squared normalized increments over a finite set of points. The other paths have probability of order
exp(-R/8) times the number of pairs, and there the tree with one bin is used. -/

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.CountGap
open GeneralPilot SharpRisk HaarRisk MeshExcess

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → ℝ} {A : ℝ → ℝ} {T h : ℝ}

theorem opt_congr {c c' : ℕ → ℕ → ℝ} {m : ℕ} (h : ∀ i j, i < j → j ≤ m → c i j = c' i j) :
    opt c m = opt c' m :=
  le_antisymm (opt_mono fun i j h1 h2 => (h i j h1 h2).le)
    (opt_mono fun i j h1 h2 => (h i j h1 h2).ge)

/-- The optimum on the mesh for a Brownian motion has the law of the Gaussian grid problem. -/
theorem mesh_risk (hX : GaussianClock μ X A) (hA : ∀ t ∈ Icc 0 T, A t = t) (hh : 0 < h) {m : ℕ}
    (hm : m*h ≤ T) : Integrable (fun ω => opt (meshCost h fun i => X (i*h) ω) m) μ ∧
      ∫ ω, opt (meshCost h fun i => X (i*h) ω) m ∂μ = modelRisk 1 1 h m := by
  have hs := Real.sq_sqrt hh.le
  let F := fun v : Fin m → ℝ => opt (modelCost 1 1 h (pad v)) m
  let Z := fun ω (l : Fin m) => (√h)⁻¹ * (X (((l:ℕ)+1)*h) ω - X ((l:ℕ)*h) ω)
  have hp : Continuous (pad (m := m)) := continuous_pi fun l => by
    unfold pad; split_ifs <;> fun_prop
  have hF : Measurable F := (modelOpt_measurable 1 1 h m).comp hp.measurable
  have hZ : Measurable Z :=
    Measurable.of_eval fun l => measurable_const.mul ((hX.measurable _).sub (hX.measurable _))
  have ps {g g' : ℕ → ℝ} (hg : ∀ l < m, g l = g' l) :
      opt (modelCost 1 1 h g) m = opt (modelCost 1 1 h g') m :=
    opt_congr fun i j _ hj => by
      unfold modelCost
      rw [Finset.sum_congr rfl fun l hl => hg l ((Finset.mem_Ico.1 hl).2.trans_le hj)]
  have e1 (ω) : opt (meshCost h fun i => X (i*h) ω) m = F (Z ω) := by
    refine Eq.trans (opt_congr fun i j hij _ => ?_)
      (ps (g := fun l => (X (((l+1 : ℕ):ℝ)*h) ω - X ((l:ℕ)*h) ω)/√h) fun l hl => ?_)
    · rw [meshCost_base hh, baseCost_eq (η := h*√h) (by rw [mul_pow, hs]; ring) _ hij.le]
    · rw [pad, dite_eq_left hl]
      simp only [Z]
      push_cast
      rw [div_eq_inv_mul]
  have e2 (g : ℕ → ℝ) : opt (modelCost 1 1 h g) m = F fun l => g l :=
    ps fun l hl => by rw [pad, dite_eq_left hl]
  have hr : Measurable fun (g : ℕ → ℝ) (l : Fin m) => g l :=
    Measurable.of_eval fun i => measurable_pi_apply _
  have h0 : gaussLaw.map (fun g (l : Fin m) => g l) = μ.map Z := by
    rw [gaussLaw_fin]; exact (cells_law hX hA hh hm).symm
  have i1 := modelOpt_integrable 1 1 h m
  simp only [e1, e2, modelRisk] at i1 ⊢
  have i2 : Integrable F (gaussLaw.map fun g (l : Fin m) => g l) :=
    (integrable_map_measure hF.aestronglyMeasurable hr.aemeasurable).2 i1
  refine ⟨?_, ?_⟩
  · rw [h0] at i2
    exact i2.comp_measurable hZ
  · rw [← integral_map hZ.aemeasurable hF.aestronglyMeasurable, ← h0,
      integral_map hr.aemeasurable hF.aestronglyMeasurable]

/-- All squared normalized increments over a finite set of points. -/
theorem path_max (hX : GaussianClock μ X A) (hA : ∀ t ∈ Icc 0 T, A t = t) (G : Finset ℝ)
    (hG : ∀ t ∈ G, t ∈ Icc 0 T) : ∃ V : Ω → ℝ, Measurable V ∧ (∀ ω, 0 ≤ V ω) ∧
      (∀ ω, ∀ x ∈ G, ∀ y ∈ G, (X x ω - X y ω)^2 ≤ V ω * |x-y|) ∧
      Integrable (fun ω => exp (V ω/4)) μ ∧ ∫ ω, exp (V ω/4) ∂μ ≤ 1 + 2*(G.card:ℝ)^2 := by
  classical
  have := hX.gaussian.isProbabilityMeasure
  have hl {x y : ℝ} (hx : x ∈ G) (hy : y ∈ G) (hxy : x ≠ y) :
      μ.map (fun ω => (X x ω - X y ω)/√|x-y|) = gaussianReal 0 1 := by
    have g1 := hX.gaussian.hasGaussianLaw_sub (s := x) (t := y)
    have m1 : Measurable (X x - X y) := (hX.measurable x).sub (hX.measurable y)
    have h1 : μ.map (fun ω => (X x ω - X y ω)/√|x-y|) =
        (μ.map (X x - X y)).map (· / √|x-y|) := by
      rw [Measure.map_map (by fun_prop) m1]; rfl
    have h2 : 0 < |x-y| := abs_pos.2 (sub_ne_zero.2 hxy)
    have hv : cov[X x - X y, X x - X y; μ] = |x-y| := by
      rw [hX.increment_cov]
      rcases le_total x y with h | h
      · rw [min_self, min_self, min_eq_left h, min_eq_right h, hA x (hG x hx), hA y (hG y hy),
          abs_of_nonpos (sub_nonpos.2 h)]; ring
      · rw [min_self, min_self, min_eq_left h, min_eq_right h, hA x (hG x hx), hA y (hG y hy),
          abs_of_nonneg (sub_nonneg.2 h)]; ring
    rw [h1, g1.map_eq_gaussianReal, hX.increment_mean, ← covariance_self m1.aemeasurable, hv,
      gaussianReal_map_div_const]
    congr 1
    · simp
    · ext
      simp [Real.sq_sqrt h2.le, sub_ne_zero.2 hxy]
  let I := (G ×ˢ G).filter fun p => p.1 ≠ p.2
  have hI : (I.card:ℝ) ≤ (G.card:ℝ)^2 := by
    have := Finset.card_filter_le (G ×ˢ G) fun p => p.1 ≠ p.2
    rw [Finset.card_product] at this
    rw [pow_two]; exact_mod_cast this
  obtain ⟨V, hVm, hV0, hV, hVi, hVe⟩ := exists_max (μ := μ) I
    (fun p ω => (X p.1 ω - X p.2 ω)/√|p.1-p.2|)
    (fun p _ => ((hX.measurable _).sub (hX.measurable _)).div_const _) fun p hp => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
      exact hl (Finset.mem_product.1 h1).1 (Finset.mem_product.1 h1).2 h2
  refine ⟨V, hVm, hV0, fun ω x hx y hy => ?_, hVi, hVe.trans (by linarith)⟩
  rcases eq_or_ne x y with rfl | hxy
  · simp
  have h2 : 0 < |x-y| := abs_pos.2 (sub_ne_zero.2 hxy)
  have h1 := hV ω (x, y) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, hxy⟩)
  rwa [div_pow, Real.sq_sqrt h2.le, div_le_iff₀ h2] at h1

/-- **The mean over all paths.** -/
theorem risk_step {S F : Finset ℝ} {δ ν θ H R E : ℝ} {m d k : ℕ}
    (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) (hFS : F ⊆ S)
    (hF : ∀ x ∈ Icc (0:ℝ) 1, ∃ s ∈ F, |x - s| ≤ δ) (hδ : 0 ≤ δ) (hν : 0 < ν) (hδν : δ ≤ ν^2)
    (hνθ : ν ≤ θ) (hθ1 : θ ≤ 1) (hR : 1 ≤ R) (hH : 1 ≤ H) (hRH : 150*R ≤ H^3) (hh : 0 < h)
    (hh1 : h ≤ 1) (hT : 1 ≤ m*h) (hE : 16*H ≤ E) (hTE : m*h ≤ E) (hδE : δ*E ≤ θ/H/4)
    (hd : m ≤ 2^d) (hk : m*h ≤ 16*H*(4/3)^k) :
    (m*h) * (whiteField hs).risk (log (m*h)) ≤ modelRisk 1 1 h m +
      (6*θ + θ^2 + 13*R*H^2*(2*k+32)*ν) * (m*h) +
      ((m*h)^3+8)*exp (-(R/8))*(1 + 2*(m+1+2*(2*(F.card:ℝ)+1)^(k+d))^2) := by
  classical
  set T := (m:ℝ)*h with hTd
  have hT0 : 0 < T := by linarith
  have hX := scaled_clock hT0
  have hA := scaled_end hT0
  have := hX.gaussian.isProbabilityMeasure
  let G := (Finset.range (m+1)).image (fun i : ℕ => (i:ℝ)*h) ∪ treePts F (k+d) 0 T
  have hG : ∀ t ∈ G, t ∈ Icc 0 T := by
    intro t ht
    rcases Finset.mem_union.1 ht with ht | ht
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
      have : (i:ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      exact ⟨by positivity, mul_le_mul_of_nonneg_right this hh.le⟩
    · exact treePts_mem (fun p hp => Ioo_subset_Icc_self (hs p (hFS hp))) _ hT0.le t ht
  have hGc : (G.card:ℝ) ≤ m+1+2*(2*(F.card:ℝ)+1)^(k+d) := by
    have h1 : G.card ≤ (m+1) + 2*(2*F.card+1)^(k+d) :=
      (Finset.card_union_le _ _).trans (add_le_add
        (Finset.card_image_le.trans_eq (Finset.card_range _)) (treePts_card _ _ _))
    exact_mod_cast h1
  obtain ⟨V, -, hV0, hV, hVi, hVe⟩ := path_max hX hA G hG
  obtain ⟨i1, e1⟩ := mesh_risk hX hA hh (m := m) le_rfl
  set err := 6*θ + θ^2 + 13*R*H^2*(2*k+32)*ν with herr
  have herr0 : 0 ≤ err := by have := hν.trans_le hνθ; positivity
  have hG0 : (0:ℝ) ∈ G := Finset.mem_union_left _ (Finset.mem_image.2 ⟨0, by simp, by simp⟩)
  have hGT : T ∈ G := Finset.mem_union_left _ (Finset.mem_image.2 ⟨m, by simp, rfl⟩)
  let c := (T^3+8)*exp (-(R/8))
  have hc : 0 ≤ c := by positivity
  have key (w : ℝ → ℝ) : ⨅ T' : Shape S, listCost (fun t => √T * w (t/T)) T 0 (knots T' 0 T) ≤
      (opt (meshCost h fun i => √T * w (i*h/T)) m + err*T) + c * exp (V w/4) := by
    have hopt : 0 ≤ opt (meshCost h fun i => √T * w (i*h/T)) m := opt_nonneg (fun i j hij => by
      have : 0 < ((j:ℝ)-i)*h := mul_pos (sub_pos.2 (Nat.cast_lt.2 hij)) hh
      unfold meshCost; positivity) m
    have hbdd : BddBelow (range fun T' : Shape S =>
        listCost (fun t => √T * w (t/T)) T 0 (knots T' 0 T)) :=
      ⟨0, forall_mem_range.2 fun T' => by
        obtain ⟨k1, k2⟩ := knots_sorted hs T' hT0
        refine listCost_nonneg _ (List.pairwise_cons.2 ⟨fun t ht => (k2 t ht).1, k1⟩) ?_
        intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        exacts [hT0, (k2 t ht).2]⟩
    rcases le_or_gt (V w) R with hVR | hVR
    · obtain ⟨T', hT'⟩ := tree_le (S := S) (B := fun t => √T * w (t/T)) (G := G) hFS hF hδ hν hδν hνθ
        hθ1 hR hH hRH hh hh1 hT hE hTE hδE hd hk
        (fun i hi => Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, by simp; omega, rfl⟩))
        Finset.subset_union_right
        (fun x hx y hy => (hV w x hx y hy).trans
          (mul_le_mul_of_nonneg_right hVR (abs_nonneg _)))
      have h2 : 0 ≤ c * exp (V w/4) := by positivity
      exact ((ciInf_le hbdd T').trans hT').trans (le_add_of_nonneg_right h2)
    · refine (ciInf_le hbdd .leaf).trans ?_
      have h2 := hV w T hGT 0 hG0
      rw [sub_zero, abs_of_pos hT0] at h2
      have h3 : listCost (fun t => √T * w (t/T)) T 0 (knots (.leaf : Shape S) 0 T) ≤
          T^3/12 + V w := by
        change (T-0)^3/12 + _/(T-0) ≤ _
        rw [sub_zero]
        exact add_le_add_right ((div_le_iff₀ hT0).2 h2) _
      have h4 : V w ≤ 8*exp (V w/8) := by linarith [add_one_le_exp (V w/8)]
      have h5 : 1 ≤ exp (V w/8) := one_le_exp (by linarith [hV0 w])
      have h6 : exp (V w/8) ≤ exp (-(R/8)) * exp (V w/4) := by
        rw [← exp_add]; exact exp_le_exp.2 (by linarith)
      have h7 : T^3/12 + V w ≤ c * exp (V w/4) := by
        calc _ ≤ (T^3+8)*exp (V w/8) := by nlinarith [pow_pos hT0 3]
          _ ≤ (T^3+8)*(exp (-(R/8)) * exp (V w/4)) :=
            mul_le_mul_of_nonneg_left h6 (by positivity)
          _ = _ := by simp only [c]; ring
      have h8 : 0 ≤ err*T := by positivity
      linarith
  have hb := (i1.add (integrable_const (err*T))).add (hVi.const_mul c)
  have h1 := integral_mono_of_nonneg (μ := pathLaw) (ae_of_all _ fun w => Real.iInf_nonneg
    fun T' : Shape S => by
      obtain ⟨k1, k2⟩ := knots_sorted hs T' hT0
      refine listCost_nonneg _ (List.pairwise_cons.2 ⟨fun t ht => (k2 t ht).1, k1⟩) ?_
      intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      exacts [hT0, (k2 t ht).2]) hb (ae_of_all _ key)
  have h2 := risk_eq hs (log T)
  rw [exp_log hT0] at h2
  rw [h2] at h1
  refine h1.trans ?_
  simp only [Pi.add_apply]
  have i4 : Integrable (fun w : ℝ → ℝ => opt (meshCost h fun i => √T * w (i*h/T)) m + err*T)
      pathLaw := i1.add (integrable_const _)
  have e4 : ∫ w : ℝ → ℝ, (opt (meshCost h fun i => √T * w (i*h/T)) m + err*T) ∂pathLaw =
      modelRisk 1 1 h m + err*T := by
    rw [integral_add i1 (integrable_const _), e1]; simp
  rw [integral_add i4 (hVi.const_mul c), e4, integral_const_mul c]
  have h3 : ∫ w, exp (V w/4) ∂pathLaw ≤ 1 + 2*(m+1+2*(2*(F.card:ℝ)+1)^(k+d))^2 :=
    hVe.trans (by gcongr)
  have h4 := mul_le_mul_of_nonneg_left h3 hc
  exact add_le_add_right h4 _

end OracleCount.CountGap
