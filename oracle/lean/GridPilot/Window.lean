module

public import GridPilot.Robust

/-! # The window of a pilot

With nearly the probability of the lattice model, an open event holds for the costs of every target
g for which g - f varies little on the window. The costs are those of g minus its error at x, up to
a cell sum. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridPilot
open GeneralPilot SharpRisk GridGeneral
variable {f f' : ℝ → ℝ} {n : ℕ} {G : ℕ → ℕ} {l x a : ℝ} {o L : ℕ} {U : Set (ℕ → ℕ → ℝ)}

/-- G³/n has a limit. -/
theorem crit_cube (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) :
    Tendsto (fun n : ℕ => (G n:ℝ)^3 / n) atTop (𝓝 (l^3)) := by
  refine (hG.pow 3).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_pow, ← Real.rpow_natCast ((n:ℝ)^(1/3:ℝ)), ← Real.rpow_mul hn'.le]; norm_num

theorem energy_nonneg (g : ℝ → ℝ) : 0 ≤ 2 + ∫ x in (0:ℝ)..1, g x ^ 2 := by
  have : 0 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  positivity

/-- All count errors on the window are of the order of one cell. -/
def Quiet (f : ℝ → ℝ) (n G k L : ℕ) (κ : ℝ) : Set (Fin n → ℝ) :=
  ⋂ p ∈ Finset.range L, ⋂ j ∈ Finset.Ioc 0 L,
    {X | |massErr f X (gp G (k+p)) (gp G (k+p+j))| ≤ κ * (j * max (j:ℝ) (1:ℕ)) / (G:ℝ)^2} ∪
      {_X | G < k+p+j}

theorem quiet_measurable (f : ℝ → ℝ) (n G k L : ℕ) (κ : ℝ) :
    MeasurableSet (Quiet f n G k L κ) := by
  refine Finset.measurableSet_biInter _ fun p _ => Finset.measurableSet_biInter _ fun j _ =>
    MeasurableSet.union (measurableSet_le ?_ measurable_const) (MeasurableSet.const _)
  exact continuous_abs.measurable.comp ((measurable_sampleMass n _ _).sub_const _)

theorem quiet_prob (hD : Dens f f') (hn : 0 < n) {G : ℕ} (hG : 0 < G) {κ : ℝ} (hκ : 0 < κ)
    (k L : ℕ) : (iidLaw (densLaw f) n).real (Quiet f n G k L κ)ᶜ ≤
      L*(L*((2 + ∫ x in (0:ℝ)..1, f' x ^ 2) * ((G:ℝ)^3/n) / κ^2)) := by
  have := hD.prob
  have hS := energy_nonneg f'
  set A := (2 + ∫ x in (0:ℝ)..1, f' x ^ 2) * ((G:ℝ)^3/n) / κ^2 with hA
  have hA0 : 0 ≤ A := by positivity
  simp only [Quiet, compl_iInter]
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (L*A)
    fun p _ => (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ A
      fun j hj => ?_).trans_eq (by simp))).trans_eq (by simp))
  have hj := Finset.mem_Ioc.1 hj
  by_cases h : G < k+p+j
  · refine le_of_eq_of_le ?_ hA0
    simp [h]
  · refine (measureReal_mono (fun X hX => ?_)).trans ((cell_cheb hD hn hG hκ one_pos hj.1
      (not_lt.1 h)).trans ?_)
    · simp only [compl_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq] at hX
      exact hX.1
    · have h1 : (1:ℝ) ≤ j := by exact_mod_cast hj.1
      have h2 : 1/(j:ℝ)^2 ≤ 1 := by
        rw [div_le_one (by positivity)]; exact one_le_pow₀ h1
      rw [Nat.cast_one, mul_one]
      exact mul_le_of_le_one_right hA0 h2

/-- The target g with its error at the site s removed. -/
def centred (f g : ℝ → ℝ) (s : ℝ) (y : ℝ) : ℝ := g y + -(g s - f s)

theorem centred_cont {g : ℝ → ℝ} (hg : Continuous g) (s : ℝ) : Continuous (centred f g s) := by
  unfold centred; fun_prop

theorem pilot_window (hD : Dens f f') (hl : 0 < l)
    (hG : Tendsto (fun n : ℕ => (G n:ℝ) / (n:ℝ)^(1/3:ℝ)) atTop (𝓝 l)) (hx : x ∈ Ioo (0:ℝ) 1)
    (hd : HasDerivAt f a x) (hoL : o ≤ L) (hU : IsOpen U) (hL : Sees U L) {ε : ℝ} (hε : 0 < ε) :
    ∃ k₀ : ℕ, ∃ E : ∀ n : ℕ, Set (Fin n → ℝ), (∀ n, MeasurableSet (E n)) ∧
      (∀ᶠ n in atTop, gaussLaw.real {ξ | modelCost a (f x) (1/l) ξ ∈ U} - ε <
        (iidLaw (densLaw f) n).real (E n)) ∧
      ∀ k ≥ k₀, ∀ᶠ n in atTop, ∀ X ∈ E n, ∀ g : ℝ → ℝ, Continuous g →
        Win k (G n) ⌊(G n:ℝ)*x⌋₊ (fun y => g y - f y) → ∃ F : ℕ → ℝ,
          (fun i j => cellCost (centred f g (gp (G n) ⌊(G n:ℝ)*x⌋₊)) X
            (gp (G n) (winStart (G n) o x)) (1/G n) i j + (F j - F i)) ∈ U := by
  have := hD.prob
  obtain ⟨δ, hδ, E, hE1, hE2, hE3⟩ := window_robust hD hl hG hx hd o L hU hL (half_pos hε)
  have hS := energy_nonneg f'
  set S := 2 + ∫ x in (0:ℝ)..1, f' x ^ 2
  -- the noise level
  set K₀ := (L:ℝ)*(L*(S*(l^3+1))) with hK₀
  have hK0 : 0 ≤ K₀ := by positivity
  set κ := 2*K₀/ε + 1 with hκ
  have hκ1 : 1 ≤ κ := by rw [hκ]; linarith [show 0 ≤ 2*K₀/ε by positivity]
  have hκ0 : 0 < κ := by linarith
  have hκ2 : K₀/κ^2 ≤ ε/2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : K₀ ≤ ε/2*κ := by rw [hκ]; field_simp; linarith
    nlinarith [mul_nonneg (mul_nonneg hε.le hκ0.le) (sub_nonneg.2 hκ1)]
  -- f near x
  obtain ⟨r, hr, hlip⟩ : ∃ r > 0, ∀ y, |y-x| < r → |f y - f x| ≤ (|a|+1)*|y-x| := by
    have h1 := (hasDerivAt_iff_isLittleO.1 hd).def one_pos
    obtain ⟨r, hr, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨r, hr, fun y hy => ?_⟩
    have h3 := h2 (y := y) (by rwa [Real.dist_eq])
    simp only [Real.norm_eq_abs, smul_eq_mul, one_mul] at h3
    have h4 := abs_add_le (f y - f x - (y-x)*a) ((y-x)*a)
    rw [sub_add_cancel, abs_mul] at h4
    linarith
  set K := κ*((L:ℝ)*L) + (|a|+1)*(o+L+1)*L with hK
  have hKn : 0 ≤ K := by positivity
  have hD3 := crit_width hl hG
  set D := (1/l)^3 + 1
  have hDp : 0 < D := by positivity
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt (2*K*D/δ)
  refine ⟨max k₁ (L+1), fun n => E n ∩ Quiet f n (G n) (winStart (G n) o x) L κ,
    fun n => (hE1 n).inter (quiet_measurable _ _ _ _ _ _), ?_, fun k hk => ?_⟩
  · filter_upwards [hE3, eventually_gt_atTop 0, crit_pos hl hG,
      (crit_cube hG).eventually_le_const (lt_add_one _)] with n h1 hn hGn h2
    have h3 := quiet_prob hD hn hGn hκ0 (winStart (G n) o x) L
    have h4 : (L:ℝ)*(L*(S * ((G n:ℝ)^3/n) / κ^2)) ≤ ε/2 := by
      refine le_trans ?_ hκ2
      rw [hK₀, show (L:ℝ)*(L*(S * ((G n:ℝ)^3/n) / κ^2)) = L*(L*(S * ((G n:ℝ)^3/n))) / κ^2 by ring]
      gcongr
    have h5 := measureReal_union_le (μ := iidLaw (densLaw f) n)
      (E n ∩ Quiet f n (G n) (winStart (G n) o x) L κ) (Quiet f n (G n) (winStart (G n) o x) L κ)ᶜ
    have h6 : E n ⊆ (E n ∩ Quiet f n (G n) (winStart (G n) o x) L κ) ∪
        (Quiet f n (G n) (winStart (G n) o x) L κ)ᶜ := fun X hX => by
      by_cases h : X ∈ Quiet f n (G n) (winStart (G n) o x) L κ
      · exact Or.inl ⟨hX, h⟩
      · exact Or.inr h
    have h7 := measureReal_mono (μ := iidLaw (densLaw f) n) h6
    linarith
  have hk1 : k₁ ≤ k := (le_max_left _ _).trans hk
  have hk2 : L+1 ≤ k := (le_max_right _ _).trans hk
  have hk' : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  filter_upwards [win_ok hl hG hx o L, eventually_gt_atTop 0,
    (crit_atTop hl hG).eventually_gt_atTop ((o+L+1)/r), hD3.eventually_le_const (lt_add_one _)]
    with n ⟨hGn, h1, h2⟩ hn h3 h4 X hX g hg hW
  have hG' : (0:ℝ) < G n := by exact_mod_cast hGn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [div_lt_iff₀ hr] at h3
  set st := winStart (G n) o x
  set i₀ := ⌊(G n:ℝ)*x⌋₊
  obtain ⟨s1, s2⟩ := site_near hGn hx.1.le
  let e (y : ℝ) : ℝ := g y - f y - (g (gp (G n) i₀) - f (gp (G n) i₀))
  have he : Continuous e := by have := hD.cont; fun_prop
  have hce : centred f g (gp (G n) i₀) = fun y => f y + e y := by
    funext y; simp only [centred, e]; ring
  refine ⟨fun i => -cellSum f e n (G n) st (f x) i, hE2 n X hX.1 _ fun i j hij hj => ?_⟩
  simp only [hce, cost_pilot hD.cont he X (G n) st (f x) i j]
  rw [show ∀ c p q r : ℝ, c + p + (q - r) + (-q - -r) - c = p by intros; ring]
  -- the window
  have hmem (y) (hy : y ∈ Icc (gp (G n) (st+i)) (gp (G n) (st+j))) :
      gp (G n) st ≤ y ∧ y ≤ gp (G n) (st+L) :=
    ⟨((gp_le hGn).2 (by omega)).trans hy.1, hy.2.trans ((gp_le hGn).2 (by omega))⟩
  have e1 : gp (G n) (st+L) = gp (G n) st + L/G n := by unfold gp; push_cast; ring
  have e2 : gp (G n) i₀ = gp (G n) st + o/G n := by rw [← h1]; unfold gp; push_cast; ring
  have hyx (y) (hy : y ∈ Icc (gp (G n) (st+i)) (gp (G n) (st+j))) : |y-x| ≤ (o+L+1)/G n := by
    have h5 := hmem y hy
    have a1 : 0 ≤ (o:ℝ)/G n := by positivity
    have a2 : 0 ≤ (L:ℝ)/G n := by positivity
    have a3 : 0 ≤ 1/(G n:ℝ) := by positivity
    rw [add_div, add_div, abs_le]
    constructor <;> linarith
  have q1 : ((j-i:ℕ):ℝ) ≤ L := by exact_mod_cast (by omega : j-i ≤ L)
  have q2 : (1:ℝ) ≤ ((j-i:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ j-i)
  have b1 : |massErr f X (gp (G n) (st+i)) (gp (G n) (st+j))| ≤ κ*((L:ℝ)*L)/(G n:ℝ)^2 := by
    have h5 := hX.2
    simp only [Quiet, mem_iInter] at h5
    rcases h5 i (Finset.mem_range.2 (by omega)) (j-i) (Finset.mem_Ioc.2 ⟨by omega, by omega⟩)
      with h6 | h6
    · rw [mem_ofPred_eq, show st+i+(j-i) = st+j by omega] at h6
      refine h6.trans ?_
      have : max ((j-i:ℕ):ℝ) ((1:ℕ):ℝ) ≤ L := max_le q1 (by push_cast; linarith)
      gcongr
    · have h6 : G n < st+i+(j-i) := h6
      omega
  have b2 (y) (hy : y ∈ Icc (gp (G n) (st+i)) (gp (G n) (st+j))) :
      |f y - f x| ≤ (|a|+1)*((o+L+1)/G n) := by
    have h5 := hyx y hy
    refine (hlip y (h5.trans_lt ?_)).trans (by gcongr)
    rwa [div_lt_iff₀ hG', mul_comm]
  have b3 (y) (hy : y ∈ Icc (gp (G n) (st+i)) (gp (G n) (st+j))) : |e y| ≤ 1/(k*G n) := by
    have h5 := hmem y hy
    have h6 : gp (G n) (st+L) ≤ 1 := (gp_le_one hGn).2 h2
    refine hW y ⟨(gp_nonneg _ _).trans h5.1, h5.2.trans h6⟩ _ ⟨gp_nonneg _ _,
      s1.trans hx.2.le⟩ (((gp_le hGn).2 (by omega)).trans h5.1)
      (h5.2.trans ((gp_le hGn).2 (by omega))) ((gp_le hGn).2 (by omega)) ((gp_le hGn).2 (by omega))
  have h5 := pert_bound hD.cont hGn hij b1 b2 b3
  refine h5.trans_lt ?_
  have w1 : gp (G n) (st+j) - gp (G n) (st+i) ≤ L/G n := by
    have := hmem (gp (G n) (st+j)) ⟨(gp_le hGn).2 (by omega), le_rfl⟩
    have := (gp_le hGn).2 (show st ≤ st+i by omega)
    linarith
  have h6 : 2 * n * (κ*((L:ℝ)*L)/(G n:ℝ)^2 + (|a|+1)*((o+L+1)/G n) *
      (gp (G n) (st+j) - gp (G n) (st+i))) * (1/(k*G n)) ≤ 2*K*(n*(1/(G n:ℝ))^3)/k := by
    calc _ ≤ 2 * n * (κ*((L:ℝ)*L)/(G n:ℝ)^2 + (|a|+1)*((o+L+1)/G n) * (L/G n)) * (1/(k*G n)) := by
          gcongr
      _ = _ := by rw [hK]; field_simp
  refine h6.trans_lt ?_
  have h7 : 2*K*(n*(1/(G n:ℝ))^3)/k ≤ 2*K*D/k := by gcongr
  refine h7.trans_lt ?_
  rw [div_lt_iff₀ hk']
  rw [div_lt_iff₀ hδ] at hk₁
  have : (k₁:ℝ) ≤ k := by exact_mod_cast hk1
  nlinarith

end OracleCount.GridPilot
