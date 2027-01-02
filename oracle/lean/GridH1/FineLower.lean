module

public import GridH1.CrossPack
public import GridH1.StripEvent
public import GridH1.CountOrder

/-! Lower bounds from robust crossings, including the full quadratic scale. -/
open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridGeneral
variable {f g : ℝ → ℝ}

private theorem fine_dens (hf : Dens f g) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, C*n ≤ G →
      (iidLaw (densLaw f) n).real {X | gridMinOf f G X <
        c*(n:ℝ)^(2/3:ℝ)/(1+n/√G)} ≤ δ := by
  have := hf.prob
  obtain ⟨a,lo,hi,A,B,O,_,D,β,η,α,hβ,hα,hcalm,ha,_,_,_,sp,_,hD,h⟩ :=
    strip_spot_full hf hne
  have hlo := sp.pos
  have hhi := sp.hi_pos
  let M := 2*hi + 4*(lo*η^2)/β
  have hm : 0 < M := by unfold M; positivity
  have ha' := abs_pos.mpr ha
  let L := √(24*M/|a|)
  have hl : 0 < L := by unfold L; positivity
  let K := 3 + 2*(L*M/β)
  have hk : 0 < K := by unfold K; positivity
  let C := max D (24*M/β)
  have hC : 0 < C := lt_of_lt_of_le (by linarith : 0 < D) (le_max_left _ _)
  refine ⟨α/K,C,by positivity,hC,fun δ hδ => ?_⟩
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h δ hδ,ht.eventually_ge_atTop D,eventually_gt_atTop 0] with n hn hd hn0 G hG
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hg : (0:ℝ) < G := lt_of_lt_of_le (mul_pos hC hn') hG
  have hg0 : 0 < G := by exact_mod_cast hg
  obtain ⟨_,eq,eq'⟩ := cube_scale n
  have hT : (n:ℝ)^(1/3:ℝ) ≤ n := by
    exact le_trans (le_self_pow₀ (hD.trans hd) (by decide : (3:ℕ) ≠ 0)) eq.ge
  obtain ⟨E,_,hp,hX⟩ := hn G (le_trans (mul_le_mul (le_max_left _ _) hT
    (by positivity) hC.le) hG)
  refine (measureReal_mono fun X hx => ?_).trans hp
  intro hxE
  obtain ⟨P,fit,he,_⟩ := min_no_empty hf.cont X hg0
  have supply := ((hX X hxE P fit).2 D le_rfl hd).1
  have mesh : 8*M*(3/G) ≤ β/n := by
    have h1 : 24*M/β*n ≤ G := (mul_le_mul_of_nonneg_right (le_max_right _ _) hn'.le).trans hG
    field_simp at h1 ⊢
    linarith
  have hs : 0 < √(G:ℝ) := by positivity
  have size : 2*M*(3/G) ≤ |a| * (L/√G)^2/4 := by
    rw [div_pow,Real.sq_sqrt hg.le,show L^2 = 24*M/|a| from Real.sq_sqrt (by positivity)]
    field_simp
    linarith
  have count := supply.pack fit hf sp hcalm ha hn0 hg0 hβ (le_refl M)
    (div_pos hl hs) mesh size
  rw [eq',← he] at count
  let x := L/√G/(β/n/M)
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ x by unfold x; positivity)
  have e : x = (L*M/β)*(n/√G) := by unfold x; field_simp
  have bound : ((2*⌈x⌉₊+1:ℕ):ℝ) ≤ K*(1+n/√G) := by
    push_cast
    unfold K
    have h1 : 0 ≤ (n:ℝ)/√G := by positivity
    have h2 : 0 ≤ L*M/β := by positivity
    linarith
  apply (show gridMinOf f G X < _ from hx).not_ge
  rw [div_mul_eq_mul_div, div_right_comm, div_le_iff₀ hk, div_le_iff₀ (by positivity)]
  exact count.trans ((mul_le_mul_of_nonneg_left bound (counts_range f G X).1).trans_eq
    (by ring))

/-- The lower constant is fixed before the tail probability. -/
theorem grid_fine_probability (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, C*n ≤ G →
      (iidLaw (densLaw f) n).real {X | gridMinOf f G X <
        c*(n:ℝ)^(2/3:ℝ)/(1+n/√G)} ≤ δ := by
  obtain ⟨x,hx,hx'⟩ := hne
  have h1 := fine_dens h.dens ⟨x,hx,by rwa [ext_eq hx]⟩
  simpa only [(ext_counts f _ _).1,h.law_ext] using h1

/-- Every fixed positive fraction of n² suffices. The grid may be arbitrarily fine. -/
theorem grid_quadratic_probability (h : H1Density f)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {D : ℝ} (hd : 0 < D) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, D*(n:ℝ)^2 ≤ G →
      (iidLaw (densLaw f) n).real {X | gridMinOf f G X < c*(n:ℝ)^(2/3:ℝ)} ≤ δ := by
  have := h.prob
  obtain ⟨c,C,hc,_,p⟩ := grid_fine_probability h hne
  refine ⟨c/(1+1/√D),by positivity,fun δ hδ => ?_⟩
  filter_upwards [p δ hδ,tendsto_natCast_atTop_atTop.eventually_ge_atTop (C/D),
    eventually_gt_atTop 0] with n hn hC hn0 G hG
  have hg : C*n ≤ G := by
    rw [div_le_iff₀ hd] at hC
    exact le_trans (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg n)) (by linarith)
  have hg' : (0:ℝ) < G := lt_of_lt_of_le (by positivity) hG
  have h1 : (n:ℝ)/√G ≤ 1/√D := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
    simpa only [Real.sqrt_mul hd.le,Real.sqrt_sq (Nat.cast_nonneg n)] using Real.sqrt_le_sqrt hG
  refine (measureReal_mono fun X hx => ?_).trans (hn G hg)
  refine lt_of_lt_of_le (show gridMinOf f G X < _ from hx) ?_
  rw [div_mul_eq_mul_div]
  gcongr

theorem mean_half (h : H1Density f) {n G : ℕ} {J : ℝ} (hJ : 0 ≤ J)
    (h3 : (iidLaw (densLaw f) n).real {X | gridMinOf f G X < J} ≤ 1/2) :
    J/2 ≤ ∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n := by
  have := h.prob
  have hi := (counts_integrable h.dens n G).1
  have hm := (GridH1.counts_measurable h.dens.cont n G).1
  rw [(ext_counts f n G).1, h.law_ext] at hi
  rw [(ext_counts f n G).1] at hm
  have h4 : {X : Fin n → ℝ | gridMinOf f G X < J} = {X | J ≤ gridMinOf f G X}ᶜ := by
    ext X; simp
  rw [h4, probReal_compl_eq_one_sub (measurableSet_le measurable_const hm)] at h3
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg (μ := iidLaw (densLaw f) n)
    (Eventually.of_forall fun X => (counts_range f G X).1) hi J)
  change _ ≤ _ * (iidLaw (densLaw f) n).real _
  nlinarith

theorem grid_fine_mean (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, C*n ≤ G →
      c*(n:ℝ)^(2/3:ℝ)/(1+n/√G) ≤ ∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n := by
  obtain ⟨c,C,hc,hC,p⟩ := grid_fine_probability h hne
  refine ⟨c/2,C,half_pos hc,hC,?_⟩
  filter_upwards [p (1/2) (by norm_num)] with n hn G hG
  exact le_trans (le_of_eq (by ring)) (mean_half h (by positivity) (hn G hG))

theorem grid_quadratic_mean (h : H1Density f)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, f x ≠ 1) {D : ℝ} (hd : 0 < D) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, D*(n:ℝ)^2 ≤ G →
      c*(n:ℝ)^(2/3:ℝ) ≤ ∫ X, gridMinOf f G X ∂iidLaw (densLaw f) n := by
  obtain ⟨c,hc,p⟩ := grid_quadratic_probability h hne hd
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [p (1/2) (by norm_num)] with n hn G hG
  exact le_trans (le_of_eq (by ring)) (mean_half h (by positivity) (hn G hG))

end OracleCount.GridH1
