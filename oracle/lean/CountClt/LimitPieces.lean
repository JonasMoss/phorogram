module

public import CountClt.LimitVar
public import CountClt.LimitZoom
public import CountClt.PiecesNormal
import CountClt.LimitZoomDens
import CountClt.PiecesCutter
import Mathlib.Tactic

/-! # The limit of the variance for densities with finitely many smooth pieces

`PieceSmooth`: f is positive, and [0,1] is a union of finitely many closed intervals on which f is
continuously differentiable with a slope that is not zero. The slope may jump, for example at the
top of a tent. For these densities Var m/n has the same limit v (`count_clt_pieces_near`).

The proof. For a density of the class `Smooth` the variance of the count of a long window is about v
times the expected number of observations in it, and the covariance with the sample size is small
(`smooth_close`). A short part of a piece is a part of such a density in other units
(`exists_zoom`), and variance and covariance do not change (`Zoomed.var`, `Zoomed.cov`). So the
same holds for every window in [0,1] that contains none of finitely many points (`LongClose`). In a
grid only finitely many windows contain one of these points. They add O(n^{2/3}) to the variance
(`grid_close`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot OracleCount.AlmostSure

variable {f φ γ F : ℝ → ℝ} {v c d a b : ℝ} {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ}

/-! ### Long windows -/

/-- In a window, the variance is about v times the number of observations, and the covariance with
the sample size is small. -/
def NearMass (f : ℝ → ℝ) (win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ) (v ϑ : ℝ) (n : ℕ) (a b : ℝ) :
    Prop :=
  |Var[win f n a b; poissonSample (densLaw f) n] - v*(n*∫ x in a..b, f x)| ≤
      ϑ*(n*∫ x in a..b, f x) ∧
    |cov[win f n a b, fun w => (w.1:ℝ); poissonSample (densLaw f) n]| ≤ ϑ*(n*∫ x in a..b, f x)

/-- All long windows in [c,d] are close, except those that contain one of finitely many points. -/
def LongClose (f : ℝ → ℝ) (win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ) (v c d : ℝ) : Prop :=
  ∃ E : Finset ℝ, ∀ ϑ : ℝ, 0 < ϑ → ∃ A : ℝ, 0 < A ∧ ∀ B : ℝ, ∀ᶠ n : ℕ in atTop, ∀ a b, c ≤ a →
    a < b → b ≤ d → (∀ e ∈ E, ¬(a < e ∧ e < b)) → A ≤ (b-a)*(n:ℝ)^(1/3:ℝ) →
    (b-a)*(n:ℝ)^(1/3:ℝ) ≤ B → NearMass f win v ϑ n a b

theorem LongClose.glue {m : ℝ} (h1 : LongClose f win v c m) (h2 : LongClose f win v m d) :
    LongClose f win v c d := by
  classical
  obtain ⟨E, h1⟩ := h1
  obtain ⟨E', h2⟩ := h2
  refine ⟨insert m (E ∪ E'), fun ϑ hϑ => ?_⟩
  obtain ⟨A, hA, h1⟩ := h1 ϑ hϑ
  obtain ⟨A', -, h2⟩ := h2 ϑ hϑ
  refine ⟨max A A', lt_max_of_lt_left hA, fun B => ?_⟩
  filter_upwards [h1 B, h2 B] with n h1 h2 a b ha hab hb he hl hB
  have hm := he m (Finset.mem_insert_self _ _)
  rw [not_and_or, not_lt, not_lt] at hm
  rcases hm with hm | hm
  · exact h2 a b hm hab hb (fun e h => he e (by simp [h])) ((le_max_right _ _).trans hl) hB
  · exact h1 a b ha hab hm (fun e h => he e (by simp [h])) ((le_max_left _ _).trans hl) hB

theorem LongClose.of_le (h : d ≤ c) : LongClose f win v c d :=
  ⟨∅, fun _ _ => ⟨1, one_pos, fun _ => Eventually.of_forall fun _ a b h1 h2 h3 => by
    exact absurd (h1.trans_lt (h2.trans_le h3)) h.not_gt⟩⟩

/-- **Long windows of a density of the class `Smooth`.** -/
theorem smooth_close {V : ℝ → ℝ} (hV : WindowLimit V) (hv : ∀ ϑ : ℝ, 0 < ϑ → ∃ L₁ : ℝ, 0 < L₁ ∧
    ∀ L, L₁ ≤ L → |V L/L - v| ≤ ϑ) (h : Smooth φ γ) (hw : IsWin win) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    ∃ A : ℝ, 0 < A ∧ ∀ B : ℝ, ∀ᶠ n : ℕ in atTop, ∀ a b, 0 ≤ a → a < b → b ≤ 1 →
      A ≤ (b-a)*(n:ℝ)^(1/3:ℝ) → (b-a)*(n:ℝ)^(1/3:ℝ) ≤ B → NearMass φ win v ϑ n a b := by
  obtain ⟨c, C, hc, hC, hu⟩ := h.unit_bounds
  obtain ⟨L₁, hL₁, h1⟩ := hv (ϑ/2) (by positivity)
  let D := 1 + ϑ/2 + |v|
  have hD : 1 ≤ D := by have := abs_nonneg v; simp only [D]; linarith
  obtain ⟨e, he, e1, e2⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ L₁/4 ∧ 3*e*D ≤ ϑ/2*(L₁/2) := by
    refine ⟨min (L₁/4) (ϑ/2*(L₁/2)/(3*D)), by positivity, min_le_left _ _, ?_⟩
    have := min_le_right (L₁/4) (ϑ/2*(L₁/2)/(3*D))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  refine ⟨C*L₁, by positivity, fun B => ?_⟩
  have u0 : ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc (0:ℝ) 1, 0 < unitLen φ γ n x :=
    (eventually_gt_atTop 0).mono fun n hn x hx => h.unitLen_pos hn hx
  have u1 (e : ℝ) (he : 0 < e) : ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc (0:ℝ) 1, unitLen φ γ n x ≤ e := by
    filter_upwards [scale_tendsto.eventually_ge_atTop (C/e), eventually_gt_atTop 0]
      with n hn hn0 x hx
    have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn0) _
    refine (hu n hn0 x hx).1.2.trans ?_
    rw [div_le_iff₀ hT]
    rwa [div_le_iff₀ he, mul_comm] at hn
  have uni {Φ : ℕ → ℝ → ℝ → ℝ} {G : ℝ → ℝ} (hG : ∀ L, 0 < L → ∀ a b, WinSeq φ γ L a b →
      Tendsto (fun n => Φ n (a n) (b n)) atTop (𝓝 (G L))) :=
    uniform_win (f := φ) (g := γ) u0 u1 hL₁ (tendsto_const_nhds (x := L₁))
      (tendsto_const_nhds (x := B/c)) (fun L hL _ a b hs => hG L (hL₁.trans_le hL) a b hs) he
  have k1 := uni (Φ := fun n a b => Var[win φ n a b; poissonSample (densLaw φ) n]/unitMass φ γ n a)
    (G := V) fun L hL a b hs => (hV L hL φ γ h a b hs win hw).1
  have k2 := uni (Φ := fun n a b =>
    cov[win φ n a b, fun w => (w.1:ℝ); poissonSample (densLaw φ) n]/unitMass φ γ n a)
    (G := fun _ => 0) fun L hL a b hs => (hV L hL φ γ h a b hs win hw).2
  have k3 := uni (Φ := fun n a b => n*(∫ x in a..b, φ x)/unitMass φ γ n a) (G := fun L => L)
    fun L hL a b hs => hs.mass_ratio h
  filter_upwards [k1, k2, k3, eventually_gt_atTop 0] with n k1 k2 k3 hn a b ha hab hb hA hB
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hm : a ∈ Icc (0:ℝ) 1 := ⟨ha, hab.le.trans hb⟩
  have hℓ := h.unitLen_pos hn hm
  have hN := h.unitMass_pos hn hm
  obtain ⟨b1, b2⟩ := (hu n hn a hm).1
  have hg := sub_pos.mpr hab
  have l1 : L₁ ≤ (b-a)/unitLen φ γ n a := by
    rw [le_div_iff₀ hℓ]
    calc L₁*unitLen φ γ n a ≤ L₁*(C/(n:ℝ)^(1/3:ℝ)) := by gcongr
      _ = C*L₁/(n:ℝ)^(1/3:ℝ) := by ring
      _ ≤ b - a := (div_le_iff₀ hT).mpr hA
  have l2 : (b-a)/unitLen φ γ n a ≤ B/c := by
    rw [div_le_div_iff₀ hℓ hc]
    rw [div_le_iff₀ hT] at b1
    calc (b-a)*c ≤ (b-a)*(unitLen φ γ n a*(n:ℝ)^(1/3:ℝ)) := by gcongr
      _ = (b-a)*(n:ℝ)^(1/3:ℝ)*unitLen φ γ n a := by ring
      _ ≤ _ := by gcongr
  obtain ⟨L, g1, -, g2, g3⟩ := k1 a b ha hab hb l1 l2
  obtain ⟨-, -, -, -, g4⟩ := k2 a b ha hab hb l1 l2
  obtain ⟨L', -, -, g5, g6⟩ := k3 a b ha hab hb l1 l2
  set M := n*∫ x in a..b, φ x
  set N := unitMass φ γ n a
  have hL := hL₁.trans_le g1
  have hx : |M/N - L| ≤ 3*e := by
    obtain ⟨p1, p2⟩ := abs_le.mp g2
    obtain ⟨p3, p4⟩ := abs_le.mp g5
    obtain ⟨p5, p6⟩ := abs_le.mp g6
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h2 : |V L - v*L| ≤ ϑ/2*L := by
    have e : V L - v*L = (V L/L - v)*L := by field_simp
    rw [e, abs_mul, abs_of_pos hL]
    exact mul_le_mul_of_nonneg_right (h1 L g1) hL.le
  have h3 := window_part hN (by positivity) hx (g3.trans (by linarith)) h2
  rw [mul_div_cancel₀ _ hN.ne'] at h3
  have h4 : L₁/2*N ≤ M := by
    rw [← le_div_iff₀ hN]
    obtain ⟨p3, p4⟩ := abs_le.mp g5
    obtain ⟨p5, p6⟩ := abs_le.mp g6
    linarith
  have h5 : 3*e*D*N ≤ ϑ/2*M := by
    calc 3*e*D*N ≤ ϑ/2*(L₁/2)*N := by gcongr
      _ = ϑ/2*(L₁/2*N) := by ring
      _ ≤ _ := by gcongr
  constructor
  · refine h3.trans ?_
    change ϑ/2*M + 3*e*D*N ≤ ϑ*M
    linarith
  · rw [sub_zero, abs_div, abs_of_pos hN, div_le_iff₀ hN] at g4
    have h6 : e*N ≤ 3*e*D*N := by
      have : e ≤ 3*e*D := by nlinarith
      gcongr
    have h7 : 0 ≤ ϑ/2*M := (by positivity : 0 ≤ 3*e*D*N).trans h5
    linarith

/-- The same for a part of f that is such a density in other units. -/
theorem zoom_close {V : ℝ → ℝ} (hV : WindowLimit V) (hv : ∀ ϑ : ℝ, 0 < ϑ → ∃ L₁ : ℝ, 0 < L₁ ∧
    ∀ L, L₁ ≤ L → |V L/L - v| ≤ ϑ) (h : Smooth φ γ) (hw : IsWin win) (hf : Continuous f)
    (hd : H1Density f) {s t : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (hd1 : d ≤ 1) (h0 : 0 ≤ t + s*c)
    (h1 : t + s*d ≤ 1) (he : ∀ y ∈ Icc c d, f y = s*φ (t+s*y)) : LongClose f win v c d := by
  refine ⟨∅, fun ϑ hϑ => ?_⟩
  obtain ⟨A, hA, h2⟩ := smooth_close hV hv h hw hϑ
  refine ⟨A/s, by positivity, fun B => ?_⟩
  filter_upwards [h2 (s*B), eventually_gt_atTop 0] with n h2 hn a b ha hab hb _ hl hB
  have hz : Zoomed f φ n n t s c d := ⟨hn, hn, hs, hc, hd1, h0, h1, fun x hx => by
    rw [he x hx]; ring⟩
  have hm := zoom_mono (t := t) hs
  have e1 : ((t+s*b)-(t+s*a))*(n:ℝ)^(1/3:ℝ) = s*((b-a)*(n:ℝ)^(1/3:ℝ)) := by ring
  have h3 := h2 (t+s*a) (t+s*b) (h0.trans (hm.monotone ha)) (hm hab) ((hm.monotone hb).trans h1)
    (by rw [e1]; rw [div_le_iff₀ hs] at hl; linarith) (by rw [e1]; gcongr)
  rw [NearMass] at h3 ⊢
  rw [hz.var hd h.sloped.h1 hf h.cont hw ha hab hb, hz.cov hd h.sloped.h1 hf h.cont hw ha hab hb,
    hz.mass ha hab.le hb]
  exact h3

/-- **Long windows in a smooth piece.** -/
theorem piece_close {V : ℝ → ℝ} (hV : WindowLimit V) (hv : ∀ ϑ : ℝ, 0 < ϑ → ∃ L₁ : ℝ, 0 < L₁ ∧
    ∀ L, L₁ ≤ L → |V L/L - v| ≤ ϑ) (hw : IsWin win) (hf : Continuous f) (hd : H1Density f)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hF : ContDiff ℝ 1 F)
    (h0 : ∀ y ∈ Icc a b, 0 < F y ∧ deriv F y ≠ 0) (he : ∀ y ∈ Icc a b, f y = F y) :
    LongClose f win v a b := by
  obtain ⟨δ, s, hδ, hs, h⟩ := exists_zoom hF hab h0
  have short (c d : ℝ) (hc : a ≤ c) (hdb : d ≤ b) (hcd : d - c ≤ δ) : LongClose f win v c d := by
    rcases le_or_gt d c with h1 | h1
    · exact .of_le h1
    · obtain ⟨φ, γ, t, p1, p2, p3, p4⟩ := h c d hc h1 hdb hcd
      exact zoom_close hV hv p1 hw hf hd hs (ha.trans hc) (hdb.trans hb) p2 p3 fun y hy => by
        rw [he y ⟨hc.trans hy.1, hy.2.trans hdb⟩, p4 y hy]
  have key (m : ℕ) : ∀ c d, a ≤ c → d ≤ b → d - c ≤ m*δ → LongClose f win v c d := by
    induction m with
    | zero => intro c d _ _ h3; exact .of_le (by simpa using h3)
    | succ m ih =>
      intro c d h1 h2 h3
      push_cast at h3
      rcases le_or_gt d (c+δ) with h4 | h4
      · exact short c d h1 h2 (by linarith)
      · exact (short c (c+δ) h1 (h4.le.trans h2) (by linarith)).glue
          (ih (c+δ) d (by linarith) h2 (by linarith))
  obtain ⟨m, hm⟩ := exists_nat_ge ((b-a)/δ)
  exact key m a b le_rfl le_rfl ((div_le_iff₀ hδ).mp hm)

/-! ### The class -/

/-- **Finitely many smooth pieces.** On each closed piece f is continuously differentiable, and its
slope is not zero. -/
structure PieceSmooth (f : ℝ → ℝ) : Prop where
  pos : ∀ y ∈ Icc (0:ℝ) 1, 0 < f y
  mass : ∫ y in (0:ℝ)..1, f y = 1
  pieces : ∃ (k : ℕ) (x : ℕ → ℝ), x 0 = 0 ∧ x k = 1 ∧ Monotone x ∧ ∀ i < k, ∃ F : ℝ → ℝ,
    ContDiff ℝ 1 F ∧ ∀ y ∈ Icc (x i) (x (i+1)), f y = F y ∧ deriv F y ≠ 0

theorem PieceSmooth.congr {g : ℝ → ℝ} (h : PieceSmooth f) (hg : ∀ x ∈ Icc (0:ℝ) 1, g x = f x) :
    PieceSmooth g where
  pos x hx := by rw [hg x hx]; exact h.pos x hx
  mass := (intervalIntegral.integral_congr fun x hx =>
    hg x (by rwa [uIcc_of_le zero_le_one] at hx)).trans h.mass
  pieces := by
    obtain ⟨k, x, h0, h1, hx, h2⟩ := h.pieces
    refine ⟨k, x, h0, h1, hx, fun i hi => ?_⟩
    obtain ⟨F, hF, h3⟩ := h2 i hi
    exact ⟨F, hF, fun y hy => ⟨by rw [hg y ⟨h0 ▸ (hx i.zero_le).trans hy.1,
      h1 ▸ hy.2.trans (hx hi)⟩, (h3 y hy).1], (h3 y hy).2⟩⟩

/-- A smooth piece is steep. -/
theorem steep_of_contDiff (hF : ContDiff ℝ 1 F) (h0 : ∀ y ∈ Icc a b, deriv F y ≠ 0) :
    ∃ Λ : ℝ, 0 < Λ ∧ SteepOn Λ F a b := by
  rcases lt_or_ge b a with hab | hab
  · exact ⟨1, one_pos, .inl fun x y h1 h2 h3 => absurd (h1.trans (h2.trans h3)) hab.not_ge⟩
  have hdc : Continuous (deriv F) := hF.continuous_deriv le_rfl
  have up {G : ℝ → ℝ} (hG : ContDiff ℝ 1 G) (h1 : ∀ y ∈ Icc a b, 0 < deriv G y) :
      ∃ Λ : ℝ, 0 < Λ ∧ UpOn Λ G a b := by
    have hc : ContinuousOn (deriv G) (Icc a b) := (hG.continuous_deriv le_rfl).continuousOn
    have hne : (Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
    obtain ⟨p, hp, hmin⟩ := isCompact_Icc.exists_isMinOn hne hc
    obtain ⟨q, -, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hc
    have hm := h1 p hp
    refine ⟨max (deriv G p)⁻¹ (deriv G q), lt_max_of_lt_left (inv_pos.mpr hm), ?_⟩
    intro x y hx hxy hy
    have hd : DifferentiableOn ℝ G (interior (Icc a b)) :=
      (hG.differentiable one_ne_zero).differentiableOn
    have hs := interior_subset (s := Icc a b)
    have mx : x ∈ Icc a b := ⟨hx, hxy.trans hy⟩
    have my : y ∈ Icc a b := ⟨hx.trans hxy, hy⟩
    have h2 := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hG.continuous.continuousOn hd
      (fun z hz => hmin (hs hz)) x mx y my hxy
    have h3 := (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hG.continuous.continuousOn hd
      (fun z hz => hmax (hs hz)) x mx y my hxy
    have h4 := sub_nonneg.mpr hxy
    constructor
    · refine le_trans ?_ h2
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (inv_le_of_inv_le₀ hm (le_max_left _ _)) h4
    · exact h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) h4)
  have h2 : (∀ x ∈ Icc a b, 0 < deriv F x) ∨ ∀ x ∈ Icc a b, deriv F x < 0 := by
    by_contra! h
    obtain ⟨⟨x, hx, h3⟩, y, hy, h4⟩ := h
    obtain ⟨z, hz, h5⟩ := isPreconnected_Icc.intermediate_value hx hy hdc.continuousOn ⟨h3, h4⟩
    exact h0 z hz h5
  rcases h2 with h2 | h2
  · obtain ⟨Λ, hΛ, h⟩ := up hF h2
    exact ⟨Λ, hΛ, .inl h⟩
  · obtain ⟨Λ, hΛ, h⟩ := up (G := fun x => -F x) hF.neg fun x hx => by
      rw [deriv.fun_neg]; exact neg_pos.mpr (h2 x hx)
    exact ⟨Λ, hΛ, .inr h⟩

theorem PieceSmooth.kinked (h : PieceSmooth f) : Kinked f := by
  obtain ⟨k, x, h0, h1, hx, h2⟩ := h.pieces
  choose F hF h3 using h2
  have h4 (i : ℕ) (hi : i < k) := steep_of_contDiff (hF i hi) fun y hy => (h3 i hi y hy).2
  choose Λ hΛ h5 using h4
  let S : ℝ := 1 + ∑ i : Fin k, Λ i i.2
  have hS (i : ℕ) (hi : i < k) : Λ i hi ≤ S := by
    have := Finset.single_le_sum (f := fun i : Fin k => Λ i i.2) (fun i _ => (hΛ i i.2).le)
      (Finset.mem_univ ⟨i, hi⟩)
    simp only [S]; dsimp only at this; linarith
  have hS0 : 0 < S := by
    have : 0 ≤ ∑ i : Fin k, Λ i i.2 := Finset.sum_nonneg fun i _ => (hΛ i i.2).le
    simp only [S]; linarith
  exact kinked_of_pieces h.pos h.mass h0 h1 hx hS0 fun i hi =>
    ((h5 i hi).mono (hΛ i hi) (hS i hi)).congr fun y hy => (h3 i hi y hy).1

/-- The class of `count_clt_near` is the case of one piece. -/
theorem PieceSmooth.of_sloped (hs : Sloped f) (hd : ContDiff ℝ 1 f) : PieceSmooth f := by
  have hdc : Continuous (deriv f) := hd.continuous_deriv le_rfl
  have h : Smooth f (deriv f) := ⟨hd.continuous, hs, hdc, fun x _ => by
    rw [intervalIntegral.integral_deriv_eq_sub
      (fun y _ => (hd.differentiable one_ne_zero).differentiableAt) (hdc.intervalIntegrable _ _)]
    ring⟩
  refine ⟨hs.pos, hs.mass, 1, fun i => i, by simp, by simp, Nat.mono_cast, fun i hi =>
    ⟨f, hd, fun y hy => ⟨rfl, h.ne ?_⟩⟩⟩
  obtain rfl : i = 0 := by omega
  simpa using hy

/-- **The tent** with its top at 1/2 is in the class. -/
theorem pieceSmooth_tent : PieceSmooth fun x => 3/2 - 2*|x - 1/2| := by
  refine ⟨kinked_tent.pos, kinked_tent.mass, 2, fun i => (i:ℝ)/2, by simp, by norm_num,
    fun i j h => by dsimp only; gcongr, fun i hi => ?_⟩
  have hd (a b : ℝ) (y : ℝ) : deriv (fun x => a + b*x) y = b := by
    simp
  interval_cases i
  · refine ⟨fun x => 1/2 + 2*x, by fun_prop, fun y hy => ⟨?_, by rw [hd]; norm_num⟩⟩
    have h2 : y ≤ 1/2 := by simpa using hy.2
    rw [abs_of_nonpos (by linarith)]; ring
  · refine ⟨fun x => 5/2 + (-2)*x, by fun_prop, fun y hy => ⟨?_, by rw [hd]; norm_num⟩⟩
    have h2 : 1/2 ≤ y := by simpa using hy.1
    rw [abs_of_nonneg (by linarith)]; ring

/-- Long windows of a density with finitely many smooth pieces. -/
theorem PieceSmooth.long_close {V : ℝ → ℝ} (hV : WindowLimit V) (hv : ∀ ϑ : ℝ, 0 < ϑ →
    ∃ L₁ : ℝ, 0 < L₁ ∧ ∀ L, L₁ ≤ L → |V L/L - v| ≤ ϑ) (hw : IsWin win) (h : PieceSmooth f)
    (hf : Continuous f) : LongClose f win v 0 1 := by
  have hd := h.kinked.h1
  obtain ⟨k, x, h0, h1, hx, h2⟩ := h.pieces
  have key (i : ℕ) (hi : i ≤ k) : LongClose f win v 0 (x i) := by
    induction i with
    | zero => exact .of_le h0.le
    | succ i ih =>
      obtain ⟨F, hF, h3⟩ := h2 i hi
      have a0 : 0 ≤ x i := h0 ▸ hx i.zero_le
      have a1 : x (i+1) ≤ 1 := h1 ▸ hx hi
      refine (ih (by omega)).glue (piece_close hV hv hw hf hd a0 (hx i.le_succ) a1 hF
        (fun y hy => ⟨?_, (h3 y hy).2⟩) fun y hy => (h3 y hy).1)
      rw [← (h3 y hy).1]
      exact h.pos y ⟨a0.trans hy.1, hy.2.trans a1⟩
  exact h1 ▸ key k le_rfl

/-! ### The sum over a grid -/

/-- A sum with few bad terms. -/
theorem sum_few_bad {N R : ℕ} {J : Finset ℕ} {Φ : ℕ → ℝ} {m q ϑ : ℝ} (hm : 0 ≤ m) (hϑ : 0 ≤ ϑ)
    (hq : 0 ≤ q) (h1 : ∀ j < N, j ∉ J → |Φ j - v*m| ≤ ϑ*m) (h2 : ∀ j < N, j ∈ J → |Φ j| ≤ q)
    (hJ : J.card ≤ R) :
    |∑ j ∈ Finset.range N, Φ j - v*(N*m)| ≤ ϑ*(N*m) + R*(q + |v| * m) := by
  classical
  have h0 : 0 ≤ q + |v| * m := by positivity
  have key (j) (hj : j ∈ Finset.range N) :
      |Φ j - v*m| ≤ ϑ*m + if j ∈ J then q + |v| * m else 0 := by
    have hj := Finset.mem_range.mp hj
    split_ifs with h
    · have h3 : |v*m| = |v| * m := by rw [abs_mul, abs_of_nonneg hm]
      have h4 : 0 ≤ ϑ*m := by positivity
      exact (abs_sub _ _).trans (by linarith [h2 j hj h])
    · rw [add_zero]; exact h1 j hj h
  have e : ∑ j ∈ Finset.range N, Φ j - v*(N*m) = ∑ j ∈ Finset.range N, (Φ j - v*m) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum key).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_ite,
    Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have h5 : ((Finset.range N).filter fun j => j ∈ J).card ≤ R :=
    (Finset.card_le_card fun j hj => (Finset.mem_filter.mp hj).2).trans hJ
  have h6 : (((Finset.range N).filter fun j => j ∈ J).card : ℝ) ≤ R := by exact_mod_cast h5
  have := mul_le_mul_of_nonneg_right h6 h0
  linarith

/-- Few windows of a grid contain one of the points of E. -/
theorem few_bad {p : ℕ → ℝ} (hp : Monotone p) (E : Finset ℝ) (N : ℕ) : ∃ J : Finset ℕ,
    J.card ≤ E.card ∧ ∀ j < N, j ∉ J → ∀ e ∈ E, ¬(p j < e ∧ e < p (j+1)) := by
  classical
  refine ⟨E.biUnion fun e => (Finset.range N).filter fun j => p j < e ∧ e < p (j+1), ?_, ?_⟩
  · refine (Finset.card_biUnion_le_card_mul _ _ 1 fun e _ => ?_).trans (mul_one _).le
    refine Finset.card_le_one.mpr fun i hi j hj => ?_
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hi
    obtain ⟨-, h3, h4⟩ := Finset.mem_filter.mp hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := hp (Nat.succ_le_of_lt h); linarith
    · have := hp (Nat.succ_le_of_lt h); linarith
  · intro j hj h e he h1
    exact h (Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, h1⟩⟩)

theorem abs_cov_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    |cov[X, Y; P]| ≤ √Var[X; P] * √Var[Y; P] := by
  have h1 := cov_le_sd hX.neg hY
  rw [covariance_neg_left, variance_neg] at h1
  exact abs_le.mpr ⟨by linarith, cov_le_sd hX hY⟩

/-- A crude bound for the variance of a window. -/
theorem crude_var (hr : Regular f) {A : ℝ} (hA : 0 < A) (B : ℝ) : ∃ D : ℝ, 0 < D ∧
    ∀ᶠ n : ℕ in atTop, ∀ a b, 0 ≤ a → a < b → b ≤ 1 → A ≤ (b-a)*(n:ℝ)^(1/3:ℝ) →
      (b-a)*(n:ℝ)^(1/3:ℝ) ≤ B → ∀ win, IsWin win →
        Var[win f n a b; poissonSample (densLaw f) n] ≤ D*((n:ℝ)^(1/3:ℝ))^2 := by
  have := hr.h1.prob
  obtain ⟨M, hM⟩ := envelope hr.cont hr.h1 hr.pos hr.lip hA
  refine ⟨(|M 2| + 1)*(B^2+1), by positivity, ?_⟩
  filter_upwards [hM, eventually_gt_atTop 0] with n hM hn a b ha hab hb hl hB win hw
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos hn' _
  have e1 : (n:ℝ)^(-(1/3):ℝ) = ((n:ℝ)^(1/3:ℝ))⁻¹ := Real.rpow_neg hn'.le _
  have e2 : (n:ℝ)^(2/3:ℝ) = ((n:ℝ)^(1/3:ℝ))^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  have h1 : A*(n:ℝ)^(-(1/3):ℝ) ≤ b - a := by
    rw [e1, ← div_eq_mul_inv, div_le_iff₀ hT]; exact hl
  obtain ⟨Y, hY, hle⟩ := hM a b ha hb h1
  have mW := hw.meas (f := f) hr.cont hn hab
  refine (variance_le_expectation_sq mW.aestronglyMeasurable).trans ?_
  have h2 : ∫ w, win f n a b w ^ 2 ∂poissonSample (densLaw f) n ≤
      ∫ w, Y w ^ 2 ∂poissonSample (densLaw f) n := by
    refine integral_mono_of_nonneg (ae_of_all _ fun w => sq_nonneg _) (hY.int 2) ?_
    filter_upwards [hle] with w hle
    exact pow_le_pow_left₀ (hw.range hr.cont hn hab w).1 (hle a b le_rfl le_rfl h1 win hw) 2
  refine h2.trans ((hY.le 2).trans ?_)
  rw [e2]
  set T := (n:ℝ)^(1/3:ℝ)
  have h3 : 0 ≤ (b-a)*T := hA.le.trans hl
  calc M 2*(T^2*(b-a))^2 ≤ (|M 2| + 1)*(T^2*(b-a))^2 := by
        gcongr; linarith [le_abs_self (M 2)]
    _ = (|M 2| + 1)*((b-a)*T)^2*T^2 := by ring
    _ ≤ (|M 2| + 1)*(B^2+1)*T^2 := by
        gcongr
        have : ((b-a)*T)^2 ≤ B^2 := pow_le_pow_left₀ h3 hB 2
        linarith

/-- **The sum over a grid.** -/
theorem grid_close (hr : Regular f) (hw : IsWin win) (h : LongClose f win v 0 1) {ϑ : ℝ}
    (hϑ : 0 < ϑ) : ∃ L₁ : ℝ, 1 ≤ L₁ ∧ ∀ L, L₁ ≤ L → ∀ q, ∀ p : ℕ → ℕ → ℝ,
      (∀ᶠ n in atTop, HalfGrid f q (gridHalf L n) (p n)) → ∀ᶠ n in atTop,
        |varP (densLaw f) n (HalfGrid.centred win f n (p n) (2*gridHalf L n)) - v| ≤ ϑ ∧
        |covP (densLaw f) n (HalfGrid.centred win f n (p n) (2*gridHalf L n))| ≤ ϑ := by
  have := hr.h1.prob
  obtain ⟨lo, hi, Λ, hb⟩ := exists_bounds hr.cont hr.pos hr.lip
  have hlo := hb.lo_pos
  have h01 : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hhi : 0 < hi := hlo.trans_le ((hb.low 0 h01).trans (hb.high 0 h01))
  obtain ⟨E, h⟩ := h
  obtain ⟨A, hA, h⟩ := h (ϑ/2) (by positivity)
  refine ⟨max 1 (A*hi), le_max_left _ _, fun L hL q p hp => ?_⟩
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := one_pos.trans_le hL1
  have hLA : A*hi ≤ L := (le_max_right _ _).trans hL
  let B := 2*L/lo
  obtain ⟨D, hD, hvar⟩ := crude_var hr hA B
  -- the part of the bad windows
  have hT1 : Tendsto (fun n : ℕ => D/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) :=
    scale_tendsto.const_div_atTop D
  have hT2 : Tendsto (fun n : ℕ => 2*L/(n:ℝ)^(1/3:ℝ)) atTop (𝓝 0) :=
    scale_tendsto.const_div_atTop _
  have z1 : Tendsto (fun n : ℕ => E.card*(D/(n:ℝ)^(1/3:ℝ) + |v| * (2*L/(n:ℝ)^(1/3:ℝ))))
      atTop (𝓝 0) := by
    simpa using (hT1.add (hT2.const_mul |v|)).const_mul (E.card:ℝ)
  have z2 : Tendsto (fun n : ℕ => E.card*√(D/(n:ℝ)^(1/3:ℝ))) atTop (𝓝 0) := by
    simpa using hT1.sqrt.const_mul (E.card:ℝ)
  filter_upwards [h B, hvar, hp, gridHalf_bounds hL1, eventually_gt_atTop 0,
    (gridHalf_top hL0).eventually_gt_atTop 0, z1.eventually_le_const (half_pos hϑ),
    z2.eventually_le_const (half_pos hϑ)] with n h hvar r hk hn hk0 z1 z2
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hT : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos hn' _
  have eT : (n:ℝ) = ((n:ℝ)^(1/3:ℝ))^3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  obtain ⟨J, hJ, hgood⟩ := few_bad r.mono E (2*gridHalf L n)
  set T := (n:ℝ)^(1/3:ℝ)
  set k := gridHalf L n
  have hN : ((2*k:ℕ):ℝ) = 2*k := by push_cast; rfl
  have hk2 : (0:ℝ) < 2*k := by positivity
  let m : ℝ := n*(1/(2*k))
  have hm : 0 ≤ m := by positivity
  have hNm : ((2*k:ℕ):ℝ)*m = n := by rw [hN]; simp only [m]; field_simp
  have hm2 : m ≤ 2*L/T*n := by
    have h1 : 1/(2*k:ℝ) ≤ 2*L/T := by
      rw [div_le_div_iff₀ hk2 hT]
      have := hk.1
      rw [div_le_iff₀ (by positivity)] at this
      linarith
    calc m = 1/(2*k:ℝ)*n := by simp only [m]; ring
      _ ≤ _ := by gcongr
  have hlen (j) (hj : j < 2*k) : A ≤ (p n (j+1) - p n j)*T ∧ (p n (j+1) - p n j)*T ≤ B := by
    obtain ⟨g1, g2⟩ := r.gap hb hr.cont hj
    have hg := sub_pos.mpr (r.lt hj)
    have a1 := hk.1
    have a2 := hk.2
    rw [div_le_iff₀ hk2] at g2
    rw [le_div_iff₀ hk2] at g1
    rw [le_div_iff₀ hL0] at a2
    rw [div_le_iff₀ (by positivity)] at a1
    set g := p n (j+1) - p n j
    constructor
    · have h1 : L ≤ hi*(g*T) := by
        calc L = 1*L := (one_mul L).symm
          _ ≤ hi*g*(2*k)*L := by gcongr
          _ = hi*g*(2*k*L) := by ring
          _ ≤ hi*g*T := by gcongr
          _ = _ := by ring
      have h2 : hi*A ≤ hi*(g*T) := by linarith
      exact le_of_mul_le_mul_left h2 hhi
    · rw [le_div_iff₀ hlo]
      calc g*T*lo ≤ g*(k*(4*L))*lo := by gcongr
        _ = lo*g*(2*k)*(2*L) := by ring
        _ ≤ 1*(2*L) := by gcongr
        _ = 2*L := one_mul _
  have hmass (j) (hj : j < 2*k) : n*∫ x in p n j..p n (j+1), f x = m := by rw [r.step j hj]
  have hcl (j) (hj : j < 2*k) (hjJ : j ∉ J) :=
    h (p n j) (p n (j+1)) (r.mem hj.le).1 (r.lt hj) (r.mem hj).2 (hgood j hj hjJ) (hlen j hj).1
      (hlen j hj).2
  have hbad (j) (hj : j < 2*k) := hvar (p n j) (p n (j+1)) (r.mem hj.le).1 (r.lt hj) (r.mem hj).2
    (hlen j hj).1 (hlen j hj).2 win hw
  have eD : D*T^2 = D/T*n := by rw [eT]; field_simp
  constructor
  · have h1 := sum_few_bad (v := v) (R := E.card)
      (Φ := fun j => Var[win f n (p n j) (p n (j+1)); poissonSample (densLaw f) n]) hm
      (half_pos hϑ).le (by positivity : 0 ≤ D*T^2)
      (fun j hj hjJ => by have := (hcl j hj hjJ).1; rwa [hmass j hj] at this)
      (fun j hj _ => by rw [abs_of_nonneg (variance_nonneg _ _)]; exact hbad j hj) hJ
    rw [hNm] at h1
    rw [r.varP_eq hr.cont hn hw]
    set S := ∑ j ∈ Finset.range (2*k), Var[win f n (p n j) (p n (j+1)); poissonSample (densLaw f) n]
    have e : S/n - v = (S - v*n)/n := by field_simp
    rw [e, abs_div, abs_of_pos hn', div_le_iff₀ hn']
    refine h1.trans ?_
    calc _ ≤ ϑ/2*n + E.card*(D/T*n + |v| * (2*L/T*n)) := by rw [eD]; gcongr
      _ = (ϑ/2 + E.card*(D/T + |v| * (2*L/T)))*n := by ring
      _ ≤ ϑ*n := by gcongr; linarith
  · have h1 := sum_few_bad (v := 0) (R := E.card)
      (Φ := fun j => cov[win f n (p n j) (p n (j+1)), fun w => (w.1:ℝ);
        poissonSample (densLaw f) n]) hm (half_pos hϑ).le (by positivity : 0 ≤ √(D/T)*n)
      (fun j hj hjJ => by
        have := (hcl j hj hjJ).2; rw [hmass j hj] at this; rwa [zero_mul, sub_zero])
      (fun j hj _ => by
        obtain ⟨s1, -, s2⟩ := size_facts (μ := densLaw f) (n := n)
        refine (abs_cov_le (four_two (hw.four hr.cont hn (r.lt hj))) (four_two s1)).trans ?_
        rw [s2, ← Real.sqrt_mul (variance_nonneg _ _)]
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        calc _ ≤ D*T^2*n := by gcongr; exact hbad j hj
          _ = _ := by rw [eD]; ring) hJ
    rw [hNm, zero_mul, sub_zero, abs_zero, zero_mul, add_zero] at h1
    rw [r.covP_eq hr.cont hn hw, abs_div, abs_of_pos hn', div_le_iff₀ hn']
    refine h1.trans ?_
    calc _ = (ϑ/2 + E.card*√(D/T))*n := by ring
      _ ≤ ϑ*n := by gcongr; linarith

/-! ### The limit -/

/-- The limits in the windows, from `WindowNear`. -/
theorem exists_windowLimit (hN : WindowNear) : ∃ V, WindowLimit V := by
  have h (L : ℝ) : ∃ V : ℝ, 0 < L → ∀ (f g : ℝ → ℝ), Smooth f g → ∀ u v : ℕ → ℝ,
      WinSeq f g L u v → ∀ win, IsWin win →
      Tendsto (fun n : ℕ => Var[win f n (u n) (v n); poissonSample (densLaw f) n]/
        unitMass f g n (u n)) atTop (𝓝 V) ∧
      Tendsto (fun n : ℕ => cov[win f n (u n) (v n), fun w => (w.1:ℝ);
        poissonSample (densLaw f) n]/unitMass f g n (u n)) atTop (𝓝 0) := by
    by_cases hL : 0 < L
    · obtain ⟨V, hV⟩ := window_var_of hN hL
      exact ⟨V, fun _ => hV⟩
    · exact ⟨0, fun h => absurd h hL⟩
  choose V hV using h
  exact ⟨V, hV⟩

/-- **The limit of the variance for finitely many smooth pieces**, from the limits in a window. -/
theorem count_clt_pieces_of {V : ℝ → ℝ} (hV : WindowLimit V) : ∃ v : ℝ≥0, 0 < v ∧
    ∀ f, PieceSmooth f → ∀ count, IsExtreme count →
      Tendsto (fun n : ℕ => Var[count f n; sampleLaw f n]/n) atTop (𝓝 v) := by
  obtain ⟨σ, hσ, hrate⟩ := exists_rate hV
  refine ⟨⟨σ^2, sq_nonneg σ⟩, by change 0 < σ^2; positivity, ?_⟩
  change ∀ f, PieceSmooth f → ∀ count, IsExtreme count →
    Tendsto (fun n : ℕ => Var[count f n; sampleLaw f n]/n) atTop (𝓝 (σ^2))
  -- it is enough to take a continuous f
  suffices H : ∀ f, PieceSmooth f → Continuous f → ∀ count, IsExtreme count →
      Tendsto (fun n : ℕ => Var[count f n; sampleLaw f n]/n) atTop (𝓝 (σ^2)) by
    intro f hf count hc
    obtain ⟨K, hK⟩ := hf.kinked.lipOn
    obtain ⟨g, hg, he⟩ := hK.extend_real
    have h1 (x) (hx : x ∈ Icc (0:ℝ) 1) : g x = f x := (he hx).symm
    have h2 := H g (hf.congr h1) hg.continuous count hc
    have e (n : ℕ) : count g n = count f n := hc.congr (fun _ => counts_congr h1) n
    simpa only [sampleLaw, e, densLaw_congr h1] using h2
  intro f h hf count hc
  have hk := h.kinked
  have hr := hk.regular hf
  have hP := hr.h1.prob
  obtain ⟨win, hw, hX⟩ := hc.exists_win hf
  have mX (n : ℕ) : MemLp (count f n) 2 (sampleLaw f n) := hc.memLp hr.h1 n
  have key : Tendsto (dev (fun n => iidLaw (densLaw f) n) (count f)) atTop (𝓝 σ) := by
    rw [Metric.tendsto_nhds]
    intro e he
    obtain ⟨ε, hε, hε1, hεe⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 3*ε < e :=
      ⟨min 1 (e/4), by positivity, min_le_left _ _, by linarith [min_le_right 1 (e/4)]⟩
    obtain ⟨L₀, -, h1⟩ := exists_grid_approx hr (hk.hasCutter hf) hw hε hX
    obtain ⟨L₁, -, h2⟩ := grid_close hr hw (h.long_close hV hrate hw hf) (ϑ := ε^2)
      (by positivity)
    obtain ⟨q, p, hp, ha, -⟩ := h1 (max L₀ L₁) (le_max_left _ _)
    have h3 := ha.dev_near mX hε (sq_nonneg σ) (ϑ := 2*ε^2) (by nlinarith) (by
      filter_upwards [h2 _ (le_max_right _ _) q p hp] with n h4
      obtain ⟨b1, b2⟩ := abs_le.mp h4.1
      have b3 : (covP (densLaw f) n
          (HalfGrid.centred win f n (p n) (2*gridHalf (max L₀ L₁) n)))^2 ≤ ε^2 := by
        rw [← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) (h4.2.trans ?_) 2
        nlinarith
      have b4 := sq_nonneg
        (covP (densLaw f) n (HalfGrid.centred win f n (p n) (2*gridHalf (max L₀ L₁) n)))
      rw [sigP]
      exact abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [Real.sqrt_sq hσ.le] at h3
    filter_upwards [h3] with n h7
    rw [Real.dist_eq]
    exact h7.trans_lt hεe
  exact (key.pow 2).congr fun n => dev_sq n

/-- **The limit of the variance for finitely many smooth pieces**, from `WindowNear`. The number v
is the same for all these densities and for both counts. One piece is the case of
`count_clt_near`. -/
theorem count_clt_pieces_near (hN : WindowNear) : ∃ v : ℝ≥0, 0 < v ∧ ∀ f, PieceSmooth f →
    ∀ count, IsExtreme count →
      Tendsto (fun n : ℕ => Var[count f n; sampleLaw f n]/n) atTop (𝓝 v) := by
  obtain ⟨V, hV⟩ := exists_windowLimit hN
  exact count_clt_pieces_of hV

end OracleCount.CLT
