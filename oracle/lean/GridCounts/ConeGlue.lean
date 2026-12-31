module
public import GridCounts.ConeCentral
public import GridCounts.ConeWings
public import GridCounts.ConeOuter
import Mathlib.Tactic

/-! # Joining the three Brownian pieces

For Lemma 1 of oracle/notes/ratio-one-general.md. Impose the deterministic
profiles on increments, centered at opposite ends of the short interval.
A single increment within the left window fixes the tip's absolute level.
-/

open Set MeasureTheory ProbabilityTheory OracleCount.PseudoRegular
open scoped NNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

local notation "Path" => C(unitInterval, ℝ)

private theorem to_unit {s d : ℝ} (hd : 0 < d) (hs : s ∈ Icc 0 d) :
    ∃ v : unitInterval, d*v.val = s :=
  ⟨⟨s/d,div_nonneg hs.1 hd.le,(div_le_one hd).mpr hs.2⟩,mul_div_cancel₀ s hd.ne'⟩

private theorem central_lift {Y : ℝ → ℝ} {c : ℝ} {f : Path}
    (hc : 0 < c) (hf : f ∈ centralEvent c)
    (hy : ∀ v : unitInterval, Y (1/2+c^2*v.val) - Y (1/2) = f v) :
    ∃ t ∈ Icc (1/2) (1/2+c^2),
      (∀ z ∈ Icc (1/2) (1/2+c^2), |Y z-Y (1/2)| ≤ 1000*c) ∧
      (∀ z ∈ Icc (1/2) (1/2+c^2), Y t+600002*|z-t| ≤ Y z) ∧
      Y t+2*c ≤ Y (1/2) ∧ Y t+2*c ≤ Y (1/2+c^2) := by
  let X := c⁻¹ • f
  have he (v : unitInterval) : Y (1/2+c^2*v.val) = Y (1/2) + c*X v := by
    simp only [X, smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hc.ne', ← hy]
    ring
  obtain ⟨hv,u,ht⟩ : X ∈ valleyEvent ∩ sharp (600002*c) := hf
  have hm (v : unitInterval) : X u ≤ X v :=
    (le_add_of_nonneg_right (by positivity)).trans (ht v)
  obtain ⟨hL,hR⟩ := valley_depth hv hm
  have rep (z : ℝ) (hz : z ∈ Icc (1/2) (1/2+c^2)) :
      ∃ v : unitInterval, z = 1/2+c^2*v.val := by
    obtain ⟨v,hh⟩ := to_unit (sq_pos_of_pos hc)
      (show z-1/2 ∈ Icc 0 (c^2) by constructor <;> linarith [hz.1,hz.2])
    exact ⟨v,by linarith⟩
  refine ⟨1/2+c^2*u.val, ⟨le_add_of_nonneg_right (mul_nonneg (sq_nonneg c) u.property.1),
    add_le_add_right (mul_le_of_le_one_right (sq_nonneg c) u.property.2) _⟩,?_,?_,?_,?_⟩
  · intro z hz
    obtain ⟨v,rfl⟩ := rep z hz
    rw [he,add_sub_cancel_left,abs_mul,abs_of_pos hc]
    linarith only [hc,mul_le_mul_of_nonneg_left (valley_bounds hv v) hc.le]
  · intro z hz
    obtain ⟨v,rfl⟩ := rep z hz
    rw [he,he,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg c)]
    linarith only [mul_le_mul_of_nonneg_left (ht v) hc.le]
  · have h := he 0
    rw [show (0 : unitInterval).val = 0 by rfl,mul_zero,add_zero] at h
    linarith only [he u,h,mul_le_mul_of_nonneg_left hL hc.le]
  · have h := he 1
    rw [show (1 : unitInterval).val = 1 by rfl,mul_one] at h
    linarith only [he u,h,mul_le_mul_of_nonneg_left hR hc.le]

private def profile (a : ℝ) (x : ℝ) := wing (a-x) - wing a

private def around (d e : ℝ) (f : ℝ → ℝ) : Set Path :=
  {x | ∀ v : unitInterval, |x v - f (d*v.val)| ≤ e}

private theorem around_meas (d e : ℝ) (f : ℝ → ℝ) : MeasurableSet (around d e f) := by
  simp only [around, ofPred_forall]
  exact (isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const).measurableSet

private theorem glue {c : ℝ} {Y : ℝ → ℝ} {f g k : Path}
    (hc : 0 < c) (hu : c ≤ 1/10^25)
    (hf : f ∈ around (256+1/2) (c/2) (profile (256+1/2)))
    (hg : g ∈ centralEvent c)
    (hk : k ∈ around (257-(1/2+c^2)) c wing)
    (hl : ∀ v : unitInterval, Y (-256+(256+1/2)*v.val) - Y (-256) = f v)
    (hm : ∀ v : unitInterval, Y (1/2+c^2*v.val) - Y (1/2) = g v)
    (hr : ∀ v : unitInterval, Y (1/2+c^2+(257-(1/2+c^2))*v.val) - Y (1/2+c^2) = k v)
    (h0 : Y 0 = 0) :
    ∃ t, StrictTube (Icc (-256) 257) Y t := by
  have left (z : ℝ) (hz : z ∈ Icc (-256) (1/2)) :
      |Y z-Y (1/2)-wing (1/2-z)| ≤ c := by
    obtain ⟨v,hv⟩ := to_unit (show (0:ℝ) < 256+1/2 by norm_num)
      (show z+256 ∈ Icc 0 (256+1/2) by constructor <;> linarith [hz.1,hz.2])
    have hv' := hf v
    have he := hf 1
    simp only [← hl, profile, hv, show -256+(z+256) = z by ring,
      show 256+1/2-(z+256) = 1/2-z by ring] at hv'
    simp only [← hl, profile, show (1 : unitInterval).val = 1 by rfl,
      mul_one,sub_self,wing_zero,show (-256:ℝ)+(256+1/2) = 1/2 by ring] at he
    exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp hv',abs_le.mp he])
  obtain ⟨t,ht,hb,hm',hL,hR⟩ := central_lift hc hg hm
  refine ⟨t,wings_strict hc hu le_rfl le_rfl ht left ?_ ?_ hb hm' hL hR⟩
  · intro z hz
    have hd : 0 < 257-(1/2+c^2) := by nlinarith
    obtain ⟨v,hv⟩ := to_unit hd (show z-(1/2+c^2) ∈ Icc 0 (257-(1/2+c^2)) by
      constructor <;> linarith [hz.1,hz.2])
    simpa only [← hr,hv,add_sub_cancel] using hk v
  · have h := left 0 ⟨by norm_num,by norm_num⟩
    rw [h0,sub_zero,show wing (1/2) = -(1005/10^8) by norm_num [wing]] at h
    exact abs_le.mpr (by constructor <;> linarith only [abs_le.mp h])

/-- A positive probability of all the strict conditions in the fixed
central window, including the cone down to arbitrarily short distances. -/
theorem centerTube_positive {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (h : IsBrownianReal W P) :
    0 < P (windowMk h 0 513 ⁻¹' centerTube) := by
  obtain ⟨c,hc,hu,hp⟩ := central_positive h
  let a : ℝ := 256+1/2
  let b : ℝ := 257-(1/2+c^2)
  have ha : 0 < a := by norm_num [a]
  have hb : 0 < b := by unfold b; nlinarith
  have hd := sq_pos_of_pos hc
  have hcont : Continuous (profile a) :=
    (wing_cont.comp (continuous_const.sub continuous_id)).sub continuous_const
  have hL := window_support h (a := 0) le_rfl ha (half_pos hc) hcont (by simp [profile])
  have hR := window_support h (a := a+c^2) (by positivity) hb hc wing_cont wing_zero
  have h3 := window_three h ha hd hb (around_meas a (c/2) (profile a))
    (central_meas c) (around_meas b c wing) hL (hp a ha.le) hR
  refine h3.trans_le (measure_mono_ae ?_)
  filter_upwards [centerTube_ae h, windowMk_ae h 0 a, windowMk_ae h a (c^2),
    windowMk_ae h (a+c^2) b] with ω he hl hm hr
  rintro ⟨hf,hg,hk⟩
  apply he.mpr
  refine glue hc hu hf hg hk ?_ ?_ ?_ (by simp)
  · intro v
    rw [hl,sub_sub_sub_cancel_right]
    unfold a; congr 3 <;> ring
  · intro v
    rw [hm,sub_sub_sub_cancel_right]
    congr 3 <;> unfold a <;> ring
  · intro v
    rw [hr,sub_sub_sub_cancel_right]
    unfold a b; congr 3 <;> ring

end OracleCount.GridCone
