module
public import Penalised.FastBiasRate
import Mathlib.Tactic

/-! Positive linear combinations of curvatures, allowing signed coefficients. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.Bias
open Real MeasureTheory Set Filter Topology
open scoped Classical

variable {f g : ℝ → ℝ} {a b V C u v r : ℝ}

def ratio (f : ℝ → ℝ) (a b u v x : ℝ) := u + v * f x ^ b / f x ^ a

theorem Regular.ratio_cont (h : Regular f g a V C) (b u v : ℝ) :
    ContinuousOn (ratio f a b u v) (Icc 0 1) := by
  have hc (t : ℝ) := h.cont.continuousOn.rpow_const
    (s := Icc (0:ℝ) 1) (p := t) (fun x hx => Or.inl (h.pos x hx).ne')
  exact continuousOn_const.add ((continuousOn_const.mul (hc b)).div (hc a)
    fun x hx => (rpow_pos_of_pos (h.pos x hx) _).ne')

theorem fine_ratio {R : ℝ → ℝ} (hc : ContinuousOn R (Icc 0 1))
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < R x) (hr : r < 1) :
    ∃ Y : Finset ℝ, ∀ e : Cell, Inside e → (∀ z ∈ Y, e.2 ≤ z ∨ z ≤ e.1) →
      Varies r (Icc e.1 e.2) R := by
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hc
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) ((1-r)*R x)
      (mul_pos (sub_pos.mpr hr) (hp x hx))
  refine ⟨grid (2/δ),fun e he hz y hy z hz' => ?_⟩
  have sub := Icc_subset_Icc he.1 he.2.2
  have hw := small (by positivity : 0 < 2/δ) he hz
  rw [div_div_eq_mul_div] at hw
  have hdist : dist y z < δ := by
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [hy.1,hy.2,hz'.1,hz'.2]
  have h := hd y (sub hy) z (sub hz') hdist
  rw [Real.dist_eq] at h
  linarith [(abs_lt.mp h).2,mul_le_mul_of_nonneg_left (hmin (sub hy)) (sub_nonneg.mpr hr.le)]

def mix (u v : ℝ) (p q : ℝ → ℝ) (x : ℝ) := u*p x + v*q x

theorem support_mix (h : Regular f g a V C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    {S : Set ℝ} (hs : S ⊆ Icc (0:ℝ) 1) (hc : Convex ℝ S)
    (hp : ∀ x ∈ S, 0 ≤ ratio f a b u v x) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    0 ≤ residual (mix u v (phi a) (phi b)) (mix u v (psi a) (psi b)) (f x) (f y) := by
  have ht := general_curvature (P₀ := mix u v (phi a) (phi b))
    (Q₀ := mix u v (psi a) (psi b)) (H := fun z => u*z^(a-1)+v*z^(b-1))
    (fun z hz => ((phi_deriv hz a).const_mul u).add ((phi_deriv hz b).const_mul v))
    (fun z hz => by
      convert ((psi_deriv ha hz).const_mul u).add ((psi_deriv hb hz).const_mul v) using 1
      · rfl
      ring) (h.pos x (hs hx)) (h.pos y (hs hy)) 1 (k := 0)
  simp only [zero_mul,one_mul] at ht
  apply ht
  intro z hz
  obtain ⟨t,ht',rfl⟩ := intermediate_value_uIcc (a := x) (b := y) h.cont.continuousOn hz
  have hm := hc.ordConnected.uIcc_subset hx hy ht'
  have hf := h.pos t (hs hm)
  have hh := mul_nonneg (hp t hm) (rpow_pos_of_pos hf (a-1)).le
  unfold ratio at hh
  rw [rpow_sub hf,rpow_sub hf,rpow_one]
  rw [rpow_sub hf,rpow_one] at hh
  have := rpow_pos_of_pos hf a
  field_simp at hh ⊢
  linarith

theorem gap_mix (hf : Continuous f) (ha : 0 ≤ a) (hb : 0 ≤ b) (u v : ℝ) (e : Cell) :
    gap f (mix u v (phi a) (phi b)) e = u*gap f (phi a) e + v*gap f (phi b) e := by
  have hi (t : ℝ) (ht : 0 ≤ t) :
      IntervalIntegrable (fun x => phi t (f x)) volume e.1 e.2 :=
    ((phi_cont ht).comp hf).intervalIntegrable _ _
  unfold gap mix
  rw [intervalIntegral.integral_add ((hi a ha).const_mul u) ((hi b hb).const_mul v),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  ring

theorem Regular.tilt (h : Regular f g a V C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < ratio f a b u v x)
    (hr : 0 ≤ r) (hr' : r < 1) {Z : Finset ℝ} (hz : Pieces f g a r Z) :
    ∃ (Y : Finset ℝ) (W : ℝ), 0 ≤ W ∧
    Certificate Y (gap f (mix u v (phi a) (phi b)))
      (fun e => u*powerWeight f a e + v*powerWeight f b e)
      (fun x => r^3 * (ratio f a b u v x * profile f g a x)) W W := by
  let R := ratio f a b u v
  have hc := h.ratio_cont b u v
  obtain ⟨Y,hY⟩ := fine_ratio hc hp hr'
  obtain ⟨z,hz',hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc
  have hZ := hp z hz'
  have hbase := h.approx ha hr hr'.le hz
  have hi := h.integ.continuousOn_mul (show ContinuousOn R (uIcc 0 1) by
    rw [uIcc_of_le zero_le_one]; exact hc)
  have hc' : Continuous (mix u v (phi a) (phi b) ∘ f) :=
    ((continuous_const.mul (phi_cont ha)).add (continuous_const.mul (phi_cont hb))).comp h.cont
  have hw (x) (hx : x ∈ Icc (0:ℝ) 1) :
      u*f x^a + v*f x^b = R x * f x^a := by
    have := rpow_pos_of_pos (h.pos x hx) a
    unfold R ratio
    field_simp
  let W := max 0 (max (R z*V) (R z*C))
  have hg (e : Cell) (he : Inside e) (q : ℝ) (hq : ∀ x ∈ Icc e.1 e.2, q ≤ R x) :
      q*gap f (phi a) e ≤ gap f (mix u v (phi a) (phi b)) e := by
    have sub := Icc_subset_Icc he.1 he.2.2
    have hnn : 0 ≤ gap f (mix (u-q) v (phi a) (phi b)) e := by
      have hc'' : Continuous (mix (u-q) v (phi a) (phi b) ∘ f) :=
        ((continuous_const.mul (phi_cont ha)).add (continuous_const.mul (phi_cont hb))).comp h.cont
      rw [← centered h.cont hc'' he (mix (u-q) v (psi a) (psi b))]
      obtain ⟨y,hy,hy'⟩ := avg_attained h.cont he
      rw [← hy']
      apply intervalIntegral.integral_nonneg he.2.1.le
      intro x hx
      apply support_mix h ha hb sub (convex_Icc _ _) _ hx (Ioo_subset_Icc_self hy)
      intro t ht
      have := hq t ht
      unfold R ratio at this
      unfold ratio
      linarith
    rw [gap_mix h.cont ha hb] at hnn ⊢
    linarith
  refine ⟨Z ∪ Y,W,le_max_left _ _,?_,?_,
    gap_split h.cont hc' (fun _ hx _ hy => support_mix h ha hb (Subset.refl _) (convex_Icc _ _)
      (fun x hx => (hp x hx).le) hx hy),hi.const_mul _,?_⟩
  · intro e he
    obtain ⟨x,hx,hx'⟩ := avg_attained h.cont he
    have hm := Icc_subset_Icc he.1 he.2.2 (Ioo_subset_Icc_self hx)
    change 0 < u*avg f e^a + v*avg f e^b ∧ u*avg f e^a + v*avg f e^b ≤ W
    rw [← hx',hw x hm]
    have hf := rpow_pos_of_pos (h.pos x hm) a
    exact ⟨mul_pos (hp x hm) hf,(mul_le_mul (hmax hm) (h.weight x hm) hf.le hZ.le).trans
      ((le_max_left _ _).trans (le_max_right _ _))⟩
  · intro e he
    simpa using hg e he 0 (fun x hx => (hp x (Icc_subset_Icc he.1 he.2.2 hx)).le)
  intro e he hcut
  have sub := Icc_subset_Icc he.1 he.2.2
  have hv := hY e he (fun t ht => hcut t (Finset.mem_union_right _ ht))
  obtain ⟨y,hy,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr he.2.1.le) (hc.mono sub)
  have hy' := hp y (sub hy)
  have hs := hbase.mass e he (fun t ht => hcut t (Finset.mem_union_left _ ht))
  have hm := show uIcc e.1 e.2 ⊆ uIcc (0:ℝ) 1 by
    rw [uIcc_of_le he.2.1.le,uIcc_of_le zero_le_one]; exact sub
  have hn : 0 ≤ ∫ x in e.1..e.2, r^3*(R x*profile f g a x) :=
    intervalIntegral.integral_nonneg he.2.1.le fun x hx =>
      mul_nonneg (by positivity) (mul_nonneg (hp x (sub hx)).le (h.nn x (sub hx)))
  have hle : (∫ x in e.1..e.2, r^3*(R x*profile f g a x)) ≤
      R y * ∫ x in e.1..e.2, r^2*profile f g a x := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on he.2.1.le ((hi.mono_set hm).const_mul _)
      ((hbase.integrable.mono_set hm).const_mul _)
    intro x hx
    linarith only [mul_le_mul_of_nonneg_right (hv x hx y hy)
      (mul_nonneg (sq_nonneg r) (h.nn x (sub hx)))]
  refine ⟨hn,hle.trans ?_,(pow_le_pow_left₀ hn hle 3).trans ?_⟩
  · exact (mul_le_mul (hmax (sub hy)) hs.2.1 hs.1 hZ.le).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (sub_nonneg.mpr he.2.1.le))
  have hw' : R y * powerWeight f a e ≤ u*powerWeight f a e + v*powerWeight f b e := by
    obtain ⟨x,hx,hx'⟩ := avg_attained h.cont he
    have hx'' := Ioo_subset_Icc_self hx
    change R y * avg f e^a ≤ u*avg f e^a + v*avg f e^b
    rw [← hx',hw x (sub hx'')]
    exact mul_le_mul_of_nonneg_right (hmin hx'') (rpow_pos_of_pos (h.pos x (sub hx'')) _).le
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left hs.2.2 (pow_nonneg hy'.le 3)).trans ?_
  have hw0 := mul_pos hy' (hbase.weights e he).1
  calc
    _ = 12*(R y*powerWeight f a e)^2*(R y*gap f (phi a) e) := by unfold R; ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw0.le hw' 2)
      (by norm_num)) (hg e he (R y) (fun _ hx => hmin hx))
      (mul_nonneg hy'.le (hbase.nonneg e he)) (by positivity)

end OracleCount.Penalised.Extreme.Fast.Bias
