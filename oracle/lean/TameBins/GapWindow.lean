module

public import TameBins.GapCuts
public import TameBins.GapExist

/-!
# All best histograms agree in a compact window

`shared_likely`: with a probability that tends to one, all best cores share a knot in any given
interval inside a curved piece. `agree_window`: with a probability that tends to one, all best cores
have the same knots in a given compact interval inside a curved piece.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace TameBins.Gap
open FreeCuts (Knot below upto loss binLoss)
open FreeCuts.Notch (chain_iff)
open OracleCount.LineCount (LWHP CutOK)
open OracleCount.SharpCount (cube cube_atTop)

variable {f : ℝ → ℝ} {D : Set ℝ} {a b u w x : ℝ}

theorem curved_cont (h : Curved f a b) : ContinuousOn f (Ioo a b) := h.smooth.continuousOn

/-- The averages of `f` on the two halves of an interval differ. -/
theorem gain_pos (hf : Density f) (h : Curved f a b) (hu : a < u) (huw : u < w) (hw : w < b) :
    0 < gain f u ((u + w) / 2) w := by
  set l := (w - u) / 2 with hl
  have hl0 : 0 < l := by linarith
  set m := (u + w) / 2 with hm
  have e1 : m - u = l := by linarith
  have e2 : w - m = l := by linarith
  have hsub : Icc u m ⊆ Ioo a b := fun x hx => ⟨hu.trans_le hx.1, by linarith [hx.2]⟩
  have hsub' : ∀ x ∈ Icc u m, x + l ∈ Ioo a b := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have c1 : ContinuousOn f (Icc u m) := (curved_cont h).mono hsub
  have c2 : ContinuousOn (fun x => f (x + l)) (Icc u m) :=
    (curved_cont h).comp (by fun_prop) hsub'
  have e3 : ∫ x in m..w, f x = ∫ x in u..m, f (x + l) := by
    rw [intervalIntegral.integral_comp_add_right]; congr 1 <;> linarith
  have hum : u < m := by linarith
  have hne : ∫ x in u..m, f x ≠ ∫ x in m..w, f x := by
    rw [e3]
    rcases curved_mono h with k | k
    · exact (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hum c1 c2
        (fun x hx => (k (hsub (Ioc_subset_Icc_self hx)) (hsub' x (Ioc_subset_Icc_self hx))
          (by linarith)).le) ⟨u, left_mem_Icc.2 hum.le, k (hsub (left_mem_Icc.2 hum.le))
            (hsub' u (left_mem_Icc.2 hum.le)) (by linarith)⟩).ne
    · exact (intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hum c2 c1
        (fun x hx => (k (hsub (Ioc_subset_Icc_self hx)) (hsub' x (Ioc_subset_Icc_self hx))
          (by linarith)).le) ⟨u, left_mem_Icc.2 hum.le, k (hsub (left_mem_Icc.2 hum.le))
            (hsub' u (left_mem_Icc.2 hum.le)) (by linarith)⟩).ne'
  have e4 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hf.integrable.intervalIntegrable (a := u) (b := m)) (hf.integrable.intervalIntegrable (b := w))
  unfold gain
  rw [← e4, e1, e2, show w - u = 2 * l by linarith]
  set A := ∫ x in u..m, f x
  set B := ∫ x in m..w, f x
  have : A ^ 2 / l + B ^ 2 / l - (A + B) ^ 2 / (2 * l) = (A - B) ^ 2 / (2 * l) := by
    field_simp; ring
  rw [this]
  have := sq_pos_of_pos (abs_pos.2 (sub_ne_zero.2 hne))
  rw [sq_abs] at this
  positivity

/-- Cuts of a constant cost are likely. -/
theorem cut_const (hf : Density f) (h : Curved f a b) (hx : x ∈ Ioo a b) {κ : ℝ} (hκ : 0 < κ) :
    LWHP f fun _ X => CutOK univ f X x κ := by
  refine (cut_cheap hf (h.smooth.of_le (by norm_num)) h.pos hx hκ).transfer ?_
  filter_upwards [cube_atTop.eventually_ge_atTop 1] with n hn X hX l r h1 h2 h3
  exact (hX l r h1 h2 h3).trans (div_le_self hκ.le (one_le_pow₀ hn))

/-- Intervals on which `f` varies little. -/
theorem exists_calm (h : Curved f a b) (hx : x ∈ Ioo a b) {c : ℝ} (hc : 0 < c) {U : Set ℝ}
    (hU : U ∈ 𝓝 x) : ∃ δ : ℝ, 0 < δ ∧ Icc (x - δ) (x + δ) ⊆ U ∩ Ioo a b ∧
      ∀ y ∈ Icc (x - δ) (x + δ), ∀ z ∈ Icc (x - δ) (x + δ), |f y - f z| ≤ c * f z := by
  have hI := Ioo_mem_nhds hx.1 hx.2
  have h0 := h.pos x hx
  set e := c * f x / (2 + c) with he
  have he0 : 0 < e := by positivity
  have h1 := Metric.tendsto_nhds.1 ((curved_cont h).continuousAt hI) e he0
  obtain ⟨δ, hδ, h2⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (h1.and (inter_mem hU hI))
  rw [Real.closedBall_eq_Icc] at h2
  refine ⟨δ, hδ, fun y hy => (h2 hy).2, fun y hy z hz => ?_⟩
  have h3 := (h2 hy).1
  have h4 := (h2 hz).1
  rw [Real.dist_eq, abs_lt] at h3 h4
  have h5 : e * (2 + c) = c * f x := by rw [he]; field_simp
  rw [abs_le]
  constructor <;> nlinarith

theorem err_add (hf : Integrable f) (n : ℕ) (p z q : Knot) :
    err f n p q = err f n p z + err f n z q := by
  unfold err
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (a := p.1) (b := z.1))
    (hf.intervalIntegrable (b := q.1))]
  ring

/-- The numbers of observations, from a cheap cut between the knots. -/
theorem count_of_cut (hf : Density f) {n : ℕ} {X : Fin n → ℝ} (hn : 0 < n)
    (hX : Function.Injective X) {lo hi p₀ q₀ v κ : ℝ} (h1 : p₀ < v) (h2 : v < q₀)
    (hκ : 64 * (κ * (hi - lo)) ≤ (∫ x in p₀..q₀, f x) ^ 2) (hc : CutOK univ f X v κ)
    {p q : Knot} (hp : lo ≤ p.1) (hp' : p.1 < p₀) (hq' : q₀ < q.1) (hq : q.1 ≤ hi)
    (cp : below X p.1 ≤ p.2 ∧ p.2 ≤ upto X p.1) (cq : below X q.1 ≤ q.2 ∧ q.2 ≤ upto X q.1) :
    3 / 4 * (n * ∫ x in p.1..q.1, f x) ≤ (q.2 : ℝ) - p.2 := by
  have k := err_cut hf.integrable hX hc cp cq (hp'.trans h1) (h2.trans hq')
  have a1 : 0 < v - p.1 := by linarith
  have a2 : 0 < q.1 - v := by linarith
  have hI (x y : ℝ) : IntervalIntegrable f volume x y := hf.integrable.intervalIntegrable
  set P := ∫ x in p₀..q₀, f x
  have hP0 : 0 ≤ P := hf.mass_nonneg (by linarith)
  have hP : P ≤ ∫ x in p.1..q.1, f x := by
    have i1 := intervalIntegral.integral_add_adjacent_intervals (hI p.1 p₀) (hI p₀ q₀)
    have i2 := intervalIntegral.integral_add_adjacent_intervals (hI p.1 q₀) (hI q₀ q.1)
    have i3 := hf.mass_nonneg hp'.le
    have i4 := hf.mass_nonneg hq'.le
    linarith
  set e₁ := err f n p (at' X v)
  set e₂ := err f n (at' X v) q
  have b1 : 0 ≤ e₁ ^ 2 / (v - p.1) := by positivity
  have b2 : 0 ≤ e₂ ^ 2 / (q.1 - v) := by positivity
  have hκ0 : 0 ≤ κ := by linarith
  have small {e L : ℝ} (hL : 0 < L) (hL' : L ≤ hi - lo) (h : e ^ 2 / L ≤ κ) : |e| ≤ P / 8 := by
    rw [div_le_iff₀ hL] at h
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have : κ * L ≤ κ * (hi - lo) := by gcongr
    linarith [show (P / 8) ^ 2 = P ^ 2 / 64 by ring]
  have c1 := (abs_le.1 (small a1 (by linarith) (by linarith : e₁ ^ 2 / _ ≤ κ))).1
  have c2 := (abs_le.1 (small a2 (by linarith) (by linarith : e₂ ^ 2 / _ ≤ κ))).1
  have c3 : -(P / 4) ≤ err f n p q := by rw [err_add hf.integrable n p (at' X v) q]; linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have c4 : 3 / 4 * ∫ x in p.1..q.1, f x ≤ ((q.2 : ℝ) - p.2) / n := by
    unfold err at c3; linarith
  rw [le_div_iff₀ hn'] at c4
  linarith

/-- **A shared knot.** With a probability that tends to one, all best cores share a knot in a given
interval inside a curved piece. -/
theorem shared_likely (hf : Density f) (hD : IsDomain f D) (h : Curved f a b) (hu : a < u)
    (huw : u < w) (hw : w < b) : LWHP f fun _ X => ∃ τ ∈ Ioo u w, ∀ s, IsBest f D X s →
      (τ, below X τ) ∈ s := by
  obtain ⟨c, hc, H⟩ := cut_shared
  obtain ⟨δ, hδ, hsub, hosc⟩ := exists_calm h (x := (u + w) / 2) ⟨by linarith, by linarith⟩ hc
    (U := Ioo u w) (Ioo_mem_nhds (by linarith) (by linarith))
  set x := (u + w) / 2
  have hin : ∀ y ∈ Icc (x - δ) (x + δ), y ∈ Ioo a b := fun y hy => (hsub hy).2
  have hlo := hsub (left_mem_Icc.2 (by linarith : x - δ ≤ x + δ))
  have hhi := hsub (right_mem_Icc.2 (by linarith : x - δ ≤ x + δ))
  have hDsub : Icc (x - δ) (x + δ) ⊆ D := fun y hy => hD.mem (h.pos y (hin y hy)).ne'
  have hwin : IsWindow f (x - δ) (x + δ) := by
    refine ⟨by linarith, min (x - δ - a) (b - (x + δ)),
      lt_min (by linarith [hlo.2.1]) (by linarith [hhi.2.2]), ?_⟩
    have : Ioo (x - δ - min (x - δ - a) (b - (x + δ))) (x + δ + min (x - δ - a) (b - (x + δ))) ⊆
        Ioo a b := Ioo_subset_Ioo (by linarith [min_le_left (x - δ - a) (b - (x + δ))])
          (by linarith [min_le_right (x - δ - a) (b - (x + δ))])
    exact ⟨(h.smooth.mono this).of_le (by norm_num), fun y hy => ⟨h.pos y (this hy), h.slope y (this hy)⟩⟩
  -- the places: knots in [x-δ,x-3δ/4] and in [x+δ/2,x+3δ/4], a cut in [x-δ/4,x+δ/4]
  have m1 : x - 7 * δ / 8 ∈ Icc (x - δ) (x + δ) := ⟨by linarith, by linarith⟩
  have g1 := gain_pos hf h hlo.2.1 (show x - δ < x - 3 * δ / 4 by linarith)
    (by linarith [hhi.2.2])
  have g2 := gain_pos hf h (show a < x + δ / 2 by linarith [hlo.2.1])
    (show x + δ / 2 < x + 3 * δ / 4 by linarith) (by linarith [hhi.2.2])
  set v₁ := (x - δ + (x - 3 * δ / 4)) / 2 with hv₁
  set v₂ := (x + δ / 2 + (x + 3 * δ / 4)) / 2 with hv₂
  set P := ∫ y in (x - δ / 4)..(x + δ / 4), f y with hP
  have hP0 : 0 < P := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hf.integrable.intervalIntegrable
      (fun y hy => h.pos y (hin y ⟨by linarith [hy.1], by linarith [hy.2]⟩)) (by linarith)
  obtain ⟨κ, hκ, k1, k2, k3⟩ : ∃ κ : ℝ, 0 < κ ∧ 3 * κ < gain f (x - δ) v₁ (x - 3 * δ / 4) ∧
      3 * κ < gain f (x + δ / 2) v₂ (x + 3 * δ / 4) ∧ 64 * (κ * (x + δ - (x - δ))) ≤ P ^ 2 := by
    refine ⟨min (gain f (x - δ) v₁ (x - 3 * δ / 4) / 4) (min
      (gain f (x + δ / 2) v₂ (x + 3 * δ / 4) / 4) (P ^ 2 / (128 * δ))), by positivity, ?_, ?_, ?_⟩
    · linarith [min_le_left (gain f (x - δ) v₁ (x - 3 * δ / 4) / 4) (min
        (gain f (x + δ / 2) v₂ (x + 3 * δ / 4) / 4) (P ^ 2 / (128 * δ)))]
    · linarith [(min_le_right (gain f (x - δ) v₁ (x - 3 * δ / 4) / 4) (min
        (gain f (x + δ / 2) v₂ (x + 3 * δ / 4) / 4) (P ^ 2 / (128 * δ)))).trans (min_le_left _ _)]
    · have := (min_le_right (gain f (x - δ) v₁ (x - 3 * δ / 4) / 4) (min
        (gain f (x + δ / 2) v₂ (x + 3 * δ / 4) / 4) (P ^ 2 / (128 * δ)))).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at this
      linarith
  have cut (y : ℝ) (hy : y ∈ Icc (x - δ) (x + δ)) := cut_const hf h (hin y hy) hκ
  have c1 := cut (x - δ) ⟨le_rfl, by linarith⟩
  have c2 := cut v₁ ⟨by linarith, by linarith⟩
  have c3 := cut (x - 3 * δ / 4) ⟨by linarith, by linarith⟩
  have c4 := cut (x + δ / 2) ⟨by linarith, by linarith⟩
  have c5 := cut v₂ ⟨by linarith, by linarith⟩
  have c6 := cut (x + 3 * δ / 4) ⟨by linarith, by linarith⟩
  have c7 := cut x ⟨by linarith, by linarith⟩
  have c8 := cuts_likely (D := D) hf hwin (p₀ := x - δ / 4) (q₀ := x + δ / 4) (by linarith)
    (by linarith) (by linarith) hDsub
  have c9 := LWHP.of_ae (f := f) (P := fun n X => Function.Injective X ∧ Common f D X) fun n =>
    (ae_injective f n).and (common_knots hf hD.interval n)
  refine ((c1.and (c2.and c3)).and ((c4.and (c5.and c6)).and (c7.and (c8.and c9)))).transfer ?_
  filter_upwards [eventually_gt_atTop 0] with n hn X
    ⟨⟨c1, c2, c3⟩, ⟨c4, c5, c6⟩, c7, ⟨τ, c8⟩, hX, hC⟩
  refine ⟨τ, ?_, fun s hs => ?_⟩
  · have := (hsub ⟨by linarith [c8.1.1], by linarith [c8.1.2]⟩ : τ ∈ _).1
    exact this
  · obtain ⟨p, hp, p1⟩ := knot_inside hf.integrable hX
      ((Icc_subset_Icc le_rfl (by linarith)).trans hDsub) (by linarith) (by linarith) c1 c2 c3 k1 hs
    obtain ⟨q, hq, q1⟩ := knot_inside hf.integrable hX
      ((Icc_subset_Icc (by linarith) (by linarith)).trans hDsub) (by linarith) (by linarith)
      c4 c5 c6 k2 hs
    exact H f D n X a b _ _ _ _ τ hf hD.closed hn hX hC h hlo.2.1 hhi.2.2 hDsub
      ⟨hosc, fun p q r1 r2 r3 r4 r5 r6 => count_of_cut hf hn hX (v := x) (by linarith)
        (by linarith) k3 c7 r1 r2 r3 r4 r5 r6⟩ c8 s hs
      ⟨p, hp, p1.1, by linarith [p1.2]⟩ ⟨q, hq, by linarith [q1.1], by linarith [q1.2]⟩

/-- All best cores agree near a point of a curved piece. -/
theorem agree_near (hf : Density f) (hD : IsDomain f D) (h : Curved f a b) (hx : x ∈ Ioo a b) :
    ∃ U ∈ 𝓝 x, LWHP f fun _ X => ∀ s s', IsBest f D X s → IsBest f D X s' →
      ∀ z ∈ s, z.1 ∈ U → z ∈ s' := by
  obtain ⟨c, hc, H⟩ := agree
  obtain ⟨δ, hδ, hsub, hosc⟩ := exists_calm h hx hc univ_mem
  have hin : ∀ y ∈ Icc (x - δ) (x + δ), y ∈ Ioo a b := fun y hy => (hsub hy).2
  have hlo := hin _ (left_mem_Icc.2 (by linarith : x - δ ≤ x + δ))
  have hhi := hin _ (right_mem_Icc.2 (by linarith : x - δ ≤ x + δ))
  refine ⟨Ioo (x - δ / 2) (x + δ / 2), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  set P := ∫ y in (x - δ / 2)..(x + δ / 2), f y with hP
  have hP0 : 0 < P := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hf.integrable.intervalIntegrable
      (fun y hy => h.pos y (hin y ⟨by linarith [hy.1], by linarith [hy.2]⟩)) (by linarith)
  have k3 : 64 * (P ^ 2 / (128 * δ) * (x + δ - (x - δ))) ≤ P ^ 2 := by
    refine le_of_eq ?_; field_simp; ring
  have c1 := shared_likely hf hD h hlo.1 (show x - δ < x - δ / 2 by linarith)
    (by linarith [hx.2])
  have c2 := shared_likely hf hD h (show a < x + δ / 2 by linarith [hx.1])
    (show x + δ / 2 < x + δ by linarith) hhi.2
  have c3 := cut_const hf h hx (show 0 < P ^ 2 / (128 * δ) by positivity)
  have c9 := LWHP.of_ae (f := f) (P := fun n X => Function.Injective X ∧ Common f D X) fun n =>
    (ae_injective f n).and (common_knots hf hD.interval n)
  refine ((c1.and c2).and (c3.and c9)).transfer ?_
  filter_upwards [eventually_gt_atTop 0] with n hn X
    ⟨⟨⟨τ, t1, t2⟩, ⟨σ, r1, r2⟩⟩, c3, hX, hC⟩ s s' hs hs' z hz hzU
  have sub : Icc τ σ ⊆ Icc (x - δ) (x + δ) := Icc_subset_Icc t1.1.le r1.2.le
  have cnt (y : ℝ) : below X y ≤ below X y ∧ below X y ≤ upto X y :=
    ⟨le_rfl, FreeCuts.below_le_upto X y⟩
  obtain ⟨u, v, u', v', m, e1, e2⟩ := H f D n X a b (τ, below X τ) (σ, below X σ) s s' hf hn hC h
    (hlo.1.trans t1.1) (by simp only; linarith [t1.2, r1.1]) (r1.2.trans hhi.2)
    (fun y hy y' hy' => hosc y (sub hy) y' (sub hy'))
    (count_of_cut hf hn hX (v := x) (by linarith) (by linarith) k3 c3 t1.1.le t1.2 r1.1 r1.2.le
      (cnt τ) (cnt σ)) hs hs' (t2 s hs) (r2 s hs) (t2 s' hs') (r2 s' hs')
  have := mem_between (e1 ▸ hs.1.chain) (e1 ▸ hz) (t1.2.trans hzU.1) (hzU.2.trans r1.1)
  rw [e2]; simp [this]

theorem steps_ext {s s' : List Knot} (h : Steps s) (h' : Steps s') (hm : ∀ z, z ∈ s ↔ z ∈ s') :
    s = s' := by
  have k := chain_iff.1 h
  have k' := chain_iff.1 h'
  have nd {s : List Knot} (k : s.Pairwise fun p q => p.1 < q.1 ∧ p.2 ≤ q.2) : s.Nodup :=
    k.imp fun h e => h.1.ne (congrArg Prod.fst e)
  exact List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd (h1.1.trans h2.1) (lt_irrefl _)) k k'
    ((List.perm_ext_iff_of_nodup (nd k) (nd k')).2 hm)

/-- **All best histograms agree in a compact window.** With a probability that tends to one, all best
cores have the same knots in a given compact interval inside a curved piece. So the numbers of bins
of best histograms differ only outside of the window. -/
theorem agree_window (hf : Density f) (hD : IsDomain f D) (h : Curved f a b) (hu : a < u)
    (hw : w < b) : LWHP f fun _ X => ∀ s s', IsBest f D X s → IsBest f D X s' →
      s.filter (fun z => z.1 ∈ Icc u w) = s'.filter fun z => z.1 ∈ Icc u w := by
  classical
  have hsub : Icc u w ⊆ Ioo a b := Icc_subset_Ioo hu hw
  have key (y : ℝ) : ∃ U ∈ 𝓝 y, y ∈ Icc u w → LWHP f fun _ X => ∀ s s', IsBest f D X s →
      IsBest f D X s' → ∀ z ∈ s, z.1 ∈ U → z ∈ s' := by
    by_cases hy : y ∈ Icc u w
    · obtain ⟨U, hU, k⟩ := agree_near hf hD h (hsub hy); exact ⟨U, hU, fun _ => k⟩
    · exact ⟨univ, univ_mem, fun h => absurd h hy⟩
  choose U hU k using key
  obtain ⟨t, ht, hcov⟩ := isCompact_Icc.elim_nhds_subcover U fun y _ => hU y
  refine (LWHP.ball t fun y hy => k y (ht y hy)).transfer (.of_forall fun n X hX s s' hs hs' => ?_)
  have one {s s' : List Knot} (hs : IsBest f D X s) (hs' : IsBest f D X s') {z : Knot} (hz : z ∈ s)
      (hzI : z.1 ∈ Icc u w) : z ∈ s' := by
    obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 (hcov hzI)
    exact hX y hy s s' hs hs' z hz hzy
  have st {s : List Knot} (hs : IsBest f D X s) : Steps (s.filter fun z => z.1 ∈ Icc u w) :=
    chain_iff.2 ((chain_iff.1 hs.1.chain).filter _)
  refine steps_ext (st hs) (st hs') fun z => ?_
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => ⟨one hs hs' h.1 h.2, h.2⟩, fun h => ⟨one hs' hs h.1 h.2, h.2⟩⟩

end TameBins.Gap
