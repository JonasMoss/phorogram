module
public import PriceSides.BelowOwn
public import Penalised.FastAttainedRisk
import Mathlib.Tactic

/-! **Below the jump the noise costs twice the best loss.** If the price is of the order L and lies far below
L + (5/3) log L, every cut between long bins carries a short bin, and the noise in the short bins costs twice
the loss of the long bins. The lower bound comes from a somewhat higher price: raising the price cannot raise the
weight that is paid for. The upper bound comes from the long bin before each short one. -/
noncomputable section
@[expose] public section
namespace OracleCount.PriceSides
open Real Set Filter Topology MeasureTheory Penalised Penalised.Extreme Penalised.Extreme.Fast
open ScanSampleRate ScanPooled MarkedBase LocateBudget LocateRaw LocateLong MarkedPieces LocateProbe
open scoped Classical
variable {N : ℕ → ℕ} {V Y W z : ℕ → ℝ} {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins} {f v : ℝ → ℝ}
  {b U α γ M : ℝ} {D S : Bins}

theorem data_ext (hf : H1Density f) (n : ℕ) : data (ext f) n = data f n := by rw [data,hf.law_ext]

theorem mass_ext (hf : H1Density f) (m : Bool) {n : ℕ} (F : (Fin n → ℝ) → Bins) (h L : ℝ) (v : ℝ → ℝ) :
    LocateRaw.mass m (ext f) F h L v = LocateRaw.mass m f F h L v := by
  simp only [LocateRaw.mass,data_ext hf]

private theorem cut {s s' u u' g M : ℝ} (h : s'-u' ≤ g) (h1 : -M ≤ s'-s) (h2 : u'-u ≤ M) : s-u ≤ g+2*M := by
  linarith

/-- The short bins weigh at most as much as the long ones: the mean excess tends to zero. -/
theorem short_excess (r : Row N V Y W z f α fit) (hf : H1Density f) (P : Conditions f D S b U)
    (hw : LocateRaw.Weight v M) (hn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ v x) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ i in atTop,
      Y i*(∫ X, max 0 (RawWeight.total true (Y i/V i^6) v (fit i X) -
        RawWeight.total false (Y i/V i^6) v (fit i X)) ∂data f (N i)) ≤ e i := by
  obtain ⟨T,hR⟩ := model hf P
  have re := r.extend hf
  have := hR.dens.prob
  simp only [← data_ext hf]
  let G := fun (a : ℝ × ℝ) (i : ℕ) X => max 0 (RawWeight.total true (Y i/V i^6) ((Icc a.1 a.2).indicator v) (fit i X) -
    RawWeight.total false (Y i/V i^6) ((Icc a.1 a.2).indicator v) (fit i X))
  have hint : ∀ᶠ i in atTop, ∀ I, MeasurableSet I → ∀ m, Integrable
      (fun X => RawWeight.total m (Y i/V i^6) (I.indicator v) (fit i X)) (data (ext f) (N i)) := by
    filter_upwards [r.reg.pos_w,re.obs,re.valid] with i hw' ho hv I hI m
    exact (hw.ind hI).int ho hv hw' m _
  have hloc (a : ℝ × ℝ) (ha : a ∈ D) : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ i in atTop,
      Y i*(∫ X, G a i X ∂data (ext f) (N i)) ≤ e i := by
    obtain ⟨hl,ht,hr⟩ := P.partition.proper _ ha
    by_cases hs : a ∈ S
    · obtain ⟨F,s,_,_,_,hs',_,_,_,hpiece⟩ := P.slope _ hs
      refine owned_local re hR hs' hl hr (fun y hy => ⟨_,hpiece.ext_deriv y hy,?_⟩) hw hn
      rw [← sq_abs (F y)]
      exact pow_le_pow_left₀ hs'.le (hpiece.steep y (Ioo_subset_Icc_self hy)) 2
    have h := (LocateBudget.flat re hR hl hr ht.le (P.flat a ha hs)).mul_const (2*M)
    rw [zero_mul] at h
    refine ⟨_,h,?_⟩
    filter_upwards [r.reg.pos,r.reg.pos_w,re.obs,re.valid,hint] with i hh hw' ho hv hi
    have i3 := LocateCount.integrable ho hv hw' a.1 a.2
    have hle := integral_mono_ae ((integrable_const (0:ℝ)).sup ((hi _ (measurableSet_Icc (a := a.1) (b := a.2)) true).sub
      (hi _ (measurableSet_Icc (a := a.1) (b := a.2)) false))) (i3.const_mul (2*M)) (hv.mono fun X hX => by
        have b1 := LocateJunction.bound hX.1 hw.pos hw.bound true (Y i/V i^6) a.1 a.2
        have b2 := LocateJunction.bound hX.1 hw.pos hw.bound false (Y i/V i^6) a.1 a.2
        have h0 := (abs_nonneg _).trans b1
        exact max_le (h0.trans (by beta_reduce; rw [mul_assoc,two_mul]; exact le_add_of_nonneg_left h0))
          (((le_abs_self _).trans ((abs_sub _ _).trans (add_le_add b1 b2))).trans_eq (by ring)))
    rw [integral_const_mul] at hle
    refine (mul_le_mul_of_nonneg_left hle hh.le).trans_eq ?_
    unfold LocateBudget.size
    ring
  choose! e he hle using hloc
  refine ⟨_,by simpa using (tendsto_finsetSum D he).add (r.reg.h_zero.mul_const (D.card*(2*M))),?_⟩
  filter_upwards [(Filter.eventually_all_finset D).mpr hle,r.reg.pos,r.reg.pos_w,re.obs,re.valid,hint] with i hi hh hw' ho hv ht
  have h := Finset.sum_le_sum hi
  have ig (a : ℝ × ℝ) : Integrable (G a i) (data (ext f) (N i)) :=
    (integrable_const (0:ℝ)).sup ((ht _ measurableSet_Icc true).sub (ht _ measurableSet_Icc false))
  have hm := integral_mono_ae ((integrable_const (0:ℝ)).sup ((hw.int ho hv hw' true (Y i/V i^6)).sub (hw.int ho hv hw' false _)))
    ((integrable_finsetSum D fun a _ => ig a).add (integrable_const (D.card*(2*M)))) (hv.mono fun X hX => by
      have hp : 0 ≤ ∑ a ∈ D, G a i X := Finset.sum_nonneg fun _ _ => le_max_left ..
      have hM := hw.pos
      refine max_le (by simp only [Pi.add_apply]; positivity) ?_
      simp only [Pi.add_apply,Pi.sub_apply]
      rw [LocateJunction.decompose P.partition hX.1 true _ v,LocateJunction.decompose P.partition hX.1 false _ v,
        ← Finset.sum_sub_distrib,← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a _ => ?_
      have h1 := (abs_le.mp (LocateJunction.edge hX.1 hM hw.bound true (Y i/V i^6) a.1 a.2)).1
      have h2 := (abs_le.mp (LocateJunction.edge hX.1 hM hw.bound false (Y i/V i^6) a.1 a.2)).2
      exact cut (le_max_right ..) h1 h2)
  simp only [Pi.add_apply] at hm
  rw [integral_add (integrable_finsetSum D fun a _ => ig a) (integrable_const _),integral_finsetSum D fun a _ => ig a,
    integral_const,probReal_univ,one_smul] at hm
  refine (mul_le_mul_of_nonneg_left hm hh.le).trans ?_
  rw [mul_add,Finset.mul_sum]
  exact add_le_add h le_rfl

theorem short_le_long (r : Row N V Y W z f α fit) (hf : H1Density f) (P : Conditions f D S b U)
    (hw : LocateRaw.Weight v M) (hn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ v x) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ i in atTop,
      LocateRaw.mass true f (fit i) (Y i) (V i) v ≤ LocateRaw.mass false f (fit i) (Y i) (V i) v + e i := by
  obtain ⟨e,he,hle⟩ := short_excess r hf P hw hn
  have := hf.prob
  refine ⟨e,he,?_⟩
  filter_upwards [hle,r.reg.pos,r.reg.pos_w,r.obs,r.valid] with i hi hh hw' ho hv
  have i1 := hw.int ho hv hw' true (Y i/V i^6)
  have i2 := hw.int ho hv hw' false (Y i/V i^6)
  have h := integral_mono (i1.sub i2) ((integrable_const (0:ℝ)).sup (i1.sub i2)) fun X => le_max_right 0 _
  simp only [Pi.sub_apply] at h
  rw [integral_sub i1 i2] at h
  have := (mul_le_mul_of_nonneg_left h hh.le).trans hi
  rw [mul_sub] at this
  exact sub_le_iff_le_add'.mp this

/-- At prices between L and the critical one the two weights have the same limit. -/
theorem short_floor (r : Row N V Y W z f α fit) (hf : H1Density f) (P : Conditions f D S b U) (hg : 0 ≤ γ)
    (hx : Tendsto (offset z V) atTop atBot) (hfl : ∀ᶠ i in atTop, V i ≤ z i) :
    Tendsto (fun i => LocateRaw.mass true f (fit i) (Y i) (V i) (value (ext f) γ)) atTop (𝓝 (target f γ S)) := by
  obtain ⟨T,hR⟩ := model hf P
  have re := r.extend hf
  let v := value (ext f) γ
  have hw := LocateLong.weight hR hg
  have hz (i) : ScanBlocks.threshold (V i) (offset z V i) 0 = z i := by
    unfold ScanBlocks.threshold offset LossProbe.center; ring
  have near : ∀ᶠ i in atTop, ∀ᵐ X ∂data f (N i), NearMax (W i) 1
      (criterion α (ScanBlocks.threshold (V i) (offset z V i) 0) X) (fit i X) := by simpa only [hz] using r.near
  have hfl' : ∀ᶠ i in atTop, -(5/3)*log (V i) ≤ offset z V i := hfl.mono fun i hi => by
    unfold offset LossProbe.center; linarith
  have hloc (a : ℝ × ℝ) (ha : a ∈ D) : Tendsto (fun i => localMass true (ext f) (fit i) (Y i) (V i) v a -
      localMass false (ext f) (fit i) (Y i) (V i) v a) atTop (𝓝 0) := by
    obtain ⟨hl,ht,hr⟩ := P.partition.proper _ ha
    by_cases hs : a ∈ S
    · obtain ⟨F,s,t,M,β,hs',hT,hM,hβ,hpiece⟩ := P.slope _ hs
      have hpos (y) (hy : y ∈ Icc a.1 a.2) := P.pos.trans_le (hpiece.lower y hy)
      have h := starts_limit r.reg hx (LocateProbe.shift r.reg.level r.price) hfl' r.power P.pos hR.ordered hs' hf
        hR.slopes hT hM hβ hpiece ht.le (v := v)
        (hpiece.cont.continuousOn.rpow_const fun y hy => Or.inl (hpos y hy).ne')
        (fun y hy => rpow_nonneg (hpos y hy).le _) r.obs near
      simpa only [localMass,LocateRaw.mass,data_ext hf] using h
    have h (m : Bool) := LocateRaw.flat re hR hl hr ht.le (P.flat a ha hs) hw m
    simpa using (h true).sub (h false)
  have hs (m : Bool) := LocateRaw.split re hR P.partition hw m
  have h := (((tendsto_finsetSum D hloc).add (hs true)).sub (hs false)).add (LocateLong.limit r hf P hg)
  simp only [Finset.sum_const_zero,zero_add,sub_zero] at h
  refine h.congr fun i => ?_
  rw [Finset.sum_sub_distrib]
  simp only [mass_ext hf]
  ring

/-- At the fitting power, for all prices of the order L that lie far below the critical one. -/
theorem short_fitting (r : Row N V Y W z f α fit) (hf : H1Density f) (P : Conditions f D S b U)
    (hx : Tendsto (offset z V) atTop atBot) :
    Tendsto (fun i => LocateRaw.mass true f (fit i) (Y i) (V i) (value (ext f) α)) atTop (𝓝 (target f α S)) := by
  obtain ⟨T,hR⟩ := model hf P
  have h1 := LocateLong.limit r hf P r.power
  have rep {z' : ℕ → ℝ} {fit' : (i : ℕ) → (Fin (N i) → ℝ) → Bins} (r' : Row N V Y W z' f α fit') :
      Tendsto (fun i => LocateWeight.paid f α (fit' i) (Y i) -
        (LocateRaw.mass false f (fit' i) (Y i) (V i) (value (ext f) α) +
          LocateRaw.mass true f (fit' i) (Y i) (V i) (value (ext f) α))) atTop (𝓝 0) := by
    simpa only [mass_ext hf,LocateWeight.paid,data_ext hf] using LocateWeight.replacement (r'.extend hf) hR
  let y := fun i => max (z i+1) (V i)
  have hy : Tendsto (fun i => y i/V i) atTop (𝓝 1) := by
    have h := (r.price.add ((tendsto_const_nhds (x := (1:ℝ))).div_atTop r.reg.level)).max
      (tendsto_const_nhds (x := (1:ℝ)))
    rw [add_zero,max_self] at h
    refine h.congr' ?_
    filter_upwards [r.reg.level.eventually (eventually_gt_atTop 0)] with i hi
    change max (z i/V i+1/V i) 1 = max (z i+1) (V i)/V i
    rw [← add_div,← max_div_div_right hi.le,div_self hi.ne']
  have hxy : Tendsto (offset y V) atTop atBot := by
    have hlog : Tendsto (fun i => -(5/3)*log (V i)) atTop atBot :=
      (tendsto_log_atTop.comp r.reg.level).const_mul_atTop_of_neg (by norm_num)
    refine tendsto_atBot.mpr fun c => ?_
    filter_upwards [hx.eventually (eventually_le_atBot (c-1)),hlog.eventually (eventually_le_atBot c)] with i h2 h3
    unfold offset LossProbe.center at *
    rcases max_cases (z i+1) (V i) with h|h <;> simp only [y] <;> rw [h.1] <;> linarith
  have ry := LocateMenu.row r hy
  have h2 := short_floor ry hf P r.power hxy (Eventually.of_forall fun i => le_max_right ..)
  have h3 := LocateLong.limit ry hf P r.power
  have hlo := (((((rep ry).add h3).add h2).sub (r.reg.h_zero.const_mul 2)).sub (rep r)).sub h1
  obtain ⟨e,he,hle⟩ := short_le_long r hf P (LocateLong.weight hR r.power) fun x hx =>
    rpow_nonneg (P.pos.trans_le (P.lower x hx)).le _
  have hhi := h1.add he
  rw [add_zero] at hhi
  simp only [mul_zero,zero_add,sub_zero,add_sub_cancel_left] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ hle
  filter_upwards [LocateMenu.comparison r hf] with i hi
  have := hi (y i) (le_max_left ..)
  linarith

/-- At every evaluation power. -/
theorem short_all (r : Row N V Y W z f α fit) (hf : H1Density f) (P : Conditions f D S b U) (hg : 0 ≤ γ)
    (hx : Tendsto (offset z V) atTop atBot) :
    Tendsto (fun i => LocateRaw.mass true f (fit i) (Y i) (V i) (value (ext f) γ)) atTop (𝓝 (target f γ S)) := by
  obtain ⟨T,hR⟩ := model hf P
  have := hf.prob
  have hb := P.pos
  have hU := hb.trans_le hR.ordered
  let K := U^γ/b^α
  let v := fun x => K*value (ext f) α x-value (ext f) γ x
  have hK : 0 ≤ K := by unfold K; positivity
  have w1 := LocateLong.weight hR r.power
  have w2 := LocateLong.weight hR hg
  have hv : LocateRaw.Weight v (K*U^α+U^γ) := by
    refine ⟨by positivity,(w1.meas.const_mul K).sub w2.meas,fun x hx => (abs_sub _ _).trans (add_le_add ?_ (w2.bound x hx))⟩
    rw [abs_mul,abs_of_nonneg hK]
    exact mul_le_mul_of_nonneg_left (w1.bound x hx) hK
  have hn (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 ≤ v x := by
    have h1 := rpow_le_rpow hb.le (P.lower x hx) r.power
    have h2 := rpow_le_rpow (hb.trans_le (P.lower x hx)).le (P.upper x hx) hg
    refine sub_nonneg.mpr (h2.trans ?_)
    unfold K value
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have lin (m : Bool) : ∀ᶠ i in atTop, LocateRaw.mass m f (fit i) (Y i) (V i) v =
      K*LocateRaw.mass m f (fit i) (Y i) (V i) (value (ext f) α)-LocateRaw.mass m f (fit i) (Y i) (V i) (value (ext f) γ) := by
    filter_upwards [r.obs,r.valid,r.reg.pos_w] with i ho hd hw
    have i1 := w1.int ho hd hw m (Y i/V i^6)
    have i2 := w2.int ho hd hw m (Y i/V i^6)
    unfold LocateRaw.mass RawTransfer.mean
    rw [mul_left_comm K,← mul_sub,← integral_const_mul K,← integral_sub (i1.const_mul K) i2]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    simp only [RawWeight.total,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold RawWeight.weight
    split
    · rfl
    · simp
  obtain ⟨e,he,hle⟩ := short_le_long r hf P hv hn
  obtain ⟨e',he',hle'⟩ := short_le_long r hf P w2 fun x hx => rpow_nonneg (hb.trans_le (P.lower x hx)).le _
  have l1 := LocateLong.limit r hf P r.power
  have l2 := LocateLong.limit r hf P hg
  have hlo := ((l2.add ((short_fitting r hf P hx).const_mul K)).sub (l1.const_mul K)).sub he
  have hhi := l2.add he'
  rw [add_sub_cancel_right,sub_zero] at hlo
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ hle'
  filter_upwards [hle,lin true,lin false] with i h1 h2 h3
  linarith

/-- **Three times the best loss below the jump**, for every observable near maximiser. -/
theorem below_full (r : Row N V Y W z f α fit) (hf : H1Density f) (P : Conditions f D S b U) (hS : S.Nonempty)
    (hg : 0 ≤ γ) (hx : Tendsto (offset z V) atTop atBot) :
    Tendsto (fun i => MarkedSplit.full γ f (fit i) (Y i)) atTop (𝓝 (3*(target f γ S/2))) := by
  have h := ((LocateShort.limit r hf P hg).add (short_all r hf P hg hx)).add (AttainedRisk.long_limit r hf P hS hg)
  rw [show 0+target f γ S+target f γ S/2 = 3*(target f γ S/2) by ring] at h
  refine h.congr' ?_
  filter_upwards [MarkedSplit.split r.reg hf P hg r.obs r.valid] with i hi
  rw [hi]
  ring

end OracleCount.PriceSides
