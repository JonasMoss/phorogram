module

public import WeakTrend.Shape
public import WeakTrend.Lower
import Mathlib.Tactic

/-! # The oracle cuts at the points where the two distribution functions agree

`crossBins`: the bins between the points where the empirical distribution function agrees with the
true one. The histogram with these bins has the loss b² ∑ spread (`cross_loss`). The oracle does at
least as well, and `oracle_ge` bounds what it can gain, for each sample. -/

open MeasureTheory Set Finset OracleCount.GeneralPilot
noncomputable section
@[expose] public section
namespace OracleCount.WeakTrend

variable {n i j M : ℕ} {b K x y l r : ℝ} {h : ℝ → ℝ} {X : Fin n → ℝ} {B : Bins}

theorem tilt_bin (hh : Shape K h) (hlr : l < r) (X : Fin n → ℝ) :
    binLossOf (tilt h b) X l r = b^2*spread h l r +
      (tcdf h b r - tcdf h b l - sampleMass X l r)^2/(r-l) := by
  have h0 := (sub_pos.mpr hlr).ne'
  have hc := hh.cont
  have e1 := spread_shift (h := tilt h b) (tilt_cont hh b) hlr (sampleHeight X l r)
  have e2 : avg (tilt h b) l r = 1 + b*avg h l r := by
    unfold avg tilt
    rw [intervalIntegral.integral_add (by simp) (by apply Continuous.intervalIntegrable; fun_prop),
      intervalIntegral.integral_const_mul]
    simp; field_simp
  have e3 : spread (tilt h b) l r = b^2*spread h l r := by
    rw [spread, spread, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [e2, tilt]; ring
  rw [binLossOf, e1, e3, avg, tilt_int hh, sampleHeight]
  field_simp

/-- The bins between the points where the two distribution functions agree. -/
def crossBins (h : ℝ → ℝ) (b : ℝ) (hn : 0 < n) (X : Fin n → ℝ) : Bins :=
  (zeroBins 0 n (ulst h b hn X)).image fun e => (qt h b e.1, qt h b e.2)

theorem last_zero (hn : 0 < n) (Y : Fin n → ℝ) : At0 0 n (lst 0 hn Y) := by
  unfold At0
  rw [lst, cnt_take _ le_rfl, filter_true_of_mem fun r _ => (cellOf 0 hn (Y r)).2, card_univ,
    Fintype.card_fin, add_zero]

theorem zeroBins_part (hn : 0 < n) (X : Fin n → ℝ) : FreePartition (zeroBins 0 n (ulst h b hn X)) :=
  zeroBins_free two_pos' hn (last_zero hn _)

theorem zeroBins_mem (hn : 0 < n) {e : ℝ × ℝ} (he : e ∈ zeroBins 0 n (ulst h b hn X)) :
    e.1 ∈ Set.Icc (0:ℝ) 1 ∧ e.2 ∈ Set.Icc (0:ℝ) 1 ∧ e.1 < e.2 := by
  have p := (zeroBins_part hn X).proper e he
  exact ⟨⟨p.1, by linarith⟩, ⟨by linarith, p.2.2⟩, p.2.1⟩

theorem crossBins_part (hh : Shape K h) (hb : |b| * K < 1) (hn : 0 < n) (X : Fin n → ℝ) :
    FreePartition (crossBins h b hn X) := by
  have hP := zeroBins_part (h := h) (b := b) hn X
  have hq := qt_strict (b := b) hh hb
  refine ⟨fun e he => ?_, fun _ _ => ⟨trivial, trivial⟩, fun e he d hd => ?_, fun t ht => ?_⟩
  · obtain ⟨e', he', rfl⟩ := mem_image.mp he
    have m := zeroBins_mem hn he'
    exact ⟨(qt_mem hh m.1).1, hq m.1 m.2.1 m.2.2, (qt_mem hh m.2.1).2⟩
  · obtain ⟨e', he', rfl⟩ := mem_image.mp he
    obtain ⟨d', hd', rfl⟩ := mem_image.mp hd
    have m := zeroBins_mem hn he'
    have m' := zeroBins_mem hn hd'
    rcases hP.sep e' he' d' hd' with h1 | h1 | h1
    · rw [h1]; exact .inl rfl
    · exact .inr (.inl (hq.monotoneOn m.2.1 m'.1 h1))
    · exact .inr (.inr (hq.monotoneOn m'.2.1 m.1 h1))
  · have ht' := Set.Ico_subset_Icc_self ht
    have h1 : tcdf h b t < 1 := by
      rw [← tcdf_one (b := b) hh]
      exact tcdf_strict hh hb ht' ⟨zero_le_one, le_rfl⟩ ht.2
    obtain ⟨e, he, h2⟩ := hP.covers (tcdf h b t) ⟨(tcdf_mem hh hb ht').1, h1⟩
    have m := zeroBins_mem hn he
    refine ⟨_, mem_image_of_mem _ he, ?_, (lt_qt hh hb ht' m.2.1).mpr h2.2⟩
    exact not_lt.mp (mt (lt_qt hh hb ht' m.1).mp (not_lt.mpr h2.1))

/-- A sum over the bins as a sum over the gaps. -/
theorem crossBins_sum (hh : Shape K h) (hb : |b| * K < 1) (hn : 0 < n) (X : Fin n → ℝ)
    (φ : ℝ × ℝ → ℝ) : ∑ e ∈ crossBins h b hn X, φ e = ∑ p ∈ spots n,
      ind (Cons p.2 p.1 (ulst h b hn X)) * φ (qt h b ((p.2:ℝ)/n), qt h b (((p.2+p.1:ℕ):ℝ)/n)) := by
  have hq := (qt_strict (b := b) hh hb).injOn
  rw [crossBins, sum_image, zeroBins_sum two_pos' hn]
  · refine sum_congr rfl fun p hp => ?_
    have := mem_spots.mp hp
    simp only [tk_id hn (show p.2 ≤ n by omega), tk_id hn this.2]
  · intro e he d hd h1
    have m := zeroBins_mem hn (mem_coe.mp he)
    have m' := zeroBins_mem hn (mem_coe.mp hd)
    exact Prod.ext (hq m.1 m'.1 (Prod.mk.inj h1).1) (hq m.2.1 m'.2.1 (Prod.mk.inj h1).2)

/-- At the ends of these bins the two distribution functions agree. -/
theorem zero_agree (hn : 0 < n) {Y : Fin n → ℝ} (hY : ∀ i, Y i ∈ Set.Ioo (0:ℝ) 1) (hi : i ≤ n)
    (h0 : At0 0 i (lst 0 hn Y)) : leftCDF Y ((i:ℝ)/n) = (i:ℝ)/n := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := ht_eq two_pos' hn hi hY
  rw [at0_iff.mp h0, Int.cast_zero, tk_id hn hi, wcdf_id] at h1
  linarith [(mul_eq_zero.mp h1.symm).resolve_left hn0.ne']

theorem cross_agree (hh : Shape K h) (hb : |b| * K < 1) (hn : 0 < n)
    (hX : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1) {e : ℝ × ℝ} (he : e ∈ crossBins h b hn X) :
    leftCDF X e.1 = tcdf h b e.1 ∧ leftCDF X e.2 = tcdf h b e.2 := by
  obtain ⟨d, hd, rfl⟩ := mem_image.mp he
  have m := zeroBins_mem hn hd
  obtain ⟨p, hp, h1, rfl⟩ := mem_zeroBins.mp hd
  have hp := mem_spots.mp hp
  have hU : ∀ i, tcdf h b (X i) ∈ Set.Ioo (0:ℝ) 1 := fun i => tcdf_mem' hh hb (hX i)
  have key (i : ℕ) (hi : i ≤ n) (h0 : At0 0 i (ulst h b hn X)) :
      leftCDF X (qt h b (tk 0 n i)) = tcdf h b (qt h b (tk 0 n i)) := by
    have m := frac_mem hi
    rw [tk_id hn hi, qt_eq hh m, ← leftCDF_tcdf hh hb hX (qt_mem hh m), qt_eq hh m]
    exact zero_agree hn hU hi h0
  exact ⟨key _ (by omega) h1.1, key _ hp.2 h1.right⟩

/-- **The loss with these bins.** Only the bias is left. -/
theorem cross_loss (hh : Shape K h) (hb : |b| * K < 1) (hn : 0 < n)
    (hX : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1) : histLoss (tilt h b) X (crossBins h b hn X) =
      b^2 * ∑ e ∈ crossBins h b hn X, spread h e.1 e.2 := by
  have hP := crossBins_part hh hb hn X
  rw [hP.histLoss_cont X (tilt_cont hh b), lossOf, mul_sum]
  refine sum_congr rfl fun e he => ?_
  have p := hP.proper e he
  have a := cross_agree hh hb hn hX he
  rw [tilt_bin hh p.2.1, sampleMass_eq X p.2.1.le, a.1, a.2, sub_self]; simp

theorem oracle_le (hh : Shape K h) (hb : |b| * K < 1) (hn : 0 < n)
    (hX : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1) : oracleLoss (tilt h b) X ≤
      b^2 * ∑ e ∈ crossBins h b hn X, spread h e.1 e.2 := by
  rw [← cross_loss hh hb hn hX]; exact oracleLoss_le _ X (crossBins_part hh hb hn X)

/-! ### The lower bound -/

theorem sum_pieces {allowed : ℝ → Prop} (hB : PartitionOn allowed B) (φ : ℝ × ℝ → ℝ) :
    ∑ e ∈ B, φ e = pieces φ B (0,1) := by
  refine sum_congr rfl fun e he => ?_
  have p := hB.proper e he
  have e1 : piece (0,1) e = e := by simp [piece, p.1, p.2.2]
  rw [e1, ite_eq_left p.2.1]

theorem spread_total (hB : FreePartition B) (hh : Shape K h) :
    ∑ e ∈ B, spread h e.1 e.2 ≤ K^2 := by
  rw [sum_pieces hB]
  refine (pieces_le hB hh.cont le_rfl zero_lt_one le_rfl).trans ?_
  simpa using spread_bound hh.cont zero_lt_one fun x hx => hh.bound hx

theorem pieces_swap (φ : ℝ × ℝ → ℝ) (A B : Bins) :
    ∑ a ∈ A, pieces φ B a = ∑ p ∈ B, pieces φ A p := by
  unfold pieces; rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_congr rfl fun a _ => by rw [piece_comm]

/-- The number that bounds what the oracle can gain. -/
def slack (h : ℝ → ℝ) (b K : ℝ) (hn : 0 < n) (M : ℕ) (X : Fin n → ℝ) : ℝ :=
  1/((1-|b| * K)^3*(n:ℝ)^3) * gapCubes n (ulst h b hn X) -
    1/((1+|b| * K)^3*(n:ℝ)^3) * nearGaps n M (ulst h b hn X)

theorem cross_cubes (hh : Shape K h) (hb : |b| * K < 1) (hn : 0 < n) (X : Fin n → ℝ) :
    ∑ e ∈ crossBins h b hn X, (e.2-e.1)^3 ≤
      1/((1-|b| * K)^3*(n:ℝ)^3) * gapCubes n (ulst h b hn X) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hc : 0 < 1-|b| * K := by linarith
  rw [crossBins_sum hh hb hn, gapCubes, mul_sum]
  refine sum_le_sum fun p hp => ?_
  have hp := mem_spots.mp hp
  have m1 := frac_mem (n := n) (i := p.2) (by omega)
  have m2 := frac_mem (n := n) (i := p.2+p.1) hp.2
  have hle : (p.2:ℝ)/n ≤ ((p.2+p.1:ℕ):ℝ)/n := by push_cast; gcongr; linarith [p.1.cast_nonneg (α := ℝ)]
  have h1 := qt_len hh hb m1 m2 hle
  have h2 : 0 ≤ qt h b (((p.2+p.1:ℕ):ℝ)/n) - qt h b ((p.2:ℝ)/n) :=
    sub_nonneg.mpr ((qt_strict hh hb).monotoneOn m1 m2 hle)
  have h3 : qt h b (((p.2+p.1:ℕ):ℝ)/n) - qt h b ((p.2:ℝ)/n) ≤ (p.1:ℝ)/((1-|b| * K)*n) := by
    rw [le_div_iff₀ (by positivity)]
    have e : ((p.2+p.1:ℕ):ℝ)/n - (p.2:ℝ)/n = (p.1:ℝ)/n := by push_cast; ring
    rw [e, le_div_iff₀ hn0] at h1; linarith
  have h4 := pow_le_pow_left₀ h2 h3 3
  rw [div_pow, mul_pow] at h4
  calc _ ≤ ind (Cons p.2 p.1 (ulst h b hn X)) * ((p.1:ℝ)^3/((1-|b| * K)^3*(n:ℝ)^3)) :=
        mul_le_mul_of_nonneg_left h4 (ind_nonneg _)
    _ = _ := by ring

theorem slack_nonneg (hh : Shape K h) (hb : |b| * K < 1) (hn : 0 < n)
    (hX : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1) {δ : ℝ} (hδ : 0 ≤ δ) (hM : n*δ + 1 ≤ M) :
    0 ≤ slack h b K hn M X := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hK := hh.nonneg
  have hP := zeroBins_part (h := h) (b := b) hn X
  have hU : ∀ i, tcdf h b (X i) ∈ Set.Ioo (0:ℝ) 1 := fun i => tcdf_mem' hh hb (hX i)
  have h1 := bins_ge two_pos' hn hU hP.proper hP.covers hM fun e he => by
    obtain ⟨p, hp, h1, rfl⟩ := mem_zeroBins.mp he
    have hp := mem_spots.mp hp
    simp only
    rw [wcdf_id, tk_id hn hp.2, zero_agree hn hU hp.2 h1.right, sub_self, abs_zero]; exact hδ
  have h2 : ∑ e ∈ zeroBins 0 n (ulst h b hn X), (n * wcdf 0 e.2 - n * wcdf 0 e.1)^3 =
      gapCubes n (ulst h b hn X) := by
    rw [zeroBins_sum two_pos' hn, gapCubes]
    refine sum_congr rfl fun p hp => ?_
    have hp := mem_spots.mp hp
    simp only [wcdf_id, tk_id hn hp.2, tk_id hn (show p.2 ≤ n by omega)]
    congr 2
    push_cast; field_simp; ring
  have h3 : nearGaps n M (ulst h b hn X) ≤ gapCubes n (ulst h b hn X) := h1.trans_eq h2
  have h4 := nearGaps_nonneg n M (ulst h b hn X)
  have hc : 0 < 1-|b| * K := by linarith
  have h5 : 1-|b| * K ≤ 1+|b| * K := by have : 0 ≤ |b| * K := by positivity
                                        linarith
  rw [slack, sub_nonneg]
  have h6 : 1/((1+|b| * K)^3*(n:ℝ)^3) ≤ 1/((1-|b| * K)^3*(n:ℝ)^3) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  exact mul_le_mul h6 h3 h4 (by positivity)

/-- **The oracle does not gain much.** -/
theorem oracle_ge (hh : Shape K h) (hb : |b| * K < 1) (hn : 0 < n)
    (hX : ∀ i, X i ∈ Set.Ioo (0:ℝ) 1) (hM : n*(|b| * K) + 1 ≤ M) :
    b^2 * (∑ e ∈ crossBins h b hn X, spread h e.1 e.2 - K^2/12 * slack h b K hn M X) ≤
      oracleLoss (tilt h b) X := by
  classical
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hK := hh.nonneg
  have hZ := crossBins_part (b := b) hh hb hn X
  have hs := slack_nonneg hh hb hn hX (by positivity) hM
  have : Nonempty {C : Bins // FreePartition C} := ⟨⟨_, (unit_partition (G := 1) one_pos).free⟩⟩
  refine le_ciInf fun ⟨B, hB⟩ => ?_
  simp only
  by_cases hL : histLoss (tilt h b) X B ≤ (|b| * K)^2
  swap
  · refine le_trans ?_ (not_le.mp hL).le
    rw [mul_pow, sq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg b)
    have := spread_total hZ hh
    have : 0 ≤ K^2/12 * slack h b K hn M X := by positivity
    linarith
  -- the common refinement
  set Z := crossBins h b hn X
  have hlow : b^2 * ∑ e ∈ B, spread h e.1 e.2 ≤ histLoss (tilt h b) X B := by
    rw [hB.histLoss_cont X (tilt_cont hh b), lossOf, mul_sum]
    refine sum_le_sum fun e he => ?_
    have p := hB.proper e he
    rw [tilt_bin hh p.2.1]
    exact le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sub_nonneg.mpr p.2.1.le))
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg b)) hlow
  have a1 : ∑ z ∈ Z, pieces (fun e => spread h e.1 e.2) B z ≤ ∑ e ∈ B, spread h e.1 e.2 := by
    rw [pieces_swap]
    refine sum_le_sum fun e he => ?_
    have p := hB.proper e he
    exact pieces_le hZ hh.cont p.1 p.2.1 p.2.2
  have a2 : ∑ z ∈ Z, (spread h z.1 z.2 - K^2/12*((z.2-z.1)^3 -
      pieces (fun e => (e.2-e.1)^3) B z)) ≤ ∑ z ∈ Z, pieces (fun e => spread h e.1 e.2) B z := by
    refine sum_le_sum fun z hz => ?_
    have p := hZ.proper z hz
    exact pieces_ge hB hh.cont hK hh.lip p.1 p.2.1 p.2.2
  refine le_trans ?_ (a2.trans a1)
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib]
  refine sub_le_sub_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
  rw [slack]
  refine sub_le_sub (cross_cubes hh hb hn X) ?_
  -- the cuts of the refinement are near zeros
  let Q := (Z ×ˢ B).filter fun q => (piece q.1 q.2).1 < (piece q.1 q.2).2
  let g (q : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
    (tcdf h b (piece q.1 q.2).1, tcdf h b (piece q.1 q.2).2)
  have hQ : ∀ q ∈ Q, (piece q.1 q.2).1 ∈ Set.Icc (0:ℝ) 1 ∧ (piece q.1 q.2).2 ∈ Set.Icc (0:ℝ) 1 ∧
      (piece q.1 q.2).1 < (piece q.1 q.2).2 := by
    intro q hq
    obtain ⟨h1, h2⟩ := mem_filter.mp hq
    have p := hZ.proper _ (mem_product.mp h1).1
    have h3 : 0 ≤ (piece q.1 q.2).1 := p.1.trans (le_max_left _ _)
    have h4 : (piece q.1 q.2).2 ≤ 1 := (min_le_left _ _).trans p.2.2
    exact ⟨⟨h3, by linarith⟩, ⟨by linarith, h4⟩, h2⟩
  have hU : ∀ i, tcdf h b (X i) ∈ Set.Ioo (0:ℝ) 1 := fun i => tcdf_mem' hh hb (hX i)
  have hF := tcdf_strict (b := b) hh hb
  have key := bins_ge (B := Q.image g) (δ := |b| * K) two_pos' hn hU (fun e he => by
      obtain ⟨q, hq, rfl⟩ := mem_image.mp he
      have m := hQ q hq
      exact ⟨(tcdf_mem hh hb m.1).1, hF m.1 m.2.1 m.2.2, (tcdf_mem hh hb m.2.1).2⟩)
    (fun t ht => by
      have ht' := Set.Ico_subset_Icc_self ht
      have mx := qt_mem (b := b) hh ht'
      have hx1 : qt h b t < 1 := by
        rw [← qt_one hh hb]; exact qt_strict hh hb ht' ⟨zero_le_one, le_rfl⟩ ht.2
      obtain ⟨z, hz, h1⟩ := hZ.covers _ ⟨mx.1, hx1⟩
      obtain ⟨e, he, h2⟩ := hB.covers _ ⟨mx.1, hx1⟩
      have c1 : (piece z e).1 ≤ qt h b t := max_le h1.1 h2.1
      have c2 : qt h b t < (piece z e).2 := lt_min h1.2 h2.2
      have hq : (z,e) ∈ Q := mem_filter.mpr ⟨mem_product.mpr ⟨hz, he⟩, c1.trans_lt c2⟩
      have m := hQ _ hq
      refine ⟨_, mem_image_of_mem g hq, ?_, ?_⟩
      · have := hF.monotoneOn m.1 mx c1; rwa [qt_eq hh ht'] at this
      · have := hF mx m.2.1 c2; rwa [qt_eq hh ht'] at this)
    hM (fun e he => by
      obtain ⟨q, hq, rfl⟩ := mem_image.mp he
      have m := hQ q hq
      obtain ⟨h1, _⟩ := mem_filter.mp hq
      obtain ⟨hz, he⟩ := mem_product.mp h1
      simp only [g]
      rw [leftCDF_tcdf hh hb hX m.2.1, wcdf_id]
      rcases min_choice q.1.2 q.2.2 with c | c
      · have e1 : (piece q.1 q.2).2 = q.1.2 := c
        rw [e1, (cross_agree hh hb hn hX hz).2, sub_self, abs_zero]; positivity
      · have e1 : (piece q.1 q.2).2 = q.2.2 := c
        rw [e1]
        have p := hB.proper _ he
        have h2 := knot_sq_cont (tilt_cont hh b) hB hX (x := q.2.2) ⟨by linarith, p.2.2⟩ fun d hd h5 => by
          rcases hB.sep d hd _ he with h6 | h6 | h6
          · rw [h6]
          · exact h6.trans p.2.1.le
          · exact absurd h5 (not_lt.mpr h6)
        rw [tilt_int hh, tcdf_zero, sub_zero] at h2
        have h3 := sq_le_sq.mp (h2.trans hL)
        rwa [abs_of_nonneg (show 0 ≤ |b| * K by positivity)] at h3)
  have hc : 0 < 1+|b| * K := by positivity
  have b1 : ∑ e ∈ Q.image g, (n * wcdf 0 e.2 - n * wcdf 0 e.1)^3 ≤
      ∑ q ∈ Q, (n:ℝ)^3 * ((1+|b| * K)^3 * ((piece q.1 q.2).2 - (piece q.1 q.2).1)^3) := by
    refine (sum_image_le_of_nonneg fun e he => ?_).trans (sum_le_sum fun q hq => ?_)
    · obtain ⟨q, hq, rfl⟩ := mem_image.mp he
      have m := hQ q hq
      have := hF m.1 m.2.1 m.2.2
      simp only [wcdf_id, g]
      rw [← mul_sub]
      exact pow_nonneg (mul_nonneg hn0.le (sub_nonneg.mpr this.le)) 3
    · have m := hQ q hq
      have h1 := hF m.1 m.2.1 m.2.2
      have h2 := tcdf_le (b := b) hh m.1 m.2.1 m.2.2.le
      simp only [wcdf_id, g]
      rw [← mul_sub, mul_pow, ← mul_pow (1+|b| * K)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr h1.le) h2 3) (by positivity)
  have b2 : ∑ q ∈ Q, (n:ℝ)^3 * ((1+|b| * K)^3 * ((piece q.1 q.2).2 - (piece q.1 q.2).1)^3) =
      (n:ℝ)^3 * ((1+|b| * K)^3 * ∑ z ∈ Z, pieces (fun e => (e.2-e.1)^3) B z) := by
    rw [← mul_sum, ← mul_sum, sum_filter, sum_product]
    rfl
  have b3 := key.trans (b1.trans_eq b2)
  change nearGaps n M (ulst h b hn X) ≤ _ at b3
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  linarith

end OracleCount.WeakTrend
