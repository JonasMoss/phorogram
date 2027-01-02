import WindowCuts.CartLoss
import WindowCuts.GreedyGain

/-! # Deep cuts matter little, and the window of width zero is the middle -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace OracleCount.RandomCuts.WindowCuts
open Penalised.Local (Path wiener)

variable {ε l : ℝ} {w : ℝ → ℝ} {d K : ℕ}

/-- What the bins after K rounds can cost at most, altogether. -/
def deep (ε : ℝ) (K : ℕ) (l : ℝ) : ℝ := 2^K*((1/2+ε)^K*l)^3/12

theorem deep_kids (hε : 0 ≤ ε) {a c p : ℝ} (h : a < c) (hp : p ∈ win ε) (K : ℕ) :
    deep ε K (place a c p-a) + deep ε K (c-place a c p) ≤ deep ε (K+1) (c-a) := by
  have L := sub_pos.mpr h
  have b0 : 0 ≤ (1/2+ε)^K := by positivity
  have e1 : place a c p-a = p*(c-a) := by unfold place; ring
  have e2 : c-place a c p = (1-p)*(c-a) := by unfold place; ring
  have k {q : ℝ} (hq : q ≤ 1/2+ε) : ((1/2+ε)^K*(q*(c-a)))^3 ≤ ((1/2+ε)^(K+1)*(c-a))^3 := by
    refine Odd.pow_le_pow (by decide) |>.mpr ?_
    rw [pow_succ, mul_assoc]; gcongr
  have k1 := k (q := p) (by linarith [hp.2])
  have k2 := k (q := 1-p) (by linarith [hp.1])
  have p2 : (0:ℝ) ≤ 2^K := by positivity
  unfold deep
  rw [e1, e2, pow_succ 2]
  nlinarith [mul_le_mul_of_nonneg_left k1 p2, mul_le_mul_of_nonneg_left k2 p2]

theorem slim_deep (hw : Continuous w) (h0 : 0 ≤ ε) (h1 : ε < 1/2) (j K : ℕ) : ∀ {a c : ℝ}, a < c →
    slim ε w K a c - deep ε K (c-a) ≤ slim ε w (K+j) a c ∧ slim ε w (K+j) a c ≤ slim ε w K a c := by
  induction K with
  | zero =>
    intro a c h
    have k := slim_mem h0 h1 hw (0+j) h
    have e : slim ε w 0 a c = (c-a)^3/12 := rfl
    have e' : deep ε 0 (c-a) = (c-a)^3/12 := by unfold deep; ring
    rw [e, e']; exact ⟨by linarith [k.1], k.2⟩
  | succ K ih =>
    intro a c h
    have hk := (known_spec hw h h0 h1).1
    have hu := win_in h h1 hk
    have i1 := ih hu.1
    have i2 := ih hu.2
    have D := deep_kids h0 h hk K
    have D0 : 0 ≤ deep ε (K+1) (c-a) := by have := sub_pos.mpr h; unfold deep; positivity
    rw [show K+1+j = K+j+1 by omega, slim, slim]
    by_cases hz : noi w a c (knownFrac ε w a c)^2 < half (c-a) (knownFrac ε w a c)^2
    · simp only [ite_eq_left hz]; exact ⟨by linarith [i1.1, i2.1], by linarith [i1.2, i2.2]⟩
    · simp only [ite_eq_right hz]; exact ⟨by linarith, le_rfl⟩

theorem trim_deep (hw : Continuous w) (h0 : 0 ≤ ε) (h1 : ε < 1/2) (j K : ℕ) : ∀ {a c : ℝ}, a < c →
    trim ε w K a c - deep ε K (c-a) ≤ trim ε w (K+j) a c ∧ trim ε w (K+j) a c ≤ trim ε w K a c := by
  induction K with
  | zero =>
    intro a c h
    have k := trim_mem h0 h1 hw (0+j) h
    have e : trim ε w 0 a c = (c-a)^3/12 := rfl
    have e' : deep ε 0 (c-a) = (c-a)^3/12 := by unfold deep; ring
    rw [e, e']; exact ⟨by linarith [k.1], k.2⟩
  | succ K ih =>
    intro a c h
    have hk := (data_spec hw h h0 h1).1
    have hu := win_in h h1 hk
    have i1 := ih hu.1
    have i2 := ih hu.2
    have D := deep_kids h0 h hk K
    have D0 : 0 ≤ deep ε (K+1) (c-a) := by have := sub_pos.mpr h; unfold deep; positivity
    rw [show K+1+j = K+j+1 by omega, trim, trim]
    refine ⟨?_, min_le_min le_rfl (by linarith [i1.2, i2.2])⟩
    rw [← min_sub_sub_right]
    exact min_le_min (by linarith) (by linarith [i1.1, i2.1])

/-! ### No freedom -/

theorem win_zero {p : ℝ} (hp : p ∈ win 0) : p = 1/2 := le_antisymm (by linarith [hp.2]) (by linarith [hp.1])

theorem slim_zero (hw : Continuous w) (d : ℕ) : ∀ {a c : ℝ}, a < c →
    slim 0 w d a c = rest d (fun v => noiseAt w v halfCut a c) (c-a) := by
  induction d with
  | zero => intros; rfl
  | succ d ih =>
    intro a c h
    have e := win_zero (known_spec hw h le_rfl (by norm_num)).1
    have hp := place_mem h (p := 1/2) (by constructor <;> norm_num)
    have hm : place a c (1/2) = (a+c)/2 := by unfold place; ring
    have e1 : c - place a c (1/2) = (c-a)/2 := by rw [hm]; ring
    have e2 : place a c (1/2) - a = (c-a)/2 := by rw [hm]; ring
    have hh : half (c-a) (1/2)^2 = (c-a)^3/16 := by rw [half_sq h (by constructor <;> norm_num)]; ring
    rw [slim, rest, e, hh, ih hp.1, ih hp.2, e1, e2]
    change (if noi w a c (1/2)^2 < _ then _ else _) = if noi w a c (1/2)^2 < _ then
      rest d (fun v => noiseAt w v halfCut a (place a c (1/2))) _ + rest d (fun v => noiseAt w v halfCut (place a c (1/2)) c) _ + noi w a c (1/2)^2 else _
    by_cases hz : noi w a c (1/2)^2 < (c-a)^3/16
    · simp only [ite_eq_left hz]; ring
    · simp only [ite_eq_right hz]

theorem trim_zero (hw : Continuous w) (d : ℕ) : ∀ {a c : ℝ}, a < c →
    trim 0 w d a c = keep d (fun v => noiseAt w v halfCut a c) (c-a) := by
  induction d with
  | zero => intros; rfl
  | succ d ih =>
    intro a c h
    have e := win_zero (data_spec hw h le_rfl (by norm_num)).1
    have hp := place_mem h (p := 1/2) (by constructor <;> norm_num)
    have hm : place a c (1/2) = (a+c)/2 := by unfold place; ring
    have e1 : c - place a c (1/2) = (c-a)/2 := by rw [hm]; ring
    have e2 : place a c (1/2) - a = (c-a)/2 := by rw [hm]; ring
    rw [trim, keep, e, ih hp.1, ih hp.2, e1, e2]
    rfl

theorem mean_zero (hl : 0 < l) {f : Tree ℝ → ℝ} (hf : Measurable f) :
    ∫ W : Path, f (fun v => noiseAt W v halfCut 0 l) ∂wiener = ∫ Z, f Z ∂treeLaw nor := by
  have law := noise_law halfCut_in le_rfl hl
  have e : ∫ Z, f Z ∂treeLaw nor = ∫ Z, f Z ∂PricedTree.noise := rfl
  rw [e, ← law.map_eq]
  exact (integral_map law.measurable.aemeasurable hf.aestronglyMeasurable).symm

theorem slim_zero_mean (hl : 0 < l) (d : ℕ) : ∫ W : Path, slim 0 W d 0 l ∂wiener = restMean d l := by
  have e (W : Path) := slim_zero W.continuous d hl
  simp only [e, sub_zero]
  exact mean_zero hl (rest_meas d l)

theorem trim_zero_mean (hl : 0 < l) (d : ℕ) : ∫ W : Path, trim 0 W d 0 l ∂wiener = keepMean d l := by
  have e (W : Path) := trim_zero W.continuous d hl
  simp only [e, sub_zero]
  exact mean_zero hl (keep_meas d l)

/-! ### The final costs -/

/-- The mean cost on [0,l] of greedy splitting with known f, with cuts in the window. -/
def greedyCost (ε l : ℝ) : ℝ := ∫ W : Path, ⨅ d, grown ε W d 0 l ∂wiener

/-- The mean cost on [0,l] of the best pruning of the tree that is grown on the data, with cuts in the window. -/
def cartCost (ε l : ℝ) : ℝ := ∫ W : Path, ⨅ d, kept ε W d 0 l ∂wiener

/-- A family that falls, by at most D after round K, has its limit within D of round K. -/
theorem inf_near {f : ℕ → Path → ℝ} {D J : ℝ} (hm : ∀ d, Measurable (f d)) (h0 : ∀ d W, 0 ≤ f d W) (hK : ∫ W, f K W ∂wiener = J)
    (hi : Integrable (f K) wiener) (h : ∀ j W, f K W - D ≤ f (K+j) W) (anti : ∀ W, Antitone fun d => f d W) :
    Integrable (fun W => ⨅ d, f d W) wiener ∧ J - D ≤ ∫ W, ⨅ d, f d W ∂wiener ∧ ∫ W, ⨅ d, f d W ∂wiener ≤ J := by
  have bd W : BddBelow (range fun d => f d W) := ⟨0, by rintro _ ⟨d, rfl⟩; exact h0 d W⟩
  have up W : ⨅ d, f d W ≤ f K W := ciInf_le (bd W) K
  have lo W : f K W - D ≤ ⨅ d, f d W := le_ciInf fun d => by
    rcases le_total K d with hd | hd
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hd; exact h j W
    · exact (h 0 W).trans (anti W hd)
  have i : Integrable (fun W => ⨅ d, f d W) wiener := hi.mono' (Measurable.iInf hm).aestronglyMeasurable (ae_of_all _ fun W => by
    rw [Real.norm_of_nonneg (le_ciInf fun d => h0 d W)]; exact up W)
  refine ⟨i, ?_, hK ▸ integral_mono i hi up⟩
  have := integral_mono (hi.sub (integrable_const D)) i lo
  have e := integral_sub hi (integrable_const D)
  rw [integral_const, probReal_univ, one_smul, hK] at e
  simp only [Pi.sub_apply] at this
  rwa [e] at this

section
variable (h0 : 0 ≤ ε) (h1 : ε < 1/2) (hl : 0 < l)
include h0 h1 hl

theorem greedy_near (K : ℕ) : Integrable (fun W : Path => ⨅ d, grown ε W d 0 l) wiener ∧
    1 + ∫ W : Path, slim ε W K 0 l ∂wiener - deep ε K l ≤ greedyCost ε l ∧ greedyCost ε l ≤ 1 + ∫ W : Path, slim ε W K 0 l ∂wiener := by
  have I := inc_sq le_rfl hl
  have ms d : Measurable fun W : Path => slim ε W d 0 l := slim_meas h0 h1 d (W := fun W : Path => W) measurable_id measurable_const measurable_const fun _ => hl
  have e d (W : Path) : grown ε W d 0 l = (W l - W 0)^2/(l-0) + slim ε W d 0 l := grown_eq W.continuous h0 h1 d hl
  have is : Integrable (fun W : Path => slim ε W K 0 l) wiener := bdd_int (ms K) fun W => slim_mem h0 h1 W.continuous K hl
  have dp j (W : Path) := slim_deep W.continuous h0 h1 j K hl
  rw [sub_zero] at dp
  refine inf_near (K := K) (f := fun d W => grown ε W d 0 l) (fun d => ?_) (fun d W => ?_) ?_ ?_ (fun j W => ?_) fun W => ?_
  · simp only [e]; have := ms d; fun_prop
  · rw [e]; have := (slim_mem h0 h1 W.continuous d hl).1; rw [sub_zero]; positivity
  · simp only [e]; rw [integral_add I.1 is, I.2]
  · simp only [e]; exact I.1.add is
  · rw [e, e]; linarith [(dp j W).1]
  · refine antitone_nat_of_succ_le fun d => ?_
    rw [e, e]; linarith [(slim_deep W.continuous h0 h1 1 d hl).2]

theorem cart_near (K : ℕ) : Integrable (fun W : Path => ⨅ d, kept ε W d 0 l) wiener ∧
    1 + ∫ W : Path, trim ε W K 0 l ∂wiener - deep ε K l ≤ cartCost ε l ∧ cartCost ε l ≤ 1 + ∫ W : Path, trim ε W K 0 l ∂wiener := by
  have I := inc_sq le_rfl hl
  have ms d : Measurable fun W : Path => trim ε W d 0 l := trim_meas h0 h1 d (W := fun W : Path => W) measurable_id measurable_const measurable_const fun _ => hl
  have e d (W : Path) : kept ε W d 0 l = (W l - W 0)^2/(l-0) + trim ε W d 0 l := kept_eq W.continuous h0 h1 d hl
  have is : Integrable (fun W : Path => trim ε W K 0 l) wiener := bdd_int (ms K) fun W => trim_mem h0 h1 W.continuous K hl
  have dp j (W : Path) := trim_deep W.continuous h0 h1 j K hl
  rw [sub_zero] at dp
  refine inf_near (K := K) (f := fun d W => kept ε W d 0 l) (fun d => ?_) (fun d W => ?_) ?_ ?_ (fun j W => ?_) fun W => ?_
  · simp only [e]; have := ms d; fun_prop
  · rw [e]; have := (trim_mem h0 h1 W.continuous d hl).1; rw [sub_zero]; positivity
  · simp only [e]; rw [integral_add I.1 is, I.2]
  · simp only [e]; exact I.1.add is
  · rw [e, e]; linarith [(dp j W).1]
  · refine antitone_nat_of_succ_le fun d => ?_
    rw [e, e]; linarith [(trim_deep W.continuous h0 h1 1 d hl).2]

end

end OracleCount.RandomCuts.WindowCuts
