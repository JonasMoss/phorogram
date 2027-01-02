import MiddleCut.Peak
import MiddleCut.Blocks
import RandomCuts.Cart
import Penalised.Homogeneous
import Penalised.FastWienerClock

/-! # One CART cut in the middle half of each block, in the local model

The local model has slope one, and a bin (a,c) costs (c-a)³/12 + (W c - W a)²/(c-a). Its best equal bins
have width ∛6 and cost 3 per two bins. Take blocks of length L = 2∛6. CART cuts every block at
the largest gain in the data, among all cuts that leave a quarter of the block on both sides. Then every
pruning, with neighbouring blocks joined or not, costs more than 3.001 per block on average
(`local_blocks`). The proof on paper is in oracle/notes/cart-blocks.md. -/

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace MiddleCut
open OracleCount
open OracleCount.Penalised.Local (Path wiener wiener_brownian)
open OracleCount.Cart
open OracleCount.RandomCuts (seen bump arch dev after after_eq seen_dev bump_dev place)

/-- The signed score of a cut at the fraction p. -/
def scoreAt (V : Path) (p : ℝ) : ℝ := √3*scale p + twice p V / scale p

theorem scale_sq {p : ℝ} (hp : p ∈ Icc (1/4:ℝ) (3/4)) : scale p^2 = 4*p*(1-p) :=
  Real.sq_sqrt (mul_nonneg (by linarith [hp.1]) (by linarith [hp.2]))

/-- The noise of the best cut pays the toll. -/
theorem toll_noise {S z s : ℝ} (hs : s ≤ 1) (h : S ≤ √3*s + |z|) : toll S ≤ z^2 := by
  refine (min_le_right _ _).trans ?_
  rw [← sq_abs z]
  have h3 : √3*s ≤ √3 := mul_le_of_le_one_right (Real.sqrt_nonneg _) hs
  have : max 0 (S-√3) ≤ |z| := max_le (abs_nonneg _) (by linarith)
  gcongr

/-- The Brownian path of a block that starts at a, turned so that noise adds to the slope. -/
def turned (a L : ℝ) (W : Path) : Path := Penalised.flip (Penalised.Extreme.Fast.WienerClock.look a L W)

theorem turned_law {a L : ℝ} (ha : 0 ≤ a) (hL : 0 < L) : MeasurePreserving (turned a L) wiener wiener :=
  Penalised.flip_law.comp (Penalised.Extreme.Fast.WienerClock.law ha hL)

theorem turned_eq {a L p : ℝ} (hp : 0 ≤ p) (W : Path) : turned a L W p = -((W (a+L*p) - W a)/√L) := by
  change -(((W (a+L*max (max p 0) 0) - W a)/√L) - ((W (a+L*max 0 0) - W a)/√L)) = _
  rw [max_eq_left hp, max_eq_left hp]; simp

/-- What block (a,a+L) has to pay under every pruning. -/
def due (n : ℕ) (V : Path) : ℝ := min 12 (V 1^2) + 1 + toll (top n fun i => scoreAt V (spot i))

theorem due_meas (n : ℕ) : Measurable (due n) := by
  have h1 : Measurable fun V : Path => V 1 := ContinuousMap.measurable_eval _
  have h2 := toll_cont.measurable.comp (top_meas n score_meas)
  exact ((measurable_const.min (h1.pow_const 2)).add_const 1).add h2

theorem due_mem (n : ℕ) (V : Path) : due n V ∈ Icc (0:ℝ) 16 := by
  have h := toll_mem (top n fun i => scoreAt V (spot i))
  have h1 : 0 ≤ min 12 (V 1^2) := le_min (by norm_num) (sq_nonneg _)
  have h2 := min_le_left 12 (V 1^2)
  unfold due
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem due_int (n : ℕ) : Integrable (due n) wiener := (integrable_const (16:ℝ)).mono' (due_meas n).aestronglyMeasurable
  (ae_of_all _ fun V => by rw [Real.norm_of_nonneg (due_mem n V).1]; exact (due_mem n V).2)

/-- A block has to pay more than 3.001 on average. -/
theorem due_mean : ∃ n, 3.001 < ∫ V, due n V ∂wiener := by
  obtain ⟨n, hn⟩ := peak_mean
  refine ⟨n, ?_⟩
  have h1 : Integrable (fun V => toll (top n (score V))) wiener := toll_int (top_meas n score_meas)
  have law : HasLaw (fun V : Path => V 1) (gaussianReal 0 1) wiener := by
    simpa using wiener_brownian.toIsPreBrownianReal.hasLaw_eval 1
  have h2 : ∫ V : Path, min 12 (V 1^2) ∂wiener = ∫ x : ℝ, min 12 (x^2) ∂gaussianReal 0 1 :=
    law.integral_comp (f := fun x : ℝ => min 12 (x^2)) (by fun_prop)
  have h3 : Integrable (fun V : Path => min 12 (V 1^2)) wiener := by
    refine (integrable_const (12:ℝ)).mono' ((measurable_const.min
      ((ContinuousMap.measurable_eval (1:ℝ)).pow_const 2)).aestronglyMeasurable) (ae_of_all _ fun V => ?_)
    rw [Real.norm_of_nonneg (le_min (by norm_num) (sq_nonneg _))]; exact min_le_left _ _
  have e : ∫ V, due n V ∂wiener = ∫ V : Path, min 12 (V 1^2) ∂wiener + 1 + ∫ V, toll (top n (score V)) ∂wiener := by
    have h4 : Integrable (fun V : Path => min 12 (V 1^2) + 1) wiener := h3.add (integrable_const (1:ℝ))
    change ∫ V : Path, (min 12 (V 1^2) + 1) + toll (top n (score V)) ∂wiener = _
    rw [integral_add h4 h1, integral_add h3 (integrable_const _)]; simp
  rw [e, h2]
  linarith [clipped]

variable {L a p : ℝ}

/-- The gain in the data is the squared score. -/
theorem seen_score (hL : 0 < L) (h48 : L^3 = 48) (hp : p ∈ Icc (1/4:ℝ) (3/4)) (W : Path) :
    seen W a (a+L) (a+L*p) = scoreAt (turned a L W) p^2 := by
  have p0 : 0 < p := by linarith [hp.1]
  have q0 : 0 < 1-p := by linarith [hp.2]
  have hs := scale_sq hp
  have s0 : 0 < scale p := by linarith [(scale_bounds hp.1 hp.2).1]
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hl := Real.sq_sqrt hL.le
  have l0 : 0 < √L := Real.sqrt_pos.mpr hL
  have hr : √L^3 = 4*√3 := by
    have h1 : (√L^3)^2 = (4*√3)^2 := by rw [← pow_mul, mul_comm 3 2, pow_mul, hl, h48, mul_pow, h3]; norm_num
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp h1
  rw [seen_dev (by nlinarith) (by nlinarith), scoreAt, twice, turned_eq p0.le, turned_eq zero_le_one]
  have ea : arch a (a+L) (a+L*p) = L*scale p^2/4 := by
    unfold arch; rw [hs, add_sub_cancel_left, add_sub_cancel_left]; field_simp; ring
  have ed : dev W a (a+L) (a+L*p) = W (a+L*p) - W a - (W (a+L) - W a)*p := by
    unfold dev; rw [add_sub_cancel_left, add_sub_cancel_left]; field_simp
  rw [ea, ed, mul_one, add_sub_cancel_left]
  set δ := W (a+L*p) - W a - (W (a+L) - W a)*p with hδ
  have e2 : 2*(-((W (a+L*p) - W a)/√L) - p*-((W (a+L) - W a)/√L)) = -(2*δ/√L) := by rw [hδ]; field_simp; ring
  rw [e2]
  have e3 : √3*scale p + -(2*δ/√L)/scale p = -(2/(√L*scale p))*(δ - √L^3*√L*scale p^2/8) := by
    rw [hr]; field_simp; ring
  rw [e3, mul_pow, neg_sq, div_pow, mul_pow, hl, show √L^3*√L = L^2 by rw [← pow_succ, show 3+1 = 2*2 by norm_num, pow_mul, hl]]
  field_simp; ring

theorem block_stop (hL : 0 < L) (h48 : L^3 = 48) (W : Path) (n : ℕ) :
    due n (turned a L W) ≤ RandomCuts.cost W a (a+L) := by
  have h := (toll_mem (top n fun i => scoreAt (turned a L W) (spot i))).2
  have e : turned a L W 1^2 = (W (a+L) - W a)^2/L := by
    rw [turned_eq zero_le_one, mul_one, neg_sq, div_pow, Real.sq_sqrt hL.le]
  unfold due RandomCuts.cost
  rw [add_sub_cancel_left, h48, ← e]
  linarith [min_le_right 12 (turned a L W 1^2)]

/-- The cut with the largest gain in the data leaves the block at least this cost. -/
theorem block_cut (hL : 0 < L) (h48 : L^3 = 48) (hp : p ∈ Icc (1/4:ℝ) (3/4)) (W : Path) (n : ℕ)
    (best : ∀ r ∈ Icc (1/4:ℝ) (3/4), seen W a (a+L) (a+L*r) ≤ seen W a (a+L) (a+L*p)) :
    due n (turned a L W) ≤ after W a (a+L) (a+L*p) := by
  have p0 : 0 < p := by linarith [hp.1]
  have q0 : 0 < 1-p := by linarith [hp.2]
  obtain ⟨s1, s2⟩ := scale_bounds hp.1 hp.2
  have s0 : 0 < scale p := by linarith
  set V := turned a L W
  have h1 : top n (fun i => scoreAt V (spot i)) ≤ |scoreAt V p| := top_le fun i _ => by
    have := best _ (spot_mem i)
    rw [seen_score hL h48 (spot_mem i), seen_score hL h48 hp] at this
    exact (le_abs_self _).trans (sq_le_sq.mp this)
  have h2 : |scoreAt V p| ≤ √3*scale p + |twice p V/scale p| := by
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) s0.le)]
  have h3 := toll_noise s2 (h1.trans h2)
  have hb : bump W a (a+L) (a+L*p) = (twice p V/scale p)^2 := by
    rw [bump_dev (by nlinarith) (by nlinarith), div_pow, twice]
    simp only [V]
    rw [turned_eq p0.le, turned_eq zero_le_one, scale_sq hp]
    have hl := Real.sq_sqrt hL.le
    have l0 : 0 < √L := Real.sqrt_pos.mpr hL
    have ea : arch a (a+L) (a+L*p) = L*(p*(1-p)) := by unfold arch; rw [add_sub_cancel_left, add_sub_cancel_left]; field_simp; ring
    have ed : dev W a (a+L) (a+L*p) = W (a+L*p) - W a - (W (a+L) - W a)*p := by
      unfold dev; rw [add_sub_cancel_left, add_sub_cancel_left]; field_simp
    rw [ea, ed, mul_one]
    set δ := W (a+L*p) - W a - (W (a+L) - W a)*p with hδ
    have e2 : 2*(-((W (a+L*p) - W a)/√L) - p*-((W (a+L) - W a)/√L)) = -(2*δ/√L) := by rw [hδ]; field_simp; ring
    rw [e2, neg_sq, div_pow, hl]
    field_simp; ring
  have e : V 1^2 = (W (a+L) - W a)^2/L := by
    rw [turned_eq zero_le_one, mul_one, neg_sq, div_pow, Real.sq_sqrt hL.le]
  have h4 := after_eq (w := W) (a := a) (c := a+L) (p := p)
  rw [show RandomCuts.place a (a+L) p = a+L*p by unfold RandomCuts.place; ring] at h4
  rw [h4, hb, add_sub_cancel_left, h48]
  unfold due RandomCuts.cost
  rw [add_sub_cancel_left, h48, ← e]
  nlinarith [min_le_right 12 (V 1^2), sq_nonneg (p-1/2)]

/-- **One CART cut per block loses to equal bins, however the tree is pruned.** Let L³ = 48, so that two
equal bins per block cost 3 on average, the least possible. In every block let the cut c i have the
largest gain in the data among the cuts that leave a quarter of the block on both sides. Any rule may
break ties. There is one random variable B with mean at least 3.001 k that is below the true cost of every
pruning of k blocks. -/
theorem local_blocks (hL : 0 < L) (h48 : L^3 = 48) (k : ℕ) : ∃ B : Path → ℝ, Integrable B wiener ∧
    3.001*k ≤ ∫ W, B W ∂wiener ∧ ∀ (W : Path) (c : ℕ → ℝ),
      (∀ i < k, c i ∈ Icc (i*L+L/4) (i*L+3*L/4) ∧
        ∀ u ∈ Icc (i*L+L/4) (i*L+3*L/4), seen W (i*L) (i*L+L) u ≤ seen W (i*L) (i*L+L) (c i)) →
      ∀ P, Pruned (fun i => i*L) c 0 k P → B W ≤ ∑ e ∈ P, RandomCuts.cost W e.1 e.2 := by
  obtain ⟨n, hn⟩ := due_mean
  have mp (i : ℕ) : MeasurePreserving (turned (i*L) L) wiener wiener := turned_law (by positivity) hL
  have ii (i : ℕ) : Integrable (fun W => due n (turned (i*L) L W)) wiener := (mp i).integrable_comp_of_integrable (due_int n)
  refine ⟨fun W => ∑ i ∈ Finset.Ico 0 k, due n (turned (i*L) L W), integrable_finsetSum _ fun i _ => ii i, ?_, ?_⟩
  · rw [integral_finsetSum _ fun i _ => ii i]
    have (i : ℕ) : 3.001 ≤ ∫ W, due n (turned (i*L) L W) ∂wiener := by
      rw [Penalised.Extreme.Fast.WienerClock.avg (mp i) (due_int n)]; exact hn.le
    calc 3.001*(k:ℝ) = ∑ _i ∈ Finset.Ico 0 k, (3.001:ℝ) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ => this i
  · intro W c hc P hP
    have next (i : ℕ) : ((i+1:ℕ):ℝ)*L = i*L+L := by push_cast; ring
    refine hP.charge (b := fun i => i*L) (K := RandomCuts.cost W) (k := k) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
      (fun i j hij hj => ?_) le_rfl
    · obtain ⟨⟨h1, h2⟩, _⟩ := hc i hi
      simp only [next]; constructor <;> linarith
    · simp only [next]; exact block_stop hL h48 W n
    · obtain ⟨⟨h1, h2⟩, h3⟩ := hc i hi
      simp only [next]
      have e : c i = i*L + L*((c i - i*L)/L) := by field_simp; ring
      have hp : (c i - i*L)/L ∈ Icc (1/4:ℝ) (3/4) := by
        constructor
        · rw [le_div_iff₀ hL]; linarith
        · rw [div_le_iff₀ hL]; linarith
      have := block_cut (a := i*L) hL h48 hp W n fun r hr => by
        rw [← e]
        exact h3 _ ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
      rwa [← e] at this
    · have hm : (2:ℝ) ≤ (j:ℝ)-i := by
        have : ((i+2:ℕ):ℝ) ≤ j := by exact_mod_cast hij
        push_cast at this; linarith
      calc ∑ l ∈ Finset.Ico i j, due n (turned (l*L) L W) ≤ ∑ _l ∈ Finset.Ico i j, (16:ℝ) :=
            Finset.sum_le_sum fun l _ => (due_mem n _).2
        _ = 16*((j:ℝ)-i) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub (by omega)]; ring
        _ ≤ 4*((j:ℝ)-i)^3 := by nlinarith [mul_nonneg (show 0 ≤ (j:ℝ)-i by linarith) (show 0 ≤ ((j:ℝ)-i)^2-4 by nlinarith)]
        _ = (j*L-i*L)^3/12 := by rw [← sub_mul, mul_pow, h48]; ring
        _ ≤ _ := le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by rw [← sub_mul]; exact mul_nonneg (by linarith) hL.le))

end MiddleCut
