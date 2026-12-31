import RmgGap.Bins

/-! # Few short bins

A fit with k bins of which m are short has the bias of a fit with k-m bins. For k up to the best
count this costs more than the m short bins can gain. So the gap is small on every good sample
unless the gain is far below that of the best grid. -/

open MeasureTheory Set Real Filter
open scoped Topology
noncomputable section
namespace OracleCount.RmgGap
open HistogramAIC.LikelihoodPilot HistogramAIC.LikelihoodPilot.Search
  HistogramAIC.LikelihoodPilot.Search.Mean HistogramAIC.LikelihoodPilot.Search.Mean.Grid
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Rate
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad.Growth
  HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short

/-- The bias saved by a further bin is at least the price x of a bin while x k³ ≤ 2N. -/
theorem trade {k m N x q S : ℝ} (hm : 0 ≤ m) (hmk : m < k) (hx : 0 ≤ x)
    (hk : x*k^3 ≤ 2*N) (hq0 : 0 ≤ q) (hq : q ≤ 1/2) (hS : (1-q)*N ≤ (k-m)^2*S) :
    m*x - S ≤ q*(k*x + N/k^2) - N/k^2 - 3/4*(x*m^2/k) := by
  have hk0 : 0 < k := hm.trans_lt hmk
  have hv : 0 < k-m := sub_pos.mpr hmk
  have hN : 0 ≤ N := by have := mul_nonneg hx (pow_nonneg hk0.le 3); linarith
  have h1 : N/k^2 + m*(2*N/k^3) + 3*N*m^2/k^4 ≤ N/(k-m)^2 := by
    rw [le_div_iff₀ (by positivity)]
    have e : (N/k^2 + m*(2*N/k^3) + 3*N*m^2/k^4)*(k-m)^2 =
        N*((k-m)^2*(k^2+2*m*k+3*m^2))/k^4 := by field_simp
    rw [e, div_le_iff₀ (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ hN
    have : k^4 - (k-m)^2*(k^2+2*m*k+3*m^2) = 4*(k-m)*m^3 + m^4 := by ring
    have : 0 ≤ 4*(k-m)*m^3 + m^4 := by positivity
    linarith
  have h2 : x ≤ 2*N/k^3 := by rwa [le_div_iff₀ (by positivity)]
  have h3 : 3/2*(x*m^2/k) ≤ 3*N*m^2/k^4 := by
    have := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 3/2*(m^2/k) by positivity)
    calc _ = x*(3/2*(m^2/k)) := by ring
      _ ≤ _ := this
      _ = _ := by field_simp
  have h4 : (1-q)*(N/(k-m)^2) ≤ S := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
  have h5 := mul_le_mul_of_nonneg_left h2 hm
  have h6 : 0 ≤ x*m^2/k := by positivity
  have h7 := mul_le_mul_of_nonneg_left (show N/k^2 + m*x + 3/2*(x*m^2/k) ≤ N/(k-m)^2 by linarith)
    (show 0 ≤ 1-q by linarith)
  have h8 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmk.le hx) hq0
  have h9 := mul_le_mul_of_nonneg_right hq h6
  linarith

variable {n k : ℕ} {W : ℝ} {X : Sample n} [NeZero n]

/-- The relative error of the bias bound. -/
def slack (n k : ℕ) (W : ℝ) := 24*((k+1:ℕ)*longWidth n) + Strip.radius n W^2

/-- The bias of a fit is at least that of its long bins. -/
theorem fit_bias (g : Calm n X) (hs : Sizes n) (hv : Valid (mle n k X) X)
    (hc : ∀ i, cap X (pathCap n W) (left (mle n k X) X i) (right (mle n k X) X i))
    (hq : slack n k W ≤ 1/2) :
    let L := left (mle n k X) X
    let R := right (mle n k X) X
    ((shorts n L R).card:ℝ) < (k+1:ℕ) ∧ (1-slack n k W)*biasConst ≤
      ((k+1:ℕ)-((shorts n L R).card:ℝ))^2*∑ i, cell (L i) (R i) := by
  classical
  intro L R
  have w := g.window hs
  have hn := hs.pos
  have E := Trade.edges hv
  have e : ∀ i, Bin X (L i) (R i) := fun i => ⟨(E i).width, (E i).occ⟩
  have ok : Ok L R := ⟨by simp [L, left], by simp [R, right], fun i => by simp [L, R, left, right],
    fun i => (E i).lo, fun i => (e i).lt.le, fun i => (E i).hi⟩
  have rad : ∀ i, R i - L i ≤ Strip.radius n W := fun i =>
    w.length (ok.lo i) (ok.hi i) (e i).lt.le (hc i)
  have rad0 : 0 ≤ Strip.radius n W := (sub_nonneg.mpr (e 0).lt.le).trans (rad 0)
  set s := shorts n L R with hs'
  have lw0 : 0 ≤ longWidth n := by
    have h1 : 0 < log n := log_pos hs.sample
    unfold longWidth Pair.cell scale root factor; positivity
  have he : ∑ i ∈ sᶜᶜ, (R i - L i) ≤ (k+1:ℕ)*(4*longWidth n) := by
    rw [compl_compl]
    refine (Finset.sum_le_card_nsmul _ _ (4*longWidth n) fun i hi => ?_).trans ?_
    · have h1 := (Finset.mem_filter.mp hi).2
      have h2 := (mass_half (e i) (ok.lo i) (ok.hi i)).1
      exact le_of_mul_le_mul_left (by linarith) hn
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact_mod_cast (Finset.card_le_univ s).trans_eq (Fintype.card_fin _)
  have hP := share_bounds.1
  unfold slack at hq ⊢
  set z := (k+1:ℕ)*longWidth n with hz
  have hz0 : 0 ≤ z := by positivity
  have hr2 := sq_nonneg (Strip.radius n W)
  have main := bias_lower ok sᶜ (fun i _ => rad i) he rad0 (by
    have : (k+1:ℕ)*(4*longWidth n) = 4*z := by rw [hz]; ring
    rw [this]; linarith)
  have e4 : ((k+1:ℕ):ℝ)*(4*longWidth n) = 4*z := by rw [hz]; ring
  rw [e4] at main
  have cc : ((sᶜ.card:ℕ):ℝ) = (k+1:ℕ) - (s.card:ℝ) := by
    have := Finset.card_add_card_compl s
    rw [Fintype.card_fin] at this
    have : (s.card:ℝ) + (sᶜ.card:ℕ) = (k+1:ℕ) := by exact_mod_cast this
    linarith
  have pos1 : 0 < share 0 1 - 2*(4*z) := by linarith
  refine ⟨?_, ?_⟩
  · have : 0 < sᶜ.card := by
      by_contra h
      have h0 : sᶜ.card = 0 := by omega
      rw [h0] at main
      have := pow_pos pos1 3
      norm_num at main
      linarith
    have : (0:ℝ) < (sᶜ.card:ℕ) := by exact_mod_cast this
    rw [cc] at this
    linarith
  rw [← cc]
  have sub : ∑ i ∈ sᶜ, cell (L i) (R i) ≤ ∑ i, cell (L i) (R i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
      cell_nonneg (ok.lo i) (ok.ord i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left sub (sq_nonneg _))
  set T := ∑ i ∈ sᶜ, cell (L i) (R i)
  set r := Strip.radius n W^2
  have h1 : (1-24*z)*share 0 1^3 ≤ (share 0 1 - 2*(4*z))^3 := by
    have h2 : share 0 1*(1-8*z) ≤ share 0 1 - 2*(4*z) := by nlinarith
    have h3 := pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) h2 3
    have h4 : 1-24*z ≤ (1-8*z)^3 := by
      have a : 0 ≤ 1-8*z := by linarith
      have b := mul_nonneg (mul_nonneg hz0 hz0) a
      nlinarith [mul_nonneg hz0 hz0]
    calc _ ≤ (1-8*z)^3*share 0 1^3 := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = (share 0 1*(1-8*z))^3 := by ring
      _ ≤ _ := h3
  have h5 := h1.trans main
  have hC : 0 ≤ (sᶜ.card:ℝ)^2*T := mul_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun i _ => cell_nonneg (ok.lo i) (ok.ord i))
  have h6 : (1-(24*z+r))*share 0 1^3*(1+r) ≤ (1-24*z)*share 0 1^3 := by
    have : 0 < share 0 1^3 := by positivity
    have h7 : (1-(24*z+r))*(1+r) ≤ 1-24*z := by nlinarith [mul_nonneg hz0 hr2, mul_nonneg hr2 hr2]
    nlinarith
  unfold biasConst
  have h8 : (1-(24*z+r))*share 0 1^3*(1+r) ≤ 24*((sᶜ.card:ℝ)^2*T)*(1+r) := by
    calc _ ≤ _ := h6
      _ ≤ _ := h5
      _ = _ := by ring
  have h9 := le_of_mul_le_mul_right h8 (show 0 < 1+r by positivity)
  linarith

/-- The error of the comparison for a fit with k+1 bins. -/
def rest (n k : ℕ) (W : ℝ) := (k+1:ℕ)*(quiet n + 160*log (log n)) + (4*few n+2)*crude n W +
  slack n k W*((k+1:ℕ)*Pair.center n + n*biasConst/((k+1:ℕ):ℝ)^2)

/-- On a good sample the gap is small unless the gain is small. -/
theorem good_trade (g : Good n W X) (t : Tame n W) (hv : Valid (mle n k X) X)
    (hc : ∀ i, cap X (pathCap n W) (left (mle n k X) X i) (right (mle n k X) X i))
    (hq : slack n k W ≤ 1/2)
    (hk : Pair.center n*((k+1:ℕ):ℝ)^3 ≤ 2*(n*biasConst)) {e : ℝ} (he : 0 < e) :
    let u := loud n^2/(3*e*Pair.center n)
    gap k X + u*(train k X + n*biasConst/((k+1:ℕ):ℝ)^2) ≤ (k+1:ℕ)*e + (1+u)*rest n k W := by
  intro u
  have hs := t.fine.base
  have hL := hs.logLarge
  have hx : 0 < Pair.center n := by unfold Pair.center; linarith
  have hu : 0 ≤ u := by positivity
  have w := g.window hs
  have rad0 : 0 ≤ Strip.radius n W := by
    have E := Trade.edges hv 0
    exact (sub_nonneg.mpr E.lt.le).trans (w.length E.lo E.hi E.lt.le (hc 0))
  obtain ⟨h1, h2⟩ := fit_bounds g t hv hc
  obtain ⟨h3, h4⟩ := fit_bias g.toCalm hs hv hc hq
  set m := ((shorts n (left (mle n k X) X) (right (mle n k X) X)).card:ℝ)
  set S := ∑ i, cell (left (mle n k X) X i) (right (mle n k X) X i)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hn := hs.pos
  have lw0 : 0 ≤ longWidth n := by
    have h1 : 0 < log n := log_pos hs.sample
    unfold longWidth Pair.cell scale root factor; positivity
  have sl0 : 0 ≤ slack n k W := by unfold slack; positivity
  have h5 := trade (S := n*S) hm h3 hx.le hk sl0 hq (by
    have := mul_le_mul_of_nonneg_left h4 hn.le
    linarith)
  have ll : 0 ≤ log (log n) := log_nonneg (by linarith)
  have h6 : m*spike n ≤ m*Pair.center n + (k+1:ℕ)*(160*log (log n)) := by
    unfold spike
    have := mul_le_mul_of_nonneg_right h3.le (show 0 ≤ 160*log (log n) by positivity)
    linarith
  have hB := biasConst_bounds.1
  have cr := crude_ge hs rad0
  have few0 : 0 ≤ few n := by
    have h1 : 0 < log n := by linarith
    unfold few scale root factor; positivity
  have r1 : (k+1:ℕ)*quiet n + (4*few n+2)*crude n W ≤ rest n k W := by
    have a : 0 ≤ slack n k W*((k+1:ℕ)*Pair.center n + n*biasConst/((k+1:ℕ):ℝ)^2) := by positivity
    have b : 0 ≤ ((k+1:ℕ):ℝ)*(160*log (log n)) := by positivity
    unfold rest; linarith
  have r2 : train k X + n*biasConst/((k+1:ℕ):ℝ)^2 ≤
      rest n k W - 3/4*(Pair.center n*m^2/(k+1:ℕ)) := by
    unfold rest
    change train k X ≤ _ - n*S at h1
    linarith
  have r3 := mul_le_mul_of_nonneg_left r2 hu
  have hk0 : (0:ℝ) < (k+1:ℕ) := by positivity
  have r4 : m*loud n ≤ u*(3/4*(Pair.center n*m^2/(k+1:ℕ))) + (k+1:ℕ)*e := by
    have e1 : u*(3/4*(Pair.center n*m^2/(k+1:ℕ))) = (loud n*m)^2/(4*((k+1:ℕ)*e)) := by
      simp only [u]; field_simp
    have hd : 0 < (k+1:ℕ)*e := by positivity
    rw [e1, ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (m*loud n - 2*((k+1:ℕ)*e))]
  have : gap k X ≤ m*loud n + rest n k W := by linarith
  linarith

end OracleCount.RmgGap
