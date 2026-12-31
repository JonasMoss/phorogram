import Greedy.GrownMatchSum
import Greedy.GrownRows
import Greedy.GrownTinyOrder

/-!
# The order of the loss without a floor

`no_floor_up` is the upper bound that matches `real_no_floor_risk`, for least widths from
(log n)^3/n on. `no_floor_order` joins the two: the second row of Theorem 3 of
oracle/entries/fitted-trees.md.

Idea of the upper bound. Stop the tree just before the first very uneven cut, or at a bin of length
about (log log M)^(1/3) n^(-1/3). A bin that stops early has a large noise jump close to one end.
Cover [0,1] by cells of the least width. Such an end is either a peak of the noise with a jump next to
it, or lies in a cell with a jump on a large scale. Both are rare enough to add up over all cells.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace GrownTree
open GreedyStuck OracleCount OracleCount.Penalised GrownNoise

variable {f : ℝ → ℝ}

/-- The upper bound, with r = n^(1/3), M = 1/(r w) and l = log M. -/
theorem match_up (hf : SmoothDensity f) (h : ∀ x ∈ Icc (0:ℝ) 1, derivWithin f (Icc 0 1) x ≠ 0) :
    ∃ (Q l₀ : ℝ) (N : ℕ), 0 ≤ Q ∧ ∀ n : ℕ, N ≤ n → ∀ r M l w : ℝ, 0 < r → r^3 = n →
      M = Real.exp l → w*(r*M) = 1 → l₀ ≤ l → Real.log n^3 ≤ n*w →
      ∀ s : ∀ X : List ℝ, Cut X → Cut X → ℝ, (∀ X, s X = lsScore ∨ s X = logScore) →
        RiskLe f n (Q*Real.log l^(2/3:ℝ)/r^2) fun X => BestCart f (s X) (realRule w) := by
  obtain ⟨b, B, K, hS⟩ := hf.shape
  obtain ⟨κ, hκ⟩ := steep_slopeOn hf.smooth h
  obtain ⟨a, β, Λ, A, w₀, ha, hβ, hβ1, hΛ, hA, hw₀, main⟩ := scales_risk hf.h1 hS hκ.ext
  obtain ⟨D₁, N₁, hD₁, P1⟩ := rough_prob
  obtain ⟨D₂, N₂, hD₂, P2⟩ := rough_peak_prob
  have hb := hS.pos
  have hB := hS.one_le
  obtain ⟨α, hα⟩ : ∃ α, α = 5120*(B+6)^2/a := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1536*(B+6)^2/a := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; positivity
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  obtain ⟨l₀, L₀, hl₀, hL₀, H⟩ := sizes hb hB ha hβ hΛ hα0 hδ0 (lt_max_of_lt_left hD₁ : 0 < max D₁ D₂)
    hw₀ (by rw [hα]; field_simp) (by rw [hδ]; field_simp)
  have hlogn : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp (hlogn.eventually_ge_atTop L₀)
  refine ⟨2*K^2*(α^(2/3:ℝ) + (2*(160010240*δ+32) + ((6*B+6)/b+3)*δ + 2/β)) + 2*A/β,
    max l₀ (Real.exp (1/α)), max (max N₁ N₂) (max N₃ 2), by positivity,
    fun n hn r M l w hr hrn hM hw hl hnw s hs => ?_⟩
  simp only [max_le_iff] at hn hl
  obtain ⟨⟨hn1, hn2⟩, hn3, hn4⟩ := hn
  obtain ⟨u, J, J', m, z, y⟩ := H n r M l w (by omega) hr hrn hM hw hl.1 (hN₃ n hn3) hnw
  have l3 : 3 ≤ l := hl₀.trans hl.1
  have hl0 : 0 < l := by linarith
  have hlog : 1 ≤ Real.log l := by
    rw [Real.le_log_iff_exp_le hl0]; linarith [Real.exp_one_lt_three]
  have hαl : 1 ≤ α*Real.log l := by
    have := (Real.le_log_iff_exp_le hl0).mpr hl.2
    rwa [div_le_iff₀' hα0] at this
  have hL0 : 0 ≤ Real.log (n:ℝ) := by linarith [hN₃ n hn3]
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨-, g2, g3⟩ := cube_rt (show 0 ≤ α*Real.log l by linarith)
  obtain ⟨G1, -, G3⟩ := cube_rt (show 0 ≤ δ*l by positivity)
  have hρ : 0 < (α*Real.log l)^(1/3:ℝ)/r := div_pos (by linarith [(g2 hαl).1]) hr
  have hV0 : 16 ≤ √(5120*Real.log l) := Real.le_sqrt_of_sq_le (by linarith)
  have hq : 0 ≤ (6*B+6)/b*((δ*l)^(1/3:ℝ)/r) := by positivity
  have drift (N' : ℕ) (c : ℝ) (hc : 0 ≤ c) (h1 : (N':ℝ) = c*((2:ℝ)^J'*u)) :
      √(8*Real.log n/n)*√(N':ℝ) ≤ √c := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    rw [h1]
    calc _ = c*(8*Real.log n/n*((2:ℝ)^J'*u)) := by ring
      _ ≤ c*1 := by gcongr; exact y.t1
      _ = c := mul_one c
  have p1 (k : ℕ) : (iidLaw uniformTime n).real {Y | RoughPeak n u J J' (4*√l) (Λ*(δ*l/r)/b)
      (√(5120*Real.log l)) (tal Y) k} ≤ peakP n J J' l := by
    refine P2 n hn2 u J J' k _ _ _ z.u0 y.J2 (by linarith) (by positivity) (by positivity) ?_ ?_
      y.t2 y.t3
    · exact (mul_le_mul_of_nonneg_right (le_max_right _ _) hL0).trans y.D1
    · refine (drift _ 1 zero_le_one (by push_cast; ring)).trans ?_
      rw [Real.sqrt_one]; linarith
  have p2 (i : ℕ) (hi : i < m) (k : ℕ) (hk : k ≤ n) : (iidLaw uniformTime n).real
      {Y | Rough n u (√(1536*l*8^i)) (2^(J'+(i+1))*u) (tal Y) k} ≤ roughP n J' l i := by
    have q1 : (1:ℝ) ≤ 8^i := one_le_pow₀ (by norm_num)
    have q2 : 3*1 ≤ l*(8:ℝ)^i := by gcongr
    have q3 : (2:ℝ)^i ≤ 8^i := by gcongr; norm_num
    have q4 : 3*(8:ℝ)^i ≤ l*8^i := by gcongr
    refine (P1 n hn1 u _ (J'+(i+1)) k _ z.u0 hk le_rfl ?_ ?_).trans (le_of_eq ?_)
    · refine (mul_le_mul_of_nonneg_right (le_max_left D₁ D₂) hL0).trans (y.D1.trans ?_)
      have : 2 ≤ √(1536*l*8^i) := Real.le_sqrt_of_sq_le (by linarith)
      calc √(u:ℝ)/2 = 2/4*√u := by ring
        _ ≤ _ := by gcongr
    · refine (drift _ (2^(i+1)) (by positivity) (by push_cast; ring)).trans ?_
      rw [le_div_iff₀ (by norm_num), show (4:ℝ) = √16 by
        rw [show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      rw [pow_succ]; linarith
    · rw [Real.sq_sqrt (by positivity)]
      unfold roughP
      congr 4; ring
  have hsum := cells_sum y z.u0 hr hrn hM l3 hδ0 z.H₁0 (by rw [div_pow, G1])
  refine (main hn4 z hρ y.ρ1 y.ρw y.ρn y.q0 hq p1 p2 s hs).mono ?_ fun _ _ _ _ h => h
  have := total_sum (K := K) hA hα0 hβ hδ0 l3 hr y.lr rfl (g2 hαl).1 G1
    (show 0 ≤ (6*B+6)/b by positivity) hsum
  rwa [hrn] at this

/-- **Theorem 3, second row, upper bound.** Let f be a positive C^1 density on [0,1] whose derivative
has no zero. Allow cuts at every real number, with least width w ≥ (log n)^3/n. If n^(1/3) w is small,
the expected loss of the best pruning is at most of order n^(-2/3) (log log (n^(-1/3)/w))^(2/3), for
both scores. -/
theorem no_floor_up (hf : SmoothDensity f) (h : ∀ x ∈ Icc (0:ℝ) 1, derivWithin f (Icc 0 1) x ≠ 0) :
    ∃ (K M₀ : ℝ) (N : ℕ), 0 ≤ K ∧ 1 < M₀ ∧ ∀ n : ℕ, N ≤ n → ∀ w : ℝ, 0 < w →
      Real.log n^3/n ≤ w → M₀ ≤ (n:ℝ)^(-(1/3):ℝ)/w →
      ∀ s : ∀ X : List ℝ, Cut X → Cut X → ℝ, (∀ X, s X = lsScore ∨ s X = logScore) →
        RiskLe f n (K * Real.log (Real.log ((n:ℝ)^(-(1/3):ℝ)/w))^(2/3:ℝ) * (n:ℝ)^(-(2/3):ℝ))
          fun X => BestCart f (s X) (realRule w) := by
  obtain ⟨K, l₀, N, hK, H⟩ := match_up hf h
  refine ⟨K, Real.exp (max l₀ 1), max N 1, hK, Real.one_lt_exp_iff.mpr (by positivity),
    fun n hn w hw hnw hM s hs => ?_⟩
  obtain ⟨hn1, hn2⟩ := max_le_iff.mp hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn2
  have hM0 : 0 < (n:ℝ)^(-(1/3):ℝ)/w := by positivity
  have hr3 : ((n:ℝ)^(1/3:ℝ))^3 = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
  have hr2 : (n:ℝ)^(-(2/3):ℝ) = 1/((n:ℝ)^(1/3:ℝ))^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le, one_div, ← Real.rpow_neg hn'.le]; norm_num
  have := H n hn1 ((n:ℝ)^(1/3:ℝ)) _ (Real.log ((n:ℝ)^(-(1/3):ℝ)/w)) w (by positivity) hr3
    (Real.exp_log hM0).symm (by rw [Real.rpow_neg hn'.le]; field_simp)
    ((le_max_left _ _).trans ((Real.le_log_iff_exp_le hM0).mpr hM))
    (by rwa [div_le_iff₀' hn'] at hnw) s hs
  rw [hr2, mul_one_div]
  exact this

/-- **Theorem 3, second row.** Let f be a positive C^1 density on [0,1] whose derivative has no zero.
Allow cuts at every real number, with least widths w at least (log n)^3/n and of smaller order than
n^(-1/3). For both scores the expected loss of the best pruning has the order
n^(-2/3) (log log (n^(-1/3)/w))^(2/3). -/
theorem no_floor_order (hf : SmoothDensity f)
    (h : ∀ x ∈ Icc (0:ℝ) 1, derivWithin f (Icc 0 1) x ≠ 0) :
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ ∀ w : ℕ → ℝ, (∀ n, 0 < w n) → (∀ᶠ n : ℕ in atTop, Real.log n^3/n ≤ w n) →
      Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ) * w n) atTop (𝓝 0) → ∀ᶠ n : ℕ in atTop,
        ∀ s : ∀ X : List ℝ, Cut X → Cut X → ℝ, ((∀ X, s X = lsScore) ∨ ∀ X, s X = logScore) →
          RiskOrder f n K₁ K₂
            (Real.log (Real.log ((n:ℝ)^(-(1/3):ℝ) / w n)) ^ (2/3:ℝ) * (n:ℝ)^(-(2/3):ℝ))
            fun X => BestCart f (s X) (realRule (w n)) := by
  obtain ⟨c, hc, L⟩ := real_no_floor_risk hf (steep_ne hf h)
  obtain ⟨K, M₀, N, hK, hM₀, U⟩ := no_floor_up hf h
  refine ⟨c, K, hc, fun w hw hwn h0 => ?_⟩
  have hM0 : 0 < max M₀ (Real.exp 1) := lt_max_of_lt_right (Real.exp_pos 1)
  filter_upwards [L w hw h0, hwn, eventually_ge_atTop N, eventually_ge_atTop 3,
    h0.eventually_lt_const (one_div_pos.mpr hM0)] with n h1 h2 h3 h4 h5 s hs
  have hwp := hw n
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast h4
  have hM : max M₀ (Real.exp 1) ≤ (n:ℝ)^(-(1/3):ℝ)/w n := by
    rw [lt_div_iff₀ hM0] at h5
    rw [Real.rpow_neg hn'.le, le_div_iff₀ hwp, ← one_div, le_div_iff₀ (by positivity)]
    linarith
  obtain ⟨m1, m2⟩ := max_le_iff.mp hM
  have hs' : ∀ X, s X = lsScore ∨ s X = logScore := fun X => hs.imp (fun h => h X) fun h => h X
  have low {R : ℝ} (hg : RiskGe f n R fun _ => PrunedCart (realRule (w n))) :
      RiskGe f n R fun X => BestCart f (s X) (realRule (w n)) := by
    obtain ⟨B, b1, b2, b3⟩ := hg
    refine ⟨B, b1, b2, b3.mono fun Y H l r T hR hT => H l r T hR ?_⟩
    obtain ⟨T', hT', hP⟩ := hT
    exact ⟨_, hs' _, T', hT', hP.1⟩
  refine ⟨?_, ?_⟩
  · rw [← mul_assoc]
    rcases le_or_gt ((n:ℝ)^(-(2/3):ℝ)) (w n) with h6 | h6
    · exact low (h1.1 h6)
    · obtain ⟨B, b1, b2, b3⟩ := low (h1.2 h6)
      refine ⟨B, b1, le_trans ?_ b2, b3⟩
      -- below n^(-2/3) the bound has log log n, which is larger
      have hlog1 : 1 ≤ Real.log n := by
        rw [Real.le_log_iff_exp_le hn']; linarith [Real.exp_one_lt_three]
      have hw1 : 1/(n:ℝ) ≤ w n := by
        refine le_trans ?_ h2
        gcongr; exact one_le_pow₀ hlog1
      have hMn : (n:ℝ)^(-(1/3):ℝ)/w n ≤ n := by
        rw [div_le_iff₀ hwp]
        rw [div_le_iff₀ hn'] at hw1
        have : (n:ℝ)^(-(1/3):ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
        linarith
      have hMp : 0 < (n:ℝ)^(-(1/3):ℝ)/w n := by positivity
      have hl1 : 1 ≤ Real.log ((n:ℝ)^(-(1/3):ℝ)/w n) := (Real.le_log_iff_exp_le hMp).mpr m2
      have h7 : Real.log (Real.log ((n:ℝ)^(-(1/3):ℝ)/w n)) ≤ Real.log (Real.log n) :=
        Real.log_le_log (by linarith) (Real.log_le_log hMp hMn)
      have h8 := Real.log_nonneg hl1
      gcongr
  · rw [← mul_assoc]
    exact U n h3 (w n) hwp h2 m1 s hs'

/-- For 1/2 + x and least width n^(-1/2) the order is n^(-2/3) (log log n^(1/6))^(2/3), for both
scores. -/
example : ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ s : ∀ X : List ℝ, Cut X → Cut X → ℝ, ((∀ X, s X = lsScore) ∨ ∀ X, s X = logScore) →
      RiskOrder line n K₁ K₂
        (Real.log (Real.log ((n:ℝ)^(1/6:ℝ))) ^ (2/3:ℝ) * (n:ℝ)^(-(2/3):ℝ))
        fun X => BestCart line (s X) (realRule ((n:ℝ)^(-(1/2):ℝ))) := by
  obtain ⟨K₁, K₂, hK, H⟩ := no_floor_order line_smooth line_steep
  refine ⟨K₁, K₂, hK, ?_⟩
  have e (n : ℕ) (hn : 0 < n) : (if n = 0 then 1 else (n:ℝ)^(-(1/2):ℝ)) = (n:ℝ)^(-(1/2):ℝ) :=
    ite_eq_right hn.ne'
  -- at n = 0 the width is set to 1
  have := H (fun n => if n = 0 then 1 else (n:ℝ)^(-(1/2):ℝ)) (fun n => by
    split_ifs with h
    · exact one_pos
    · have : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h
      positivity) (by
    have h1 := ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1/6 by norm_num)).bound one_pos).natCast_atTop
    filter_upwards [h1, eventually_gt_atTop 0] with n h1 hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    rw [e n hn, div_le_iff₀ hn']
    rw [Real.norm_of_nonneg (Real.log_nonneg hn1), Real.norm_of_nonneg (by positivity), one_mul] at h1
    calc Real.log n^3 ≤ ((n:ℝ)^(1/6:ℝ))^3 := by gcongr
      _ = (n:ℝ)^(-(1/2):ℝ)*(n:ℝ)^(1:ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le, ← Real.rpow_add hn']; norm_num
      _ = _ := by rw [Real.rpow_one]) (by
    have h1 : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/6):ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    rw [e n hn, ← Real.rpow_add hn']; norm_num)
  filter_upwards [this, eventually_gt_atTop 0] with n h hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  simp only [e n hn] at h
  rw [← Real.rpow_sub hn'] at h
  norm_num at h ⊢
  exact h

end GrownTree
