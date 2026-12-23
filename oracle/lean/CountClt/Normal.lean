module

public import CountClt.NormalWindows
public import CountClt.BlockCut
public import CountClt.DefectVar
public import CountClt.VarianceLower
public import CountClt.Envelope
import Mathlib.Tactic

/-! # The normal limit of the number of bins

Section 8 of `oracle/notes/clt-lean.md`. For each ε the count at a fixed sample size is close to a
sum of centred counts over about n^{1/3}/L windows (`exists_approx`). This gives the upper bound
`variance_upper`. With the lower bound for the variance in the Poisson model (`variance_lower`) it
gives the exact order of the variance and the normal limit (`count_normal`). The versions with `_of`
are for any continuous density with cuts (`Regular`, `HasCutter`) and with `VarianceLow`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.CLT
open GeneralPilot OracleCount.AlmostSure

variable {f : ℝ → ℝ} {lo hi Λ q ε : ℝ} {k n : ℕ} {p : ℕ → ℝ}
  {win : (ℝ → ℝ) → ℕ → ℝ → ℝ → Batch → ℝ}

theorem HalfGrid.total_meas (g : HalfGrid f q k p) (hf : Continuous f) (hn : 0 < n)
    (hw : IsWin win) :
    Measurable (total (HalfGrid.centred win f n p (2*k))) :=
  Finset.measurable_sum _ fun a _ => (hw.meas hf hn (g.lt a.2)).sub_const _

theorem HalfGrid.total_memLp (g : HalfGrid f q k p) (hf : Continuous f)
    [IsProbabilityMeasure (densLaw f)] (hn : 0 < n) (hw : IsWin win) :
    MemLp (total (HalfGrid.centred win f n p (2*k))) 4 (poissonSample (densLaw f) n) :=
  memLp_finsetSum _ fun a _ => (hw.four hf hn (g.lt a.2)).sub (memLp_const _)

/-- The lower bound for the variance of a sum over windows, from the one of the count. -/
theorem total_low (hf : Continuous f) [IsProbabilityMeasure (densLaw f)] (hn : 0 < n)
    (hw : IsWin win) {K : ℕ}
    {Y : Fin K → Batch → ℝ} (mS : MemLp (total Y) 2 (poissonSample (densLaw f) n))
    {c : ℝ} (hc : 0 ≤ c)
    (h1 : ∀ β : ℝ, c * n ≤ Var[fun w => win f n 0 1 w - β * (w.1:ℝ); poissonSample (densLaw f) n])
    (h2 : √Var[fun w => win f n 0 1 w - total Y w; poissonSample (densLaw f) n] ≤ ε*√n) :
    √c - ε ≤ √(sigP (densLaw f) n Y) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n:ℝ) := Real.sqrt_pos.mpr hn'
  set P := poissonSample (densLaw f) n
  obtain ⟨s1, -, s2⟩ := size_facts (μ := densLaw f) (n := n)
  have mN := four_two s1
  have mm := four_two (hw.four (μ := densLaw f) hf hn zero_lt_one)
  set β := covP (densLaw f) n Y with hβ
  have e1 : cov[total Y, fun w => (w.1:ℝ); P] = β*n := by
    rw [hβ, covP, div_mul_cancel₀ _ hn'.ne']
  have e2 : Var[fun w => total Y w - β*(w.1:ℝ); P] = sigP (densLaw f) n Y * n := by
    have h3 : Var[fun w => total Y w - β*(w.1:ℝ); P] = _ := variance_sub mS (mN.const_mul β)
    rw [h3, variance_const_mul, covariance_const_mul_right, e1, s2, sigP, ← hβ, varP, sub_mul,
      div_mul_cancel₀ _ hn'.ne']
    ring
  have h3 := sd_sub (mm.sub (mN.const_mul β)) (mS.sub (mN.const_mul β))
  have e3 : (fun w => ((win f n 0 1 - fun w : Batch => β*(w.1:ℝ)) w) -
      (total Y - fun w : Batch => β*(w.1:ℝ)) w) = fun w => win f n 0 1 w - total Y w := by
    funext w; simp only [Pi.sub_apply]; ring
  rw [e3] at h3
  change √Var[fun w => win f n 0 1 w - β*(w.1:ℝ); P] ≤
    √Var[fun w => total Y w - β*(w.1:ℝ); P] + _ at h3
  have h4 := (Real.sqrt_le_sqrt (h1 β)).trans (h3.trans (add_le_add le_rfl h2))
  rw [e2, Real.sqrt_mul hc, Real.sqrt_mul' _ hn'.le, ← add_mul] at h4
  linarith [le_of_mul_le_mul_right h4 hs]

/-- The lower bound for the variance of the windows, from the one of the count. -/
theorem HalfGrid.low (g : HalfGrid f q k p) (hf : Continuous f) [IsProbabilityMeasure (densLaw f)]
    (hn : 0 < n) (hw : IsWin win) (hε : 0 ≤ ε) {c : ℝ} (hc : 0 ≤ c)
    (h1 : ∀ β : ℝ, c * n ≤ Var[fun w => win f n 0 1 w - β * (w.1:ℝ); poissonSample (densLaw f) n])
    (h2 : Var[fun w => win f n 0 1 w - total (HalfGrid.centred win f n p (2*k)) w;
      poissonSample (densLaw f) n] ≤ ε^2*n) :
    √c - ε ≤ √(sigP (densLaw f) n (HalfGrid.centred win f n p (2*k))) := by
  refine total_low hf hn hw (four_two (g.total_memLp hf hn hw)) hc h1
    ((Real.sqrt_le_sqrt h2).trans (le_of_eq ?_))
  rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε]

/-- The number of windows. -/
theorem half_count {T L : ℝ} (hL : 1 ≤ L) (hT : 4*L ≤ T) : 0 < ⌊T/(2*L)⌋₊ ∧
    T/(2*L) ≤ 2*(⌊T/(2*L)⌋₊:ℝ) ∧ (2*(⌊T/(2*L)⌋₊:ℝ)) ≤ T/L := by
  have hL0 : 0 < L := by linarith
  have h1 : 2 ≤ T/(2*L) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h2 := Nat.lt_floor_add_one (T/(2*L))
  have h3 := Nat.floor_le (show 0 ≤ T/(2*L) by linarith)
  have e : T/L = 2*(T/(2*L)) := by field_simp
  refine ⟨Nat.floor_pos.mpr (by linarith), by linarith, by rw [e]; linarith⟩

/-- The error at the median is of smaller order. -/
theorem median_small {T A : ℝ} (hn : 0 < n) (hT : T = (n:ℝ)^(1/3:ℝ)) (hε : 0 < ε)
    (hA : 16*A/ε^4 ≤ √T) (C₂ C₃ : ℝ) (hC : A = |C₂| * |C₃|) :
    √(√(|C₃| * √n * (|C₂| * (n:ℝ)^(4/3:ℝ)))) ≤ ε/2*√n := by
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := units hn
  rw [← hT] at u1 u2 u3 u4 u5 u6
  have hT0 : 0 < T := by linarith
  refine Real.sqrt_le_iff.mpr ⟨by positivity, Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩⟩
  rw [mul_pow, Real.sq_sqrt n.cast_nonneg, u3, u4, u2]
  rw [div_le_iff₀ (by positivity)] at hA
  calc |C₃| * (T*√T) * (|C₂| * T^4) = A*√T*T^5 := by rw [hC]; ring
    _ ≤ (√T*ε^4/16)*√T*T^5 := by gcongr; linarith
    _ = ε^4/16*√T^2*T^5 := by ring
    _ = _ := by rw [u5]; ring

/-- Half the number of windows, if a window has about L/n^{1/3} of the probability. -/
def gridHalf (L : ℝ) (n : ℕ) : ℕ := ⌊(n:ℝ)^(1/3:ℝ)/(2*L)⌋₊

/-- **The approximation by windows.** The windows have a probability of about L/n^{1/3}, for any L
above some bound. The rest has a standard deviation of at most ε √n. The variance of the normal law
is bounded, and it inherits every lower bound of the count. -/
theorem exists_grid_approx (hr : Regular f) (hK : HasCutter f) [IsProbabilityMeasure (densLaw f)]
    (hw : IsWin win) (hε : 0 < ε) {X : ∀ n, (Fin n → ℝ) → ℝ}
    (hX : ∀ n, 0 < n → X n = fun x => win f n 0 1 (draw n x)) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∀ L, L₀ ≤ L → ∃ q, ∃ p : ℕ → ℕ → ℝ,
      (∀ᶠ n in atTop, HalfGrid f q (gridHalf L n) (p n)) ∧
      Approx (fun n => iidLaw (densLaw f) n) X
        (fun n x => total (HalfGrid.centred win f n (p n) (2*gridHalf L n)) (draw n x))
        (fun n => sigP (densLaw f) n (HalfGrid.centred win f n (p n) (2*gridHalf L n))) ε ∧
      (∃ D, ∀ᶠ n in atTop,
        sigP (densLaw f) n (HalfGrid.centred win f n (p n) (2*gridHalf L n)) ≤ D) ∧
      ∀ c : ℝ, 0 ≤ c → (∀ᶠ n : ℕ in atTop, ∀ β : ℝ,
        c * n ≤ Var[fun w => win f n 0 1 w - β * (w.1:ℝ); poissonSample (densLaw f) n]) →
        ∀ᶠ n in atTop,
          √c - ε ≤ √(sigP (densLaw f) n (HalfGrid.centred win f n (p n) (2*gridHalf L n))) := by
  have hf := hr.cont
  have hd := hr.h1
  obtain ⟨lo, hi, Λ, hb⟩ := exists_bounds hf hr.pos hr.lip
  have hhi : 0 < hi := hb.lo_pos.trans_le ((hb.low 0 (by simp)).trans (hb.high 0 (by simp)))
  obtain ⟨b, C₁, hb0, hv⟩ := defect_variance hr hK
  obtain ⟨C₂, h4⟩ := defect_four hr hK
  obtain ⟨C₃, ht⟩ := defect_transfer (densLaw f)
  obtain ⟨M, hM⟩ := envelope hf hd hr.pos hr.lip one_pos
  obtain ⟨q, hq, hq2, hgrid⟩ := exists_half hb hf hd
  have h4 := h4 q hq
  have hq0 : 0 ≤ 24*|C₁|/ε^2 := by positivity
  have hq1 : 0 ≤ hi*b := by positivity
  refine ⟨1 + hi + hi*b + 24*|C₁|/ε^2, by linarith, fun L hL => ?_⟩
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hLhi : hi ≤ L := by linarith
  have hLb : hi*b ≤ L := by linarith
  have hLC : 24*|C₁| ≤ L*ε^2 := by rw [← div_le_iff₀ (by positivity)]; linarith
  have hP : ∀ k : ℕ, ∃ p : ℕ → ℝ, 0 < k → HalfGrid f q k p := fun k => by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact ⟨0, fun h => absurd h (lt_irrefl _)⟩
    · obtain ⟨p, hp⟩ := hgrid k hk; exact ⟨p, fun _ => hp⟩
  choose P hP using hP
  let k (n : ℕ) : ℕ := gridHalf L n
  let Y (n : ℕ) := HalfGrid.centred win f n (P (k n)) (2*k n)
  -- the grid for large n
  have hG : ∀ᶠ n : ℕ in atTop, 0 < n ∧ 0 < k n ∧ HalfGrid f q (k n) (P (k n)) ∧
      (n:ℝ)^(1/3:ℝ)/(2*L) ≤ 2*k n ∧ (2*k n:ℝ) ≤ (n:ℝ)^(1/3:ℝ)/L := by
    filter_upwards [scale_tendsto.eventually_ge_atTop (4*L), eventually_gt_atTop 0] with n h1 hn
    obtain ⟨a1, a2, a3⟩ := half_count hL1 h1
    exact ⟨hn, a1, hP _ a1, a2, a3⟩
  -- the windows are long enough for the variance of a decomposition
  have hlen : ∀ᶠ n : ℕ in atTop, ∀ j < 2*k n,
      b*(n:ℝ)^(-(1/3):ℝ) ≤ P (k n) (j+1) - P (k n) j := by
    filter_upwards [hG] with n hn' j hj
    obtain ⟨hn, hk, g, -, k2⟩ := hn'
    have hT0 : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
    have hk' : (0:ℝ) < k n := by exact_mod_cast hk
    rw [unit_length hn]
    have g2 := (div_le_iff₀ (by positivity)).mp (g.gap hb hf hj).2
    have g0 := sub_pos.mpr (g.lt hj)
    have a3 := (le_div_iff₀ hL0).mp k2
    set ℓ := P (k n) (j+1) - P (k n) j
    calc b ≤ b*(hi*ℓ*(2*k n)) := le_mul_of_one_le_right hb0.le g2
      _ = (hi*b)*(ℓ*(2*k n)) := by ring
      _ ≤ L*(ℓ*(2*k n)) := by gcongr
      _ = (2*k n*L)*ℓ := by ring
      _ ≤ _ := by gcongr
  have hc : 0 < 1/(2*L) := by positivity
  have hW : ∀ᶠ n in atTop, Windows (densLaw f) (16*(|M 4| * (2*L/lo)^4)) (1/(2*L)) n
      (HalfGrid.region (P (k n)) (2*k n)) (Y n) := by
    filter_upwards [hG, hM] with n hn' hM
    obtain ⟨hn, hk, g, k1, k2⟩ := hn'
    refine g.windows hb hf hd hn hk hL1 k1 k2 hLhi (abs_nonneg _) hw fun x z h0 h1 hxz => ?_
    obtain ⟨Z, hZ, hle⟩ := hM x z h0 h1 hxz
    have hxz' : x < z := by
      have : 0 < 1*(n:ℝ)^(-(1/3):ℝ) := by positivity
      linarith
    refine (integral_mono_of_nonneg (ae_of_all _ fun w => by positivity) (hZ.int 4) ?_).trans
      ((hZ.le 4).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
    filter_upwards [hle] with w hle
    exact pow_le_pow_left₀ (hw.range hf hn hxz' w).1 (hle x z le_rfl le_rfl hxz win hw) 4
  obtain ⟨c1, c2, c3⟩ := Windows.clt hc hW
  -- the bound for a decomposition into j windows
  have hsmall : ∀ᶠ n : ℕ in atTop, |C₁| * (2*k n:ℝ) * (n:ℝ)^(2/3:ℝ) ≤ ε^2/24*n := by
    filter_upwards [hG] with n ⟨hn, _, _, _, k2⟩
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hT0 : 0 < (n:ℝ)^(1/3:ℝ) := Real.rpow_pos_of_pos hn' _
    have e2 : (n:ℝ)^(2/3:ℝ) = ((n:ℝ)^(1/3:ℝ))^2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]; norm_num
    obtain ⟨-, u2, -⟩ := units hn
    have a3 := (le_div_iff₀ hL0).mp k2
    rw [e2]
    set T := (n:ℝ)^(1/3:ℝ)
    calc |C₁| * (2*k n:ℝ) * T^2 ≤ (L*ε^2/24) * (2*k n:ℝ) * T^2 := by gcongr; linarith
      _ = ε^2/24*(2*k n*L)*T^2 := by ring
      _ ≤ ε^2/24*T*T^2 := by gcongr
      _ = ε^2/24*T^3 := by ring
      _ = _ := by rw [← u2]
  refine ⟨q, fun n => P (k n), hG.mono fun n h => h.2.2.1, ⟨?_, fun t => ?_, c2, c3, ?_, ?_⟩,
    ⟨(1+8*(16*(|M 4| * (2*L/lo)^4)))/(1/(2*L)), ?_⟩, fun c hc0 hlow => ?_⟩
  · filter_upwards [hG] with n ⟨hn, _, g, _⟩
    exact four_two (memLp_iid (g.total_memLp hf hn hw) (g.total_meas hf hn hw))
  · simpa only [Complex.ofReal_neg] using c1 t
  · filter_upwards [hG, hlen, hsmall, hv, h4, eventually_ge_atTop 4,
      (Real.tendsto_sqrt_atTop.comp scale_tendsto).eventually_ge_atTop (16*(|C₂| * |C₃|)/ε^4)]
      with n ⟨hn, hk, g, _⟩ hlen hs hv h4 hn4 hT
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have hV (j : ℕ) (hj : j + k n ≤ 2*k n) := (hv.1 (k n) (fun a => P (k n) (j+a))
      (g.mem (by omega)).1 (g.mem hj).2 (fun a ha => hlen (j+a) (by omega)) win hw).trans
      (show C₁ * k n * (n:ℝ)^(2/3:ℝ) ≤ |C₁| * k n * (n:ℝ)^(2/3:ℝ) by gcongr; exact le_abs_self _)
    have hV0 := hV 0 (by omega)
    simp only [zero_add] at hV0
    have key := g.near_iid hf hd hq hq2 hn4 hw (C := |C₃|) (E := |C₂| * (n:ℝ)^(4/3:ℝ))
      (V := |C₁| * k n * (n:ℝ)^(2/3:ℝ)) (fun D hD hi => (ht n hn D hD hi).trans (by
        have : 0 ≤ ∫ w, D w ^ 4 ∂poissonSample (densLaw f) n :=
          integral_nonneg fun _ => by positivity
        gcongr; exact le_abs_self _)) (abs_nonneg _)
      ((h4 win hw).2.trans (by gcongr; exact le_abs_self _)) hV0 (hV (k n) (by omega))
    have a1 := median_small hn rfl hε hT C₂ C₃ rfl
    have a2 : √(3*(|C₁| * k n * (n:ℝ)^(2/3:ℝ))) ≤ ε/4*√n := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hn'.le]; linarith
    have a3 : √Var[fun x => win f n 0 1 (draw n x) - total (Y n) (draw n x);
        iidLaw (densLaw f) n] ≤ ε*√n := key.trans (by linarith)
    rw [hX n hn]
    have a4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) a3 2
    rwa [Real.sq_sqrt (variance_nonneg _ _), mul_pow, Real.sq_sqrt hn'.le] at a4
  · filter_upwards [hW, hG] with n hW ⟨hn, _⟩
    exact (hW.var_bounds hc hn).1
  · filter_upwards [hW, hG] with n hW ⟨hn, _⟩
    have := hW.var_bounds hc hn
    refine le_trans ?_ this.2.2
    unfold sigP; linarith [sq_nonneg (covP (densLaw f) n (Y n))]
  · filter_upwards [hG, hlen, hsmall, hv, hlow] with n ⟨hn, hk, g, _⟩ hlen hs hv hlow
    refine g.low hf hn hw hε.le hc0 hlow ?_
    rw [g.near_poisson hf hn hw]
    refine (hv.1 (2*k n) (P (k n)) (g.mem (Nat.zero_le _)).1 (g.mem le_rfl).2 hlen win hw).trans ?_
    push_cast
    calc C₁ * (2*k n:ℝ) * (n:ℝ)^(2/3:ℝ) ≤ |C₁| * (2*k n:ℝ) * (n:ℝ)^(2/3:ℝ) := by
          gcongr; exact le_abs_self _
      _ ≤ ε^2/24*n := hs
      _ ≤ _ := by gcongr; linarith [sq_nonneg ε]

/-- **The approximation by windows.** The rest has a standard deviation of at most ε √n. The
variance of the normal law is bounded, and it inherits every lower bound of the count. -/
theorem exists_approx (hr : Regular f) (hK : HasCutter f) [IsProbabilityMeasure (densLaw f)]
    (hw : IsWin win) (hε : 0 < ε) {X : ∀ n, (Fin n → ℝ) → ℝ}
    (hX : ∀ n, 0 < n → X n = fun x => win f n 0 1 (draw n x)) :
    ∃ (S : ∀ n, (Fin n → ℝ) → ℝ) (w : ℕ → ℝ), Approx (fun n => iidLaw (densLaw f) n) X S w ε ∧
      (∃ D, ∀ᶠ n in atTop, w n ≤ D) ∧
      ∀ c : ℝ, 0 ≤ c → (∀ᶠ n : ℕ in atTop, ∀ β : ℝ,
        c * n ≤ Var[fun w => win f n 0 1 w - β * (w.1:ℝ); poissonSample (densLaw f) n]) →
        ∀ᶠ n in atTop, √c - ε ≤ √(w n) := by
  obtain ⟨L, -, h⟩ := exists_grid_approx hr hK hw hε hX
  obtain ⟨q, p, -, h⟩ := h L le_rfl
  exact ⟨_, _, h⟩

/-! ### The counts of a sample -/

/-- `count` is one of the two extreme counts. -/
def IsExtreme (count : (ℝ → ℝ) → ∀ n : ℕ, (Fin n → ℝ) → ℝ) : Prop :=
  (count = fun f _ X => loCount f X) ∨ count = fun f _ X => hiCount f X

variable {count : (ℝ → ℝ) → ∀ n : ℕ, (Fin n → ℝ) → ℝ}

theorem IsExtreme.exists_win (hc : IsExtreme count) (hf : Continuous f) : ∃ win, IsWin win ∧
    ∀ n, 0 < n → count f n = fun x => win f n 0 1 (draw n x) := by
  rcases hc with rfl | rfl
  · exact ⟨winLo, .inl rfl, fun n hn => funext fun x => (winLo_eq hf hn x).1.symm⟩
  · exact ⟨winHi, .inr rfl, fun n hn => funext fun x => (winLo_eq hf hn x).2.symm⟩

theorem IsExtreme.range (hc : IsExtreme count) (f : ℝ → ℝ) (n : ℕ) (x : Fin n → ℝ) :
    0 ≤ count f n x ∧ count f n x ≤ n := by
  obtain ⟨h1, h2, h3⟩ := counts_range f x
  rcases hc with rfl | rfl
  · exact ⟨h1, h2.trans h3⟩
  · exact ⟨h1.trans h2, h3⟩

theorem IsExtreme.memLp (hc : IsExtreme count) (h : H1Density f) [IsProbabilityMeasure (densLaw f)]
    (n : ℕ) : MemLp (count f n) 2 (sampleLaw f n) := by
  have hm : Measurable (count f n) := by
    rcases hc with rfl | rfl
    · exact (h.counts_measurable n).1
    · exact (h.counts_measurable n).2
  refine MemLp.of_bound hm.aestronglyMeasurable (n:ℝ) (ae_of_all _ fun x => ?_)
  obtain ⟨h1, h2⟩ := hc.range f n x
  rwa [Real.norm_of_nonneg h1]

theorem IsExtreme.congr (hc : IsExtreme count) {g : ℝ → ℝ}
    (h : ∀ n : ℕ, loCount (n := n) g = loCount f ∧ hiCount (n := n) g = hiCount f) (n : ℕ) :
    count g n = count f n := by
  rcases hc with rfl | rfl
  · exact (h n).1
  · exact (h n).2

/-- The variance is at most of order n, if there are cuts. -/
theorem variance_upper_of (hr : Regular f) (hK : HasCutter f) (hc : IsExtreme count) :
    ∃ C : ℝ, ∀ n : ℕ, Var[count f n; sampleLaw f n] ≤ C * n := by
  have := hr.h1.prob
  obtain ⟨win, hw, hX⟩ := hc.exists_win hr.cont
  obtain ⟨S, w, h1, ⟨D, hD⟩, -⟩ := exists_approx hr hK hw one_pos hX
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h1.upper (hc.memLp hr.h1) zero_le_one hD)
  refine ⟨(√(D+1)+1)^2 + N, fun n => ?_⟩
  rw [sampleLaw]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have e : count f 0 = fun _ => 0 := funext fun x =>
      le_antisymm (by simpa using (hc.range f 0 x).2) (hc.range f 0 x).1
    rw [e]; simp [variance_eq_integral aemeasurable_const]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rcases le_total N n with h2 | h2
  · have h3 := pow_le_pow_left₀ (dev_nonneg _) (hN n h2) 2
    rw [dev_sq, div_le_iff₀ hn'] at h3
    have : (0:ℝ) ≤ N*n := by positivity
    linarith
  · have m2 := hc.memLp hr.h1 n
    have h3 : Var[count f n; iidLaw (densLaw f) n] ≤ (n:ℝ)^2 := by
      refine (variance_le_expectation_sq m2.aestronglyMeasurable).trans ?_
      refine (integral_mono m2.integrable_sq (integrable_const ((n:ℝ)^2)) fun x => ?_).trans
        (by simp)
      exact pow_le_pow_left₀ (hc.range f n x).1 (hc.range f n x).2 2
    have h4 : (n:ℝ) ≤ N := by exact_mod_cast h2
    have h5 : 0 ≤ (√(D+1)+1)^2*n := by positivity
    nlinarith

/-- The order of the variance and the normal limit, from approximations by windows and the lower
bound of the variance in the Poisson model. -/
theorem count_normal_from [IsProbabilityMeasure (densLaw f)] (hr : Regular f)
    (ha : ∀ win, IsWin win → ∀ ε : ℝ, 0 < ε → ∀ X : ∀ n, (Fin n → ℝ) → ℝ,
      (∀ n, 0 < n → X n = fun x => win f n 0 1 (draw n x)) →
      ∃ (S : ∀ n, (Fin n → ℝ) → ℝ) (w : ℕ → ℝ), Approx (fun n => iidLaw (densLaw f) n) X S w ε ∧
        (∃ D, ∀ᶠ n in atTop, w n ≤ D) ∧
        ∀ c : ℝ, 0 ≤ c → (∀ᶠ n : ℕ in atTop, ∀ β : ℝ,
          c * n ≤ Var[fun w => win f n 0 1 w - β * (w.1:ℝ); poissonSample (densLaw f) n]) →
          ∀ᶠ n in atTop, √c - ε ≤ √(w n))
    (hv : VarianceLow f) (hc : IsExtreme count) :
    (∃ c C : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * n ≤ Var[count f n; sampleLaw f n] ∧ Var[count f n; sampleLaw f n] ≤ C * n) ∧
    TendstoInDistribution (fun (n : ℕ) (X : Fin n → ℝ) =>
        (count f n X - ∫ Y, count f n Y ∂sampleLaw f n) / √(Var[count f n; sampleLaw f n]))
      atTop (id : ℝ → ℝ) (fun n => sampleLaw f n) (gaussianReal 0 1) := by
  obtain ⟨win, hw, hX⟩ := hc.exists_win hr.cont
  obtain ⟨c, hc0, hlow⟩ := hv
  have hsq : 0 < √c := Real.sqrt_pos.mpr hc0
  have mX (n : ℕ) : MemLp (count f n) 2 (sampleLaw f n) := hc.memLp hr.h1 n
  have key : ∀ ε, 0 < ε → ∃ S w, Approx (fun n => sampleLaw f n) (count f) S w ε ∧
      (∃ D, ∀ᶠ n in atTop, w n ≤ D) ∧ ∀ᶠ n in atTop, √c - ε ≤ √(w n) := fun ε hε => by
    obtain ⟨S, w, h1, h2, h3⟩ := ha win hw ε hε (count f) hX
    exact ⟨S, w, h1, h2, h3 c hc0.le (hlow.mono fun n h => h win hw)⟩
  refine ⟨?_, normal_limit mX hsq key⟩
  obtain ⟨C, -, h1⟩ := var_order mX hsq key
  refine ⟨(√c/4)^2, C^2, by positivity, ?_⟩
  filter_upwards [h1, eventually_gt_atTop 0] with n ⟨h2, h3⟩ hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h4 := pow_le_pow_left₀ (by positivity) h2 2
  have h5 := pow_le_pow_left₀ (dev_nonneg _) h3 2
  rw [dev_sq] at h4 h5
  exact ⟨(le_div_iff₀ hn').mp h4, (div_le_iff₀ hn').mp h5⟩

/-- The order of the variance and the normal limit, for a continuous density with cuts and with the
lower bound of the variance in the Poisson model. -/
theorem count_normal_of [IsProbabilityMeasure (densLaw f)] (hr : Regular f) (hK : HasCutter f)
    (hv : VarianceLow f) (hc : IsExtreme count) :
    (∃ c C : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * n ≤ Var[count f n; sampleLaw f n] ∧ Var[count f n; sampleLaw f n] ≤ C * n) ∧
    TendstoInDistribution (fun (n : ℕ) (X : Fin n → ℝ) =>
        (count f n X - ∫ Y, count f n Y ∂sampleLaw f n) / √(Var[count f n; sampleLaw f n]))
      atTop (id : ℝ → ℝ) (fun n => sampleLaw f n) (gaussianReal 0 1) :=
  count_normal_from hr (fun _ hw _ hε _ hX => exists_approx hr hK hw hε hX) hv hc

/-- **The variance is at most of order n.** -/
theorem variance_upper (h : Sloped f) (hc : IsExtreme count) :
    ∃ C : ℝ, ∀ n : ℕ, Var[count f n; sampleLaw f n] ≤ C * n := by
  obtain ⟨g, hg, hs, hl, he⟩ := h.exists_cont
  obtain ⟨C, hC⟩ := variance_upper_of (hs.regular hg) (block_cut hs hg) hc
  exact ⟨C, fun n => by rw [← hc.congr he n, sampleLaw, ← hl]; exact hC n⟩

/-- **The normal limit of the number of bins.** The variance of the least and of the greatest
optimal number of bins has the exact order n, and the standardized count is normal in the limit. -/
theorem count_normal {f : ℝ → ℝ} [hF : Fact (Sloped f)] (hc : IsExtreme count) :
    (∃ c C : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * n ≤ Var[count f n; sampleLaw f n] ∧ Var[count f n; sampleLaw f n] ≤ C * n) ∧
    TendstoInDistribution (fun (n : ℕ) (X : Fin n → ℝ) =>
        (count f n X - ∫ Y, count f n Y ∂sampleLaw f n) / √(Var[count f n; sampleLaw f n]))
      atTop (id : ℝ → ℝ) (fun n => sampleLaw f n) (gaussianReal 0 1) := by
  obtain ⟨g, hg, hs, hl, he⟩ := hF.out.exists_cont
  have := hs.h1.prob
  have h1 := count_normal_of (hs.regular hg) (block_cut hs hg) (variance_lower hs hg) hc
  have e : count g = count f := funext fun n => hc.congr he n
  simpa only [sampleLaw, e, hl] using h1

/-- A normal limit in elementary form. The count is centred at its mean and divided by a n. -/
theorem cdf_of_tendsto [IsProbabilityMeasure (densLaw f)] {a : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 < a n)
    (h : TendstoInDistribution (fun (n : ℕ) (X : Fin n → ℝ) =>
        (count f n X - ∫ Y, count f n Y ∂sampleLaw f n) / a n)
      atTop (id : ℝ → ℝ) (fun n => sampleLaw f n) (gaussianReal 0 1)) (x : ℝ) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real {X | count f n X ≤
      (∫ Y, count f n Y ∂sampleLaw f n) + x * a n}) atTop
      (𝓝 ((gaussianReal 0 1).real (Iic x))) := by
  have h3 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto
    (E := Iic x) (by
      have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
      simp)
  have h4 := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h3
  simp only [Measure.map_id] at h4
  refine Tendsto.congr' ?_ h4
  filter_upwards [ha] with n hs
  simp only [Function.comp_apply, Measure.coe_toProbabilityMeasure]
  rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) measurableSet_Iic]
  congr 2
  ext X
  simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
  rw [div_le_iff₀ hs, sub_le_iff_le_add']

/-- The normal limit with the standard deviation in elementary form. -/
theorem cdf_of_normal [IsProbabilityMeasure (densLaw f)]
    (h : (∃ c C : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * n ≤ Var[count f n; sampleLaw f n] ∧ Var[count f n; sampleLaw f n] ≤ C * n) ∧
    TendstoInDistribution (fun (n : ℕ) (X : Fin n → ℝ) =>
        (count f n X - ∫ Y, count f n Y ∂sampleLaw f n) / √(Var[count f n; sampleLaw f n]))
      atTop (id : ℝ → ℝ) (fun n => sampleLaw f n) (gaussianReal 0 1)) (x : ℝ) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real {X | count f n X ≤
      (∫ Y, count f n Y ∂sampleLaw f n) + x * √(Var[count f n; sampleLaw f n])}) atTop
      (𝓝 ((gaussianReal 0 1).real (Iic x))) := by
  obtain ⟨⟨c, C, hc0, h1⟩, h2⟩ := h
  refine cdf_of_tendsto ?_ h2 x
  filter_upwards [h1, eventually_gt_atTop 0] with n hn hn0
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  exact Real.sqrt_pos.mpr ((by positivity : 0 < c*n).trans_le hn.1)

/-- `count_normal_of` in elementary form. -/
theorem count_normal_cdf_of (hr : Regular f) (hK : HasCutter f) (hv : VarianceLow f)
    (hc : IsExtreme count) (x : ℝ) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real {X | count f n X ≤
      (∫ Y, count f n Y ∂sampleLaw f n) + x * √(Var[count f n; sampleLaw f n])}) atTop
      (𝓝 ((gaussianReal 0 1).real (Iic x))) := by
  have : IsProbabilityMeasure (densLaw f) := hr.h1.prob
  exact cdf_of_normal (count_normal_of hr hK hv hc) x

/-- The limit in elementary form. -/
theorem count_normal_cdf {f : ℝ → ℝ} (h : Sloped f) (hc : IsExtreme count) (x : ℝ) :
    Tendsto (fun n : ℕ => (sampleLaw f n).real {X | count f n X ≤
      (∫ Y, count f n Y ∂sampleLaw f n) + x * √(Var[count f n; sampleLaw f n])}) atTop
      (𝓝 ((gaussianReal 0 1).real (Iic x))) := by
  obtain ⟨g, hg, hs, hl, he⟩ := h.exists_cont
  have h1 := count_normal_cdf_of (hs.regular hg) (block_cut hs hg) (variance_lower hs hg) hc x
  have e : count g = count f := funext fun n => hc.congr he n
  simpa only [sampleLaw, e, hl] using h1

end OracleCount.CLT
