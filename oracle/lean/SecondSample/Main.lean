module
public import SecondSample.First
public import SecondSample.Loss
public import Information.SharpUpMax
public import DropCuts.Main
import Mathlib.Tactic

/-! **Dropping cuts with a second sample brings the logarithm back.** The data are x²/2+W(x) on [0,L] and, for the
second sample, x²/2+V(x). A least squares fit to the first sample with a low price has many cuts. For each number m
take the partition into m bins from these cuts that fits the second sample best. Its loss per unit of length is at
least of order (log(1/d))^(2/3) for every m at once, although the best choice from the same cuts has bounded loss
(`DropCuts.drop_cuts`). The proof on paper is in oracle/notes/drop-cuts.md, Theorems 2 and 3. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.SecondSample
open Penalised.Local hiding piece
open BestWidth DropCuts BestCount
open Penalised.Extreme.Fast.ScanCompact (signed)

variable {ε d p L : ℝ}

/-- With M cells at every place, both samples behave well if M is large. -/
theorem cells_large (hε : 0 < ε) {c : ℝ} (hc : 0 < c) (B : ℝ) : ∀ᶠ M : ℕ in atTop,
    4*M*Real.exp (-(c*M)) ≤ ε ∧ Real.exp (-(M*(gaussianReal 0 1).real (Ici √(Real.log M)))) ≤ ε ∧
      B ≤ Real.log M := by
  have hl : Tendsto (fun M : ℕ => Real.log M) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have t1 : Tendsto (fun M : ℕ => 4*(M:ℝ)*Real.exp (-(c*M))) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc)
    have := h.const_mul (4/c)
    rw [mul_zero] at this
    refine this.congr fun M => ?_
    simp only [Function.comp,pow_one]; field_simp
  have t2 : Tendsto (fun x : ℝ => x/2-√x-1/2) atTop atTop := by
    refine tendsto_atTop_mono' _ (f₁ := fun x => x/4-3/2) ?_
      (tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_div_const (by norm_num)))
    filter_upwards [eventually_ge_atTop 0] with x hx
    nlinarith [sq_nonneg (√x-2),Real.sq_sqrt hx]
  have t3 := (Real.tendsto_exp_atTop.comp (t2.comp hl)).eventually_ge_atTop (3*-Real.log ε)
  filter_upwards [t1.eventually_le_const hε,t3,hl.eventually_ge_atTop B,hl.eventually_ge_atTop 0,eventually_gt_atTop 0]
    with M h1 h2 h3 h4 hM
  refine ⟨h1,?_,h3⟩
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  rw [← Real.exp_log hε]
  refine Real.exp_le_exp.mpr ?_
  simp only [Function.comp] at h2
  set x := Real.log M
  have g := Information.tail_ge (Real.sqrt_nonneg x)
  have e : (M:ℝ)*(Real.exp (-(√x+1)^2/2)/3) = Real.exp (x/2-√x-1/2)/3 := by
    nth_rewrite 1 [← Real.exp_log hM']
    rw [← mul_div_assoc,← Real.exp_add]
    congr 2
    change x+_ = _
    linear_combination (-1/2)*Real.sq_sqrt h4
  have := mul_le_mul_of_nonneg_left g hM'.le
  rw [e] at this
  linarith

/-- The size of the places of the first sample. -/
theorem first_rate {c : ℝ} (hc : 0 < c) (hj : ∀ w : ℝ, 0 ≤ w → c*((1+w)^3*Real.exp (-(w^2/2))) ≤ wiener.real (signed 1 2 w))
    (hd : 0 < d) (hp : 0 ≤ p) {a D : ℝ} (ha : 0 < a) (ha1 : a ≤ 1/27) (h : d*Real.exp p = a*√(1+p)^3) (hD : 0 < D) (hD1 : D ≤ 1)
    (hDd : 16*d ≤ D) : (⌊D/(8*d)⌋₊:ℝ)*(8*d) ≤ D ∧
      c*Real.exp (-3)/16*(D/a) ≤ ⌊D/(8*d)⌋₊*wiener.real (signed 1 2 (√(2*p)+√(2*d)*D)) := by
  obtain ⟨r1,r2⟩ := price_room hd hp ha h.le
  set w := √(2*p)+√(2*d)*D
  have hw0 : 0 ≤ √(2*p) := Real.sqrt_nonneg _
  have hw1 : 0 ≤ √(2*d)*D := by positivity
  have a1 : √(2*p)^2 = 2*p := Real.sq_sqrt (by linarith)
  have hw : w^2/2 ≤ p+3 := by
    have a2 : √(2*d)^2 = 2*d := Real.sq_sqrt (by linarith)
    have a3 : √(2*p)*√(2*d) ≤ 2 := by
      rw [← Real.sqrt_mul (by linarith)]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith⟩
    have a4 : √(2*p)*√(2*d)*D ≤ 2*1 := by gcongr
    have a5 : d*D^2 ≤ 1*1 := by gcongr; linarith; exact pow_le_one₀ hD.le hD1
    calc w^2/2 = √(2*p)^2/2+√(2*p)*√(2*d)*D+√(2*d)^2*D^2/2 := by ring
      _ ≤ p+3 := by rw [a1,a2]; linarith
  have hr : √(1+p) ≤ 1+w := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    calc 1+p ≤ (1+√(2*p))^2 := by nlinarith
      _ ≤ (1+w)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hq : c*(√(1+p)^3*(Real.exp (-3)*Real.exp (-p))) ≤ wiener.real (signed 1 2 w) := by
    refine le_trans ?_ (hj w (by positivity))
    rw [← Real.exp_add]
    gcongr
    linarith
  have h8 : 1 ≤ D/(16*d) := (one_le_div (by positivity)).mpr hDd
  have hn2 : D/(16*d) ≤ ⌊D/(8*d)⌋₊ := by
    have a1 : D/(8*d) < ⌊D/(8*d)⌋₊+1 := Nat.lt_floor_add_one _
    have : D/(16*d) = D/(8*d)/2 := by field_simp; ring
    linarith
  refine ⟨(le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity)),?_⟩
  refine le_trans (le_of_eq ?_) (mul_le_mul hn2 hq (by positivity) (by positivity))
  have e : √(1+p)^3*Real.exp (-p) = d/a := by
    rw [eq_div_iff ha.ne',mul_right_comm,mul_comm _ a,← h,mul_assoc,← Real.exp_add]; simp
  calc c*Real.exp (-3)/16*(D/a) = D/(16*d)*(c*Real.exp (-3)*(d/a)) := by field_simp
    _ = _ := by rw [← e]; ring

/-- **The second sample brings the logarithm back.** The bound η serves for all widths and prices. With probability
at least 1-ε over the first sample every fit l to it is such that, with probability at least 1-ε over the second
sample, for all m the best fit to the second sample with m bins from the cuts of l loses at least the stated amount. -/
theorem second_sample (hε : 0 < ε) : ∃ η > 0, ∀ d p : ℝ, 0 < d → 0 ≤ p → d*Real.exp p ≤ η*√(1+p)^3 →
    ∀ᶠ L : ℝ in atTop, wiener.real {W | ¬∀ l, IsFit d p L W l → wiener.real {V | ∃ m k, IsBestSub L l m V k ∧
      total (risk V 1) k < Real.log (√(1+p)^3/(d*Real.exp p))^(2/3:ℝ)/40*L} ≤ ε} ≤ ε := by
  obtain ⟨c,hc,hj⟩ := jump_chance
  obtain ⟨C1,hC1,hfirst⟩ := first_event
  obtain ⟨C2,hC2,hcross⟩ := cross_bound (e := 1/100) (by norm_num) (by norm_num)
  set K := 2*(C2+1)/ε
  have hK : 0 < K := by positivity
  set θ : ℝ := 1/100
  have hθ : 0 < θ := by norm_num
  set c' := c*Real.exp (-3)/32
  have hc' : 0 < c' := by positivity
  set δ := min (1/2) (min (ε*θ/C1) (ε*θ/2))
  have hδ : 0 < δ := by positivity
  obtain ⟨M0,hM0⟩ := eventually_atTop.mp ((cells_large hδ hc' (max (100^3) ((50*K+1)^2))).and (eventually_ge_atTop 4))
  set η : ℝ := min (1/1000^2) (1/(M0+1)^2)
  refine ⟨η,by positivity,fun d p hd hp hdp => ?_⟩
  have hs : 0 < √(1+p)^3 := by have : 0 < 1+p := by linarith
                               positivity
  set a := d*Real.exp p/√(1+p)^3
  have ha : 0 < a := by positivity
  have haη : a ≤ η := (div_le_iff₀ hs).mpr hdp
  have hae : d*Real.exp p = a*√(1+p)^3 := (div_mul_cancel₀ _ hs.ne').symm
  have ra : 0 < √a := Real.sqrt_pos.mpr ha
  have ra2 : √a^2 = a := Real.sq_sqrt ha.le
  have ra1 : √a ≤ 1/1000 := Real.sqrt_le_iff.mpr ⟨by norm_num,(haη.trans (min_le_left _ _)).trans (by norm_num)⟩
  have ra0 : √a ≤ 1/(M0+1) := Real.sqrt_le_iff.mpr ⟨by positivity,(haη.trans (min_le_right _ _)).trans (by rw [one_div_pow])⟩
  set M := ⌊1/√a⌋₊
  have hM1 : (M:ℝ) ≤ 1/√a := Nat.floor_le (by positivity)
  have hM2 : 1/√a < M+1 := Nat.lt_floor_add_one _
  have hMM : M0 ≤ M := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ ra]; rw [le_div_iff₀ (by positivity)] at ra0; nlinarith
  obtain ⟨⟨b1,b2,b3⟩,b4⟩ := hM0 M hMM
  have M4 : (4:ℝ) ≤ M := by exact_mod_cast b4
  have hM : 0 < M := by omega
  have hM' : (0:ℝ) < M := by linarith
  have hMa : M*√a ≤ 1 := (le_div_iff₀ ra).mp hM1
  -- the scale of the loss
  set T := Real.log M
  have T1 : (100:ℝ)^3 ≤ T := (le_max_left _ _).trans b3
  have T2 : (50*K+1)^2 ≤ T := (le_max_right _ _).trans b3
  have T0 : 0 < T := by linarith
  set u := T^(1/3:ℝ)
  have u0 : 0 < u := by positivity
  have u3 : u^3 = T := by rw [← Real.rpow_natCast,← Real.rpow_mul T0.le]; norm_num
  have u1 : 100 ≤ u := le_of_pow_le_pow_left₀ (n := 3) (by norm_num) u0.le (by rw [u3]; exact T1)
  have uK : K ≤ u^2/50 := by
    have h1 : (50*K)^3 ≤ (u^2)^3 := by
      calc (50*K)^3 ≤ (50*K+1)^4 := by
            have : 0 ≤ 50*K := by positivity
            calc (50*K)^3 ≤ (50*K+1)^3 := pow_le_pow_left₀ this (by linarith) 3
              _ ≤ _ := pow_le_pow_right₀ (by linarith) (by norm_num)
        _ = ((50*K+1)^2)^2 := by ring
        _ ≤ T^2 := pow_le_pow_left₀ (by positivity) T2 2
        _ = _ := by rw [← u3]; ring
    have := le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
    linarith
  have hloss : Real.log (√(1+p)^3/(d*Real.exp p))^(2/3:ℝ)/40 ≤ u^2/16 := by
    have e : √(1+p)^3/(d*Real.exp p) = (1/√a)^2 := by
      rw [div_pow,ra2,one_pow]; simp only [a]; rw [one_div_div]
    have g1 : Real.log (√(1+p)^3/(d*Real.exp p)) ≤ 3*T := by
      rw [e,Real.log_pow]
      have h2 : Real.log (1/√a) ≤ Real.log 2+T := by
        rw [← Real.log_mul two_ne_zero hM'.ne']
        exact Real.log_le_log (by positivity) (by linarith)
      have h4 : 2*Real.log 2 ≤ T := by
        have : Real.log 4 ≤ T := Real.log_le_log (by norm_num) M4
        rwa [show (4:ℝ) = 2^2 by norm_num,Real.log_pow] at this
      push_cast; linarith
    have g0 : 0 ≤ Real.log (√(1+p)^3/(d*Real.exp p)) := by
      rw [e]; exact Real.log_nonneg (one_le_pow₀ (by linarith))
    have g2 : (3:ℝ)^(2/3:ℝ) ≤ 5/2 := by
      refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num) ?_
      rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]; norm_num
    have g3 : T^(2/3:ℝ) = u^2 := by
      simp only [u]; rw [← Real.rpow_natCast,← Real.rpow_mul T0.le]; norm_num
    calc _ ≤ (3*T)^(2/3:ℝ)/40 := by gcongr
      _ = 3^(2/3:ℝ)*u^2/40 := by rw [Real.mul_rpow (by norm_num) T0.le,g3]
      _ ≤ 5/2*u^2/40 := by gcongr
      _ = _ := by ring
  -- the first sample
  set D : ℝ := 1/(2*M)
  have hD : 0 < D := by positivity
  have hD1 : D ≤ 1 := by simp only [D]; rw [div_le_one (by positivity)]; linarith
  have hDd : 16*d ≤ D := by
    obtain ⟨r1,_⟩ := price_room hd hp ha hae.le
    simp only [D]; rw [le_div_iff₀ (by positivity)]
    have : 16*d*(2*M) ≤ 16*(27*a)*(2*M) := by gcongr
    have : a*M ≤ √a := by nlinarith
    linarith
  set v := √(2*p)+√(2*d)*D
  set N := ⌊D/(8*d)⌋₊
  obtain ⟨N1,N2⟩ := first_rate hc hj hd hp ha (haη.trans ((min_le_left _ _).trans (by norm_num))) hae hD hD1 hDd
  set H := ⌈2*u⌉₊
  have H1 : 2*u ≤ H := Nat.le_ceil _
  have H2 : (H:ℝ) ≤ 2*u+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have H3 : 1 ≤ H := by
    have : (1:ℝ) ≤ H := by linarith
    exact_mod_cast this
  have hbad (i : ℕ) : wiener.real (piece H i ⁻¹' (Rough v d M)ᶜ) ≤ δ := by
    refine (rough_miss hM H3 hd N1 i).trans (le_trans ?_ b1)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg (le_trans ?_ N2))) (by positivity)
    have : (M:ℝ) ≤ 1/(M*a) := by
      rw [le_div_iff₀ (by positivity)]
      calc (M:ℝ)*(M*a) = (M*√a)^2 := by rw [mul_pow,ra2]; ring
        _ ≤ 1 := pow_le_one₀ (by positivity) hMa
    calc c'*M ≤ c'*(1/(M*a)) := by gcongr
      _ = _ := by simp only [c',D]; field_simp; norm_num
  filter_upwards [hcross,eventually_ge_atTop (400*u),eventually_ge_atTop d] with L ⟨Y,iY,Y0,mY,hY⟩ hL hdL
  have L0 : 0 < L := by linarith
  have hx : 0 < (L-1)/H := div_pos (by linarith) (by linarith)
  obtain ⟨n,hn⟩ : ∃ n, ⌈(L-1)/H⌉₊ = n+1 := ⟨⌈(L-1)/H⌉₊-1,by have := Nat.ceil_pos.mpr hx; omega⟩
  have hH' : (0:ℝ) < H := by linarith
  have n1 : (n:ℝ)*H+1 < L := by
    have : (n:ℝ) < (L-1)/H := Nat.lt_ceil.mp (by omega)
    rw [lt_div_iff₀ hH'] at this; linarith
  have n2 : L ≤ (n+1)*H+1 := by
    have := Nat.le_ceil ((L-1)/H)
    rw [hn,div_le_iff₀ hH'] at this; push_cast at this; linarith
  have δ1 : δ ≤ 1/2 := min_le_left _ _
  have δ2 : δ ≤ ε*θ/C1 := (min_le_right _ _).trans (min_le_left _ _)
  have δ3 : δ ≤ ε*θ/2 := (min_le_right _ _).trans (min_le_right _ _)
  have good := hfirst (Rough v d M) H δ θ (rough_measurable v d M) H3 δ1 hθ hbad n
  refine (measureReal_mono fun W hW => ?_).trans (good.trans ?_)
  swap
  · rw [div_le_iff₀ hθ]; rw [le_div_iff₀ hC1] at δ2; linarith
  refine fun ⟨G1,G2⟩ => hW fun l hl => ?_
  have hS : (ends l).Countable := (ends_finite l).countable
  have hLS : L ∈ ends l := on_last (wide_on hd hl.1 Subset.rfl) L0
  have dense (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ n) (h3 : piece H i W ∈ Rough v d M) : Dense (ends l) H M i := by
    refine rough_dense hl hM H3 hd hp ?_ le_rfl h3
    have : (i:ℝ)*H ≤ n*H := by gcongr
    linarith
  -- the second sample
  set w := √T
  have hw2 : w^2 = u^3 := by rw [u3]; exact Real.sq_sqrt T0.le
  have hev := hush_event (H := H) hS hM (Real.sqrt_nonneg T) hθ n
  have hYL := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ Y0) iY (K*L)
  have pY : wiener.real {V | K*L ≤ Y V} ≤ ε/2 := by
    refine le_of_mul_le_mul_left ((hYL.trans mY).trans ?_) (show 0 < K*L by positivity)
    have : K*(ε/2) = C2+1 := by simp only [K]; field_simp
    calc C2*L ≤ (C2+1)*L := by gcongr; linarith
      _ = _ := by rw [← this]; ring
  refine (measureReal_mono (s₂ := {V | θ*(n+1) ≤ ∑ j ∈ Finset.range n, hush (ends l) w H M (j+1) V} ∪ {V | K*L ≤ Y V})
    fun V hV => ?_).trans ((measureReal_union_le _ _).trans (show _ ≤ ε by
      have : Real.exp (-(M*(gaussianReal 0 1).real (Ici w)))/θ ≤ ε/2 := by
        rw [div_le_iff₀ hθ]; linarith
      linarith [hev.trans this]))
  by_contra hc2
  simp only [mem_union,mem_ofPred_eq,not_or,not_le] at hc2
  obtain ⟨m,k,⟨k1,k2,k3⟩,k4⟩ := hV
  have hH1 : (1:ℝ) ≤ H := by exact_mod_cast H3
  obtain ⟨σ,s1,s2,s3,s4⟩ := walk_all (W := V) (S := ends l) (h := H) (w := w) (n := n) (L := L)
    (P := fun i => piece H i W ∈ Rough v d M) (Q := fun i => Loud (ends l) w H i V) hH1
    (fun i h1 h2 h3 => by
      obtain ⟨x,hx,g1,g2⟩ := dense i h1 h2 h3 0 (by omega)
      have : (1:ℝ)/(2*M) ≤ 1 := hD1
      simp only [Nat.cast_zero,zero_mul,add_zero,zero_add,one_mul] at g1 g2
      exact ⟨x,hx,g1,by linarith⟩)
    (fun i h1 h2 h3 h4 => h4) hLS n1 n2
  have miss : ∑ j ∈ Finset.range n, (off (piece H (j+1) W ∈ Rough v d M)+off (Loud (ends l) w H (j+1) V)) ≤ 3*θ*(n+1) := by
    have each : ∀ j ∈ Finset.range n, off (piece H (j+1) W ∈ Rough v d M)+off (Loud (ends l) w H (j+1) V) ≤
        2*off (piece H (j+1) W ∈ Rough v d M)+hush (ends l) w H M (j+1) V := by
      intro j hj
      have hj := Finset.mem_range.mp hj
      have g := off_le_hush (S := ends l) (w := w) (H := H) (M := M) (i := j+1) (V := V)
      by_cases hr : piece H (j+1) W ∈ Rough v d M
      · rw [off_true (dense (j+1) (by omega) (by omega) hr)] at g
        linarith [(off_bounds (piece H (j+1) W ∈ Rough v d M)).1]
      · rw [off_false hr]; linarith [(off_bounds (Dense (ends l) H M (j+1))).2]
    refine (Finset.sum_le_sum each).trans ?_
    rw [Finset.sum_add_distrib,← Finset.mul_sum]
    linarith [hc2.1]
  have fin := loss_low (W := V) (S := ends l) u1 H1 H2 n1 n2 hL uK k1 (fun j h1 h2 => k3 j h1 (h2.trans k2)) s1 s2
    (s3.trans (by have := G2.le; simp only [θ] at this; linarith)) (le_trans (by
      rw [hw2]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp only [θ] at miss; linarith) s4) (fun j hj => by
      obtain ⟨d',hd',hj'⟩ := on_wide hj
      exact (hY V d' j hd' hj').trans (by linarith [hc2.2]))
  have := mul_le_mul_of_nonneg_right hloss L0.le
  linarith

/-- **Below half the critical price** ρ·2log(1/d), ρ < 1/2: the loss has the order (log(1/d))^(2/3). -/
theorem second_sample_ratio {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ' : ρ < 1/2) (hε : 0 < ε) : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ L : ℝ in atTop,
    wiener.real {W | ¬∀ l, IsFit d (ρ*(2*Real.log (1/d))) L W l → wiener.real {V | ∃ m k, IsBestSub L l m V k ∧
      total (risk V 1) k < ((1-2*ρ)*Real.log (1/d))^(2/3:ℝ)/40*L} ≤ ε} ≤ ε := by
  obtain ⟨η,hη,h⟩ := second_sample hε
  filter_upwards [price_range (b := 0) (by norm_num) hη,Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with d h1 hd
  have hl : 0 ≤ Real.log (1/d) := Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hd.1).mpr hd.2.le)
  have hp : 0 ≤ ρ*(2*Real.log (1/d)) := by positivity
  filter_upwards [h d _ hd.1 hp (h1 _ hp (by nlinarith)),eventually_ge_atTop 0] with L h2 hL
  refine (measureReal_mono fun W hW => ?_).trans h2
  refine fun hg => hW fun l hl' => (measureReal_mono fun V hV => ?_).trans (hg l hl')
  obtain ⟨m,k,k1,k2⟩ := hV
  refine ⟨m,k,k1,k2.trans_le ?_⟩
  set p := ρ*(2*Real.log (1/d))
  have g : (1-2*ρ)*Real.log (1/d) ≤ Real.log (√(1+p)^3/(d*Real.exp p)) := by
    have e1 : (1:ℝ) ≤ √(1+p)^3 := one_le_pow₀ (Real.one_le_sqrt.mpr (by linarith))
    rw [Real.log_div (by positivity) (mul_pos hd.1 (Real.exp_pos _)).ne',Real.log_mul hd.1.ne' (Real.exp_pos _).ne',Real.log_exp]
    have := Real.log_nonneg e1
    have e2 : Real.log d = -Real.log (1/d) := by rw [one_div,Real.log_inv]; ring
    rw [e2]; simp only [p]; linarith
  have : 0 ≤ (1-2*ρ)*Real.log (1/d) := mul_nonneg (by linarith) hl
  gcongr

/-- **Up to half the critical price and a little above it** the loss exceeds every bound K per unit of length. At the
same prices the best partition from the same cuts has a bounded loss (`DropCuts.drop_cuts`). -/
theorem second_sample_unbounded {b : ℝ} (hb : b < 3/2) (hε : 0 < ε) (K : ℝ) : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ p, 0 ≤ p →
    p ≤ (2*Real.log (1/d))/2+b*Real.log (2*Real.log (1/d)) → ∀ᶠ L : ℝ in atTop,
      wiener.real {W | ¬∀ l, IsFit d p L W l → wiener.real {V | ∃ m k, IsBestSub L l m V k ∧
        total (risk V 1) k < K*L} ≤ ε} ≤ ε := by
  obtain ⟨η,hη,h⟩ := second_sample hε
  have t : Tendsto (fun x : ℝ => x^(2/3:ℝ)/40) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).atTop_div_const (by norm_num)
  obtain ⟨x0,hx0⟩ := eventually_atTop.mp ((t.eventually_ge_atTop K).and (eventually_ge_atTop 0))
  filter_upwards [price_range hb (show 0 < min η (Real.exp (-x0)) by positivity),self_mem_nhdsWithin] with d h1 hd p hp hp'
  have hd : 0 < d := hd
  have h3 := h1 p hp hp'
  have hs : 0 < √(1+p)^3 := by have : 0 < 1+p := by linarith
                               positivity
  filter_upwards [h d p hd hp (h3.trans (by gcongr; exact min_le_left _ _)),eventually_ge_atTop 0] with L h2 hL
  refine (measureReal_mono fun W hW => ?_).trans h2
  refine fun hg => hW fun l hl' => (measureReal_mono fun V hV => ?_).trans (hg l hl')
  obtain ⟨m,k,k1,k2⟩ := hV
  refine ⟨m,k,k1,k2.trans_le ?_⟩
  have g : x0 ≤ Real.log (√(1+p)^3/(d*Real.exp p)) := by
    rw [Real.le_log_iff_exp_le (by positivity),le_div_iff₀ (by positivity)]
    calc Real.exp x0*(d*Real.exp p) ≤ Real.exp x0*(Real.exp (-x0)*√(1+p)^3) := by
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) (Real.exp_pos _).le
          gcongr; exact min_le_right _ _
      _ = _ := by rw [← mul_assoc,← Real.exp_add]; simp
  exact mul_le_mul_of_nonneg_right (hx0 _ g).1 hL

/-- **Example**: the price zero, so that the first sample keeps every cut that helps its fit. For small least widths
some number of bins has a best fit to the second sample, and each of these fits loses more than 100 per unit of length. -/
theorem second_sample_example : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ᶠ L : ℝ in atTop,
    wiener.real {W | ¬∀ l, IsFit d 0 L W l → wiener.real {V | ∃ m k, IsBestSub L l m V k ∧
      total (risk V 1) k < 100*L} ≤ 1/100} ≤ 1/100 ∧
    ∀ W, ∃ l, IsFit d 0 L W l ∧ ∀ V, ∃ k, IsBestSub L l l.length V k := by
  filter_upwards [second_sample_unbounded (b := 0) (by norm_num) (show (0:ℝ) < 1/100 by norm_num) 100,
    Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with d h hd
  have hl : 0 ≤ Real.log (1/d) := Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hd.1).mpr hd.2.le)
  filter_upwards [h 0 le_rfl (by linarith),eventually_ge_atTop d] with L h1 h2
  refine ⟨h1,fun W => ?_⟩
  obtain ⟨l,hl⟩ := DropCuts.exists_fit hd.1 h2 0 W
  exact ⟨l,hl,fun V => exists_bestSub V (wide_on hd.1 hl.1 Subset.rfl)⟩
end OracleCount.SecondSample
