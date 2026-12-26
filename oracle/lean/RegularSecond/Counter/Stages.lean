module
public import RegularSecond.Counter.Dip
public import RegularSecond.Values.Limit

/-! # Choosing the frequencies

An arbitrarily small next wave can still produce a prescribed risk dip.
Choose it late enough that later stages cannot spoil the earlier estimates.
The extra predicate lets the spline bounds be imposed at the same stages. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter
open Values
variable {g h : ℝ → ℝ} {N m n : ℕ}

theorem norm_close (hh : MemLp h 2 unitM) (hg : MemLp g 2 unitM)
    {d : ℝ} (hd : 0 ≤ d) (hcl : ∀ x, |h x - g x| ≤ d) :
    ‖hh.toLp h - hg.toLp g‖ ≤ d := by
  apply le_of_sq_le_sq _ hd
  rw [← MemLp.toLp_sub, norm_sq_toLp]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0:ℝ) 1)
    (f := fun x => (h - g) x ^ 2) (C := d ^ 2) (by simp) fun x _ => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hcl x) 2
  simpa using (le_abs_self _).trans this

abbrev Test := (ℝ → ℝ) → ℝ → ℕ → ℕ → Prop

def Ready (P : Test) := ∀ g : ℝ → ℝ, Good g → ∀ δ > (0:ℝ), ∀ᶠ N : ℕ in atTop,
    ∀ h : ℝ → ℝ, Adm h → (∫ x in Ioc (0:ℝ) 1, (h x - (g x + wk N x))^2) ≤
      (1/(N:ℝ)^5)^2 → P h δ N (size (slopeEnergy g) N)

private structure Fits (P : Test) (s : State) (p : ℕ) (u : ℝ → ℝ) (d : ℝ) (N n : ℕ) : Prop where
  add : u = s.h + wk N
  large : 16 ≤ N
  bigger : 16 * p ≤ N
  fine : 16 * env N ≤ 1 / (p:ℝ)^5
  env_le : 16 * env N ≤ d / 1024
  low : Low u d N n
  test : ∀ h : ℝ → ℝ, Adm h → (∫ x in Ioc (0:ℝ) 1, (h x - u x)^2) ≤
      (1/(N:ℝ)^5)^2 → P h d N n

private structure Seed where
  s : State
  p : ℕ
  pos : 0 < p
  small : ∀ x, |s.h x - 1/4| + s.tol/512 ≤ 1/4096

private def init : Seed :=
  ⟨start, 1, one_pos, fun x => by norm_num [start]⟩

private theorem step {P : Test} (hp : Ready P) (a : Seed) :
    ∃ (b : Seed) (n : ℕ), Link (Fits P a.s a.p) a.s b.s b.p n := by
  let s := a.s
  have hd := s.pos
  have ha := s.good.energy
  have hp0 := a.pos
  have small (x : ℝ) : |s.h x - 1/4| ≤ 1/4096 := by
    have := a.small x; change |s.h x - 1/4| + s.tol/512 ≤ _ at this; linarith
  have hev : ∀ᶠ N : ℕ in atTop, ∃ n, Stage s.h (wk N) s.tol N n ∧
      (Adm (s.h + wk N) → Fits P s a.p (s.h + wk N) s.tol N n) := by
    filter_upwards [eventually_ge_atTop 16, eventually_ge_atTop (16*a.p),
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (1/s.tol),
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (slopeEnergy s.h/s.tol),
      env_tendsto.eventually_le_const (show 0 < s.tol/16384 by positivity),
      env_tendsto.eventually_le_const (show 0 < 1/(a.p:ℝ)^5 /16 by positivity),
      dip s.good small hd, hp _ s.good _ hd] with N hN hB hc he hw hF hlo htest
    have hn : 0 < N := by omega
    have hn' : (1:ℝ) ≤ N := by exact_mod_cast hn
    refine ⟨size (slopeEnergy s.h) N, ⟨lip_waveSlope _ _, ?_, wave_mean _ (by omega) (even_two_mul _),
      hc, Nat.ceil_pos.mpr (by positivity), ?_⟩, fun H =>
        ⟨rfl, hN, hB, by linarith, by linarith, hlo H, htest⟩⟩
    · have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc (0:ℝ) 1)
        (f := fun x => wk N x ^ 2) (C := s.tol ^ 2) (by simp) fun x _ => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [wk_abs hn' x]) 2
      simpa using (le_abs_self _).trans this
    · refine (size_near ha hn).trans ?_
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hd] at he
      nlinarith
  obtain ⟨N, n, hn, ht⟩ := hev.exists
  obtain ⟨t,M,k,H⟩ := s.next (P := Fits P s a.p) ⟨wk N,N,n,hn,ht⟩
  have hm := H.prop.large
  refine ⟨⟨t,M,by omega,?_⟩,k,H⟩
  intro x
  rw [H.prop.add, Pi.add_apply, add_sub_right_comm]
  have h1 := a.small x
  change |s.h x - 1/4| + s.tol/512 ≤ _ at h1
  have h2 := wk_abs (n := M) (by exact_mod_cast (show 1 ≤ M by omega)) x
  linarith [abs_add_le (s.h x - 1/4) (wk M x), H.half, H.prop.env_le]

/-- The low stages persist in the limit, along with tests stable under
a slope perturbation of size N⁻⁵. -/
theorem construct {P : Test} (hp : Ready P) :
    ∃ M : ℕ → ℕ, (∀ i, 16 ≤ M i) ∧ (∀ i, 16 * M i ≤ M (i+1)) ∧
      Adm (series M) ∧ Swings (series M) (fun v d m k =>
        Low v d m k ∧ ∃ e, 0 < e ∧ e ≤ d ∧ P v e m k) := by
  choose nxt cnt h using step hp
  let a : ℕ → Seed := fun i => Nat.rec init (fun _ b => nxt b) i
  let s (i : ℕ) := (a i).s
  let N (i : ℕ) := (a (i+1)).p
  let n (i : ℕ) := cnt (a i)
  have H (i) : Link (Fits P (s i) (a i).p) (s i) (s (i+1)) (N i) (n i) := h (a i)
  have h16 (i) := (H i).prop.large
  have hN (i) : 16 * N i ≤ N (i+1) := (H (i+1)).prop.bigger
  let d (i : ℕ) := (s i).tol
  have d0 (i) : 0 < d i := (s i).pos
  have hd0 : Tendsto d atTop (𝓝 0) := by
    have b (i) : d i ≤ d 0 * (1/2)^i := by
      induction i with
      | zero => simp
      | succ i hi =>
        have ht : d (i+1) ≤ d i / 2 := (H i).half
        rw [pow_succ]; linarith
    exact squeeze_zero (fun i => (d0 i).le) b (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul (d 0))
  let v := series N
  have hm : MemLp v 2 unitM := memLp_of_continuous (series_continuous h16 hN)
  have sums (i : ℕ) (x : ℝ) : (s i).h x = 1/4 + ∑ j ∈ Finset.range i, wk (N j) x := by
    induction i with
    | zero => simp [s, a, init, start]
    | succ i hi => rw [(H i).prop.add, Pi.add_apply, hi, Finset.sum_range_succ, add_assoc]
  have hd (i) : ‖hm.toLp v - (s i).good.memLp.toLp (s i).h‖ ≤ 16 * env (N i) := by
    have hh := env_pos (x := (N i:ℝ)) (by exact_mod_cast (show 1 ≤ N i by have := h16 i; omega))
    exact norm_close _ _ (by positivity) fun x => by rw [sums]; exact series_dist h16 hN i x
  have dist (i) : ‖hm.toLp v - (s i).good.memLp.toLp (s i).h‖ ≤ 2 * d i := by
    refine (hd i).trans ?_
    have : 16 * env (N i) ≤ d i / 1024 := (H i).prop.env_le
    linarith [d0 i]
  have near : ‖hm.toLp v - Values.base‖ ≤ 1/8 := (dist 0).trans (by norm_num [d,s,a,init,start])
  have mean : ∫ x in (0:ℝ)..1, Values.prim v x = 1/8 := by
    have i {u} (hu : MemLp u 2 unitM) : IntervalIntegrable (Values.prim u) volume 0 1 :=
      ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact continuousOn_prim hu)
    have b (j : ℕ) : |(∫ x in (0:ℝ)..1, Values.prim v x) - 1/8| ≤ 2 * d j := by
      rw [← (s j).mean, ← intervalIntegral.integral_sub (i hm) (i (s j).good.memLp)]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
        (f := fun x => Values.prim v x - Values.prim (s j).h x) (C := 2 * d j) fun x hx => by
          rw [uIoc_of_le zero_le_one, mem_Ioc] at hx
          rw [Real.norm_eq_abs]
          exact (prim_diff_le hm (s j).good.memLp ⟨hx.1.le, hx.2⟩).trans (dist j)
      simpa using this
    have := ge_of_tendsto' (by simpa using hd0.const_mul 2) b
    linarith [abs_nonpos_iff.mp this]
  have A := adm_of_near hm near mean
  have en : Tendsto (fun i => slopeEnergy v * n i / (6 * N i ^ 3) - 1) atTop (𝓝 0) := by
    have hh : Tendsto (fun i => (s i).good.memLp.toLp (s i).h) atTop (𝓝 (hm.toLp v)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun i => (norm_sub_rev _ _).le.trans (dist i))
        (by simpa using hd0.const_mul 2)
    have ht : Tendsto (fun i => slopeEnergy (s i).h) atTop (𝓝 (slopeEnergy v)) := by
      rw [slopeEnergy_eq hm]
      exact (hh.norm.pow 2).congr fun i => (slopeEnergy_eq (s i).good.memLp).symm
    have hu : Tendsto (fun i => slopeEnergy (s i).h * n i / (6 * N i ^ 3)) atTop (𝓝 1) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun i => (H i).size) hd0
    have hv := ((tendsto_const_nhds (x := slopeEnergy v)).div ht A.energy.ne').mul hu
    rw [div_self A.energy.ne', one_mul] at hv
    simpa using (hv.congr (f₂ := fun i => slopeEnergy v * n i / (6 * N i ^ 3))
      fun i => by have := (s i).good.energy; simp only [Pi.div_apply]; field_simp).sub_const 1
  refine ⟨N,h16,hN,A,fun ε he => ?_⟩
  obtain ⟨i,h1,h2⟩ := ((hd0.eventually_le_const (show 0 < ε/13 by positivity)).and
    (Metric.tendsto_nhds.mp en ε he)).exists
  rw [Real.dist_eq, sub_zero] at h2
  have hh := H i
  have hi := d0 i
  refine ⟨N i,n i,(one_div_le_one_div_of_le hi (by linarith : d i ≤ ε)).trans hh.large,
    hh.pos,h2.le,13*d i,by positivity,by linarith,?_,d i,hi,by linarith,hh.prop.test v A ?_⟩
  · have htwo : 2 ≤ N i := by have := h16 i; omega
    have hsmall : d i ≤ 1/16 := (s i).tol_le
    have hclose := dist (i+1)
    have htiny : d (i+1) ≤ d i * Values.scale (N i) := hh.tiny
    exact hh.prop.low.robust A (s (i+1)).good.toAdm hi hsmall htwo
      (by nlinarith [scale_le_one htwo]) (hclose.trans (by linarith))
  · have hclose : ‖hm.toLp v - (s (i+1)).good.memLp.toLp (s (i+1)).h‖ ≤ 1 / (N i:ℝ)^5 :=
      (hd (i+1)).trans (H (i+1)).prop.fine
    rw [← MemLp.toLp_sub] at hclose
    have hs := pow_le_pow_left₀ (norm_nonneg _) hclose 2
    rw [norm_sq_toLp] at hs
    exact hs

end OracleCount.RegularSecond.Counter
