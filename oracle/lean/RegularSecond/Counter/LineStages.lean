module
public import RegularSecond.Counter.LineBase
public import RegularSecond.Counter.LineRegularBound
public import RegularSecond.LineValues.Chain

/-! # Choosing the line frequencies

Stay within a small uniform neighbourhood of a compactly supported base
density on the interval where it is affine. The amplitude budget controls
both the function and its slope throughout the construction. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Counter
open LineValues
variable {ψ g v : ℝ → ℝ} {A K : ℝ}

theorem Bump.bdd (hb : Bump ψ) : Bdd ψ (deriv ψ) (1/2) := by
  have h (x : ℝ) (hx : 1/2 < |x|) : x ∉ Icc (1/4:ℝ) (1/2) := by
    intro h
    rw [abs_of_nonneg (by linarith [h.1] : 0 ≤ x)] at hx
    exact hx.not_ge h.2
  exact ⟨fun x => (hb.smooth.differentiable (by simp) x).hasDerivAt,
    (contDiff_infty_iff_deriv.mp hb.smooth).2.continuous, fun x hx => hb.supp x (h x hx),
    fun x hx => hb.deriv_zero.1 x (h x hx)⟩

def WaveDip (ψ : ℝ → ℝ) (A : ℝ) : Prop :=
  ∀ g v : ℝ → ℝ, Smooth g v → 0 < (∫ x, v x ^ 2) →
    (∀ x ∈ Icc (1/4:ℝ) (1/2), |v x + A| ≤ A/16) → ∀ d > (0:ℝ),
    ∀ᶠ N : ℕ in atTop, Low (rough (g + inc ψ N) (Values.size (∫ x, v x ^ 2) N)) d N

private structure Background (A K : ℝ) where
  g : ℝ → ℝ
  v : ℝ → ℝ
  hg : Smooth g v
  d : ℝ
  pos : 0 < d
  le : d ≤ 1/4
  near : ∀ x ∈ Icc (1/4:ℝ) (1/2), |v x + A| + d ≤ A/16 ∧ d ≤ g x
  nonneg : ∀ x, 0 ≤ g x
  p : ℕ
  p2 : 2 ≤ p
  cap : ℝ
  cap0 : 0 < cap

private theorem Background.energy (s : Background A K) (hA : 0 < A) :
    0 < ∫ x, s.v x ^ 2 := by
  obtain ⟨R,_,hr⟩ := s.hg.supp
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 1/4)
    (s.hg.cont'.pow 2) ?_ (fun x => sq_nonneg _) ?_
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -R) (b := R)) fun x hx => ?_
    by_contra hc
    have ha : R < |x| := lt_of_not_ge fun h => hc (abs_le.mp h)
    exact hx (by simp [hr x ha])
  · have h := (s.near (1/4) (by norm_num)).1
    exact pow_ne_zero 2 (show s.v (1/4) ≠ 0 by
      linarith [s.pos, le_abs_self (s.v (1/4) + A)])

private structure Next (ψ : ℝ → ℝ) (s t : Background A K) (n : ℕ) : Prop where
  large : 16 ≤ t.p
  bigger : 16 * s.p ≤ t.p
  tiny : K * env t.p ≤ s.cap
  half : t.d ≤ s.d/2
  cap : t.cap ≤ s.d * LineValues.scale t.p / 2
  add : t.g = s.g + inc ψ t.p
  deriv : t.v = s.v + incD ψ t.p
  pos : 0 < n
  size : |(∫ x, s.v x ^ 2) * n / (6 * t.p ^ 3) - 1| ≤ s.d
  low : Low (rough t.g n) s.d t.p

private theorem next_wave (hb : Bump ψ) (hp : WaveDip ψ A) (hA : 0 < A)
    (s : Background A K) : ∃ t n, Next ψ s t n := by
  have hd := s.pos
  have hE := s.energy hA
  have hnear (x) (hx : x ∈ Icc (1/4:ℝ) (1/2)) : |s.v x + A| ≤ A/16 :=
    by linarith [(s.near x hx).1]
  obtain ⟨C,hC,hbnd⟩ := hb.inc_bound
  obtain ⟨N,hN,hbig,hk,hs,he,hl⟩ := ((eventually_ge_atTop 16).and
    ((eventually_ge_atTop (16 * s.p)).and
    (((env_tendsto.const_mul K).eventually_le_const
      (by simpa using s.cap0 : K * 0 < s.cap)).and
    (((env_tendsto.const_mul C).eventually_le_const
      (by simp [hd] : C * 0 < s.d/2)).and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop ((∫ x, s.v x ^ 2) / s.d)).and
      (hp _ _ s.hg hE hnear _ hd)))))).exists
  have hn : 0 < N := by omega
  have ht := LineValues.scale_pos (show 2 ≤ N by omega)
  obtain ⟨hsm,-,hz⟩ := hb.facts N
  have h₁ (x) := (hbnd N hN x).1.trans hs
  have h₂ (x) := (hbnd N hN x).2.trans hs
  have hn' (x) (hx : x ∈ Icc (1/4:ℝ) (1/2)) :
      |(s.v + incD ψ N) x + A| + s.d/2 ≤ A/16 ∧ s.d/2 ≤ (s.g + inc ψ N) x := by
    simp only [Pi.add_apply, add_right_comm (s.v x) _ A]
    obtain ⟨hu,hv⟩ := s.near x hx
    constructor
    · linarith [abs_add_le (s.v x + A) (incD ψ N x),h₂ x]
    · linarith [(abs_le.mp (h₁ x)).1]
  have hnn (x) : 0 ≤ (s.g + inc ψ N) x := by
    by_cases hx : x ∈ Icc (1/4:ℝ) (1/2)
    · exact (half_pos hd).le.trans (hn' x hx).2
    simp only [Pi.add_apply, (hz x hx).1, add_zero]; exact s.nonneg x
  refine ⟨⟨s.g + inc ψ N, s.v + incD ψ N, s.hg.add hsm, s.d/2, half_pos hd,
    by linarith [s.le],hn',hnn,N,by omega,s.d * LineValues.scale N/2,by positivity⟩,
    Values.size (∫ x, s.v x ^ 2) N, hN,hbig,hk,le_rfl,le_rfl,rfl,rfl,
    Nat.ceil_pos.mpr (by positivity),?_,hl⟩
  refine (Values.size_near hE hn).trans ?_
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hd] at he
  nlinarith

def part (g : ℝ → ℝ) (r : ℝ → ℝ) (N : ℕ → ℕ) (i : ℕ) (x : ℝ) : ℝ :=
  g x + ∑ j ∈ Finset.range i, inc r (N j) x

def partialEnergy (v ψ : ℝ → ℝ) (N : ℕ → ℕ) (i : ℕ) : ℝ :=
  ∫ x, (v x + ∑ j ∈ Finset.range i, incD ψ (N j) x)^2

structure Construction (g v ψ : ℝ → ℝ) (K : ℝ) (N n : ℕ → ℕ) (d : ℕ → ℝ) : Prop where
  large : ∀ i, 16 ≤ N i
  bigger : ∀ i, 16 * N i ≤ N (i+1)
  nonneg : ∀ i x, 0 ≤ part g ψ N i x
  pos : ∀ i, 0 < n i
  tiny : ∀ i, K * env (N (i+1)) ≤ d i * LineValues.scale (N i) / 2
  dpos : ∀ i, 0 < d i
  dle : ∀ i, d i ≤ 1/4
  lim : Tendsto d atTop (𝓝 0)
  size : ∀ i, |partialEnergy v ψ N i * n i / (6 * N i ^ 3) - 1| ≤ d i
  low : ∀ i, Low (rough (part g ψ N (i+1)) (n i)) (d i) (N i)

/-- Successively insert resonant waves without destroying the strict
negative slope on the support of the bump. -/
theorem make (hb : Bump ψ) (hp : WaveDip ψ A) (hA : 0 < A)
    (hg : Smooth g v) (hbase : ∀ x ∈ Icc (1/4:ℝ) (1/2), v x = -A ∧ A ≤ g x)
    (hpos : ∀ x, 0 ≤ g x) (K : ℝ) : ∃ N n d, Construction g v ψ K N n d := by
  have hnear (x) (hx : x ∈ Icc (1/4:ℝ) (1/2)) :
      |v x + A| + min (A/16) (1/4) ≤ A/16 ∧ min (A/16) (1/4) ≤ g x := by
    rw [(hbase x hx).1, neg_add_cancel, abs_zero, zero_add]
    exact ⟨min_le_left _ _, (min_le_left _ _).trans (by linarith [(hbase x hx).2])⟩
  let init : Background A K :=
    ⟨g,v,hg,_,by positivity,min_le_right _ _,hnear,hpos,2,le_rfl,1,one_pos⟩
  choose nxt cnt h using next_wave (K := K) hb hp hA
  let s (i : ℕ) : Background A K := Nat.rec (motive := fun _ => Background A K) init (fun _ b => nxt b) i
  let N (i : ℕ) := (s (i+1)).p
  let n (i : ℕ) := cnt (s i)
  let d (i : ℕ) := (s i).d
  have H (i) : Next ψ (s i) (s (i+1)) (n i) := h (s i)
  have ef (i) : part g ψ N i = (s i).g := by
    funext x
    induction i with
    | zero => simp [part,s,init]
    | succ i hi =>
      rw [(H i).add, Pi.add_apply, ← hi]
      simp only [part, Finset.sum_range_succ, ← add_assoc]; rfl
  have ev (i : ℕ) : partialEnergy v ψ N i = ∫ x, (s i).v x ^ 2 := by
    have e (x : ℝ) : v x + ∑ j ∈ Finset.range i, incD ψ (N j) x = (s i).v x := by
      induction i with
      | zero => simp [s,init]
      | succ i hi => rw [(H i).deriv, Pi.add_apply, Finset.sum_range_succ, ← add_assoc, hi]
    simp only [partialEnergy, e]
  refine ⟨N,n,d,fun i => (H i).large,fun i => (H (i+1)).bigger, fun i => ?_,
    fun i => (H i).pos,fun i => (H (i+1)).tiny.trans (H i).cap,
    fun i => (s i).pos, fun i => (s i).le, ?_, fun i => ?_, fun i => ?_⟩
  · rw [ef]; exact (s i).nonneg
  · have b (i) : d i ≤ d 0 * (1/2)^i := by
      induction i with
      | zero => simp
      | succ i hi =>
        have ht : d (i+1) ≤ d i / 2 := (H i).half
        rw [pow_succ]; linarith
    exact squeeze_zero (fun i => (s i).pos.le) b (by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).const_mul (d 0))
  · rw [ev]; exact (H i).size
  · rw [ef]; exact (H i).low


end OracleCount.RegularSecond.Counter
