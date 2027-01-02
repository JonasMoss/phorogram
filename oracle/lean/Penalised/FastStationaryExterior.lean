module
public import Penalised.FastStationaryTransition
import Mathlib.Tactic

/-! Uniform control outside the union of the moving stationary bands. See oracle/notes/critical-optimum.md, Positive stationary points. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.StationaryExterior
open Real Set MeasureTheory Filter Topology Polynomial StationaryCore StationaryTransition
open scoped Classical

variable {n : ℕ} {f g : ℝ → ℝ} {Y : Fin n → ℝ} {B C : Bins} {e : ℝ × ℝ}
    {a b w h L U l α K M T R γ s D c v m : ℝ}
    {N : ℕ → ℕ} {V W A : ℕ → ℝ}

variable {x y q b₀ : ℝ} {P Q : Polynomial ℝ} {k : ℕ} {u : ℕ → ℝ}
    {fit : (i : ℕ) → (Fin (N i) → ℝ) → Bins} {Z : ℕ → ℝ}

def critical (P : Polynomial ℝ) :=
  P.derivative.roots.toFinset.filter (fun z => z ∈ Icc (0:ℝ) 1)

def width (P : Polynomial ℝ) (x q : ℝ) :=
  root (P.derivative.rootMultiplicity x) q ^ 3

def outside (P : Polynomial ℝ) (q y : ℝ) :=
  ∀ x ∈ critical P, width P x q ≤ |y-x|

theorem local_bound (hq : 0 < q) (hd : P.derivative = (X-Polynomial.C x)^k*Q)
    (hb : b₀ * root k q ^ 3 < Q.eval y ^ 2)
    (hy : k = 0 ∨ root k q ^ 3 ≤ |y-x|) :
    b₀*q^3 < P.derivative.eval y ^ 2 := by
  have hr : 0 < root k q := by unfold root; positivity
  have hw : (root k q ^ 3)^(2*k) ≤ |y-x|^(2*k) := by
    rcases hy with h|h
    · simp [h]
    exact pow_le_pow_left₀ (by positivity) h _
  have he : q^3 = root k q ^ 3 * (root k q ^ 3)^(2*k) := by
    calc
      _ = (root k q ^ (2*k+1))^3 := by rw [(identity hq k).1]
      _ = _ := by rw [← pow_mul,mul_comm (2*k+1),pow_mul,pow_succ']
  rw [he,← mul_assoc]
  refine (mul_lt_mul_of_pos_right hb (by positivity : 0 < (root k q ^ 3)^(2*k))).trans_le
    ((mul_le_mul_of_nonneg_left hw (sq_nonneg _)).trans_eq ?_)
  rw [hd,eval_mul,eval_pow,eval_sub,eval_X,eval_C,mul_pow,mul_comm 2 k,pow_mul,← abs_pow,
    sq_abs,mul_comm]

theorem exterior (hd : P.derivative ≠ 0) (hu : Tendsto u atTop (𝓝 0))
    (hq : ∀ᶠ i in atTop, 0 < u i) (b₀ : ℝ) :
    ∀ᶠ i in atTop, ∀ y ∈ Icc (0:ℝ) 1, outside P (u i) y →
      b₀ * (u i)^3 < P.derivative.eval y ^ 2 := by
  refine isCompact_Icc.induction_on
    (p := fun s => ∀ᶠ i in atTop, ∀ y ∈ s, outside P (u i) y →
      b₀ * (u i)^3 < P.derivative.eval y ^ 2) ?_ ?_ ?_ ?_
  · simp
  · exact fun _ _ h ht => ht.mono fun _ hi y hy => hi y (h hy)
  · intro s t hs ht
    filter_upwards [hs,ht] with i h₁ h₂ y hy
    exact hy.elim (h₁ y) (h₂ y)
  intro x hx
  let k := P.derivative.rootMultiplicity x
  obtain ⟨Q,hQ,hne⟩ := P.derivative.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hd x
  have hn : Q.eval x ≠ 0 := fun h => hne (dvd_iff_isRoot.mpr h)
  let c := Q.eval x ^ 2 / 2
  have hc : 0 < c := half_pos (sq_pos_of_ne_zero hn)
  have hc' : c < Q.eval x ^ 2 := half_lt_self (sq_pos_of_ne_zero hn)
  have hf : Continuous (fun y => Q.eval y ^ 2) := Q.continuous.pow 2
  refine ⟨{y | c < Q.eval y ^ 2},mem_nhdsWithin_of_mem_nhds
    ((hf.tendsto x) (lt_mem_nhds hc')),?_⟩
  have ht := ((root_zero k hu).pow 3).const_mul b₀
  norm_num at ht
  filter_upwards [hq,ht.eventually (gt_mem_nhds hc)] with i hi ht' y hy h
  refine local_bound (k:=k) hi hQ (ht'.trans hy) ?_
  by_cases hz : P.derivative.IsRoot x
  · exact Or.inr (h x (Finset.mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((mem_roots hd).mpr hz),hx⟩))
  exact Or.inl (rootMultiplicity_eq_zero hz)


/-- At all prices above the transition with price ratio tending to one, discard
the union of the bands at the expense of a negligible sum of full bin losses.
Off the bands the squared derivative dominates every fixed multiple of q³. -/
theorem discard (r : LocateBudget.Row N V W A Z f α fit) (hf : H1Density f)
    (hp : ∀ y ∈ Icc (0:ℝ) 1, 0 < f y)
    (hP : ∀ y ∈ Icc (0:ℝ) 1, f y = P.eval y) (hd : P.derivative ≠ 0)
    (hg : 0 ≤ γ) (hz : Tendsto (LocateProbe.offset Z V) atTop atTop) :
    let q := intensity Z V
    Tendsto (fun i => (∑ x ∈ critical P, StationaryMean.mean f γ (W i) (fit i)
      (band x (width P x (q i)))) / (1 + ScanBlocks.rare (LocatePrice.correction Z V i)))
      atTop (𝓝 0) ∧
    ∀ b₀ : ℝ, ∀ᶠ i in atTop, ∀ y ∈ Icc (0:ℝ) 1, outside P (q i) y →
      b₀ * (q i)^3 < P.derivative.eval y ^ 2 := by
  intro q
  obtain ⟨hu,hq,he⟩ := intensity_limit r.reg.level hz
  constructor
  · let F := fun x i => StationaryMean.mean f γ (W i) (fit i)
      (band x (width P x (q i))) / (V i*q i)
    have hm : ∀ x ∈ critical P, Tendsto (F x) atTop (𝓝 0) := by
      intro x hx
      exact (moving r hf hp hP hg (Finset.mem_filter.mp hx).2
        (P.derivative.pow_rootMultiplicity_dvd x) hu hq).1
    have ht := tendsto_finsetSum (f:=F) (a:=fun _ => (0:ℝ)) (critical P) hm
    rw [Finset.sum_const_zero] at ht
    refine ht.congr' ?_
    filter_upwards [he] with i hi
    unfold F
    rw [← Finset.sum_div,← hi]
  refine fun b₀ => exterior hd hu ?_ b₀
  filter_upwards [hq,r.reg.level.eventually (eventually_gt_atTop 0)] with i hi hL
  exact pos_of_mul_pos_right (zero_lt_one.trans_le hi) hL.le

end OracleCount.Penalised.Extreme.Fast.StationaryExterior
