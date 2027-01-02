module

public import GridH1.ArithmeticTail
public import GridH1.WidePath
public import GridH1.NoEmpty
public import GridMiddle.Band

/-! On a single event only rationally resonant bins contribute beyond
the per-bin allowance and the charge for steep windows. -/
open MeasureTheory Set Real
open scoped Classical ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open GridFine GridMiddle SharpRisk
/-- Enough phases for a polynomial union over positions, counts and directions. -/
def arithmeticBudget (n : ℕ) (c : ℝ) : ℕ := ⌈10*log n/log c⌉₊

theorem arithmetic_slack {M ε c : ℝ} {n G Q : ℕ}
    (hM : 0 < M) (hc : 1 < c) (hε : 0 < ε) (hn : 1 ≤ n)
    (hN : 24*M/ε ≤ n) (hs : G ≤ n^2) (hq : Q ≤ G) :
    M*√n*(2*Q*((G:ℝ)+1)^2*(n+1)) / c^arithmeticBudget n c ≤ ε := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have hc0 : 0 < c := by linarith
  have hk : (n:ℝ)^10 ≤ c^arithmeticBudget n c := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
    norm_num
    exact (div_le_iff₀ (log_pos hc)).mp (Nat.le_ceil _)
  have hq' : (Q:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast hq.trans hs
  have hp : (n:ℝ)/c^arithmeticBudget n c ≤ 1/(n:ℝ)^9 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_succ']
    exact hk
  refine le_trans ?_ (polynomial_slack hM hε hn hN hs hp)
  calc
    _ ≤ M*√n*((2*n+1)*n*((G:ℝ)+1)^2*(n+1)) / c^arithmeticBudget n c := by
      gcongr M*√n*(?_*_ * _) / _
      nlinarith
    _ = _ := by ring


variable {f g : ℝ → ℝ} {d : Walker} {c₁ c₂ A B a b : ℝ}
  {m l r t : ℕ} {s : ℕ → ℕ} {P : Bins}

/-- A finite-sample bound with all dependence on the size of the grid explicit. -/
theorem arithmetic_visits (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) :
    ∃ c S₀ M : ℝ, 1 < c ∧ 1 ≤ S₀ ∧ 1 ≤ M ∧ ∀ {f g : ℝ → ℝ}, Dens f g →
    ∀ d : Walker, Clock d.τ d.n d.G c₁ c₂ → 0 < d.Q → (d.σ = 1 ∨ d.σ = -1) →
      0 < d.h → d.h ≤ 1/4 → 32 ≤ d.h*d.Q →
      1 ≤ d.h*√((d.Q:ℝ)/((d.n:ℝ)/d.G)) → S₀ ≤ √((d.n:ℝ)/d.G)*√(d.Q:ℝ) →
      d.a ≤ √((d.n:ℝ)/d.G)*√(d.Q:ℝ) → d.c = ENNReal.ofReal c →
      d.GoodAt c₁ c₂ 0 ∧ ∀ t : ℕ,
      (iidLaw (densLaw f) d.n).real {X | ¬ FewVisits d f X t} ≤
        M*√d.n*(2*d.Q*((d.G:ℝ)+1)^2*(d.n+1)) / c^t := by
  obtain ⟨c,T,hc,hT,h⟩ := arithmetic_reward c₁ c₂ hc₁ hc₂
  obtain ⟨M,hM,tail⟩ := visits_tail
  refine ⟨c,T,M,hc,hT,hM,?_⟩
  intro f g hf d clk hq hσ hh hh' h32 hμ ht ha he
  have good := fun v => h d v clk hq hσ hh hh' h32 hμ ht ha he
  refine ⟨good 0 ?_,tail hf clk hc he good⟩
  rintro ⟨q,p,hq1,_,hp,hbad⟩
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq1
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  rw [zero_mul,zero_sub,abs_neg,abs_of_nonneg (Nat.cast_nonneg p)] at hbad
  have hge := h32.trans (le_mul_of_one_le_left (by linarith) hq')
  exact (lt_div_iff₀ (by linarith)).mp hbad |>.not_ge
    (hge.trans (le_mul_of_one_le_left (by linarith) hp'))

def resonantSites (d : Walker) (X : Fin d.n → ℝ) (P : Bins) (g : ℝ → ℝ)
    (A B a : ℝ) (m : ℕ) (s : ℕ → ℕ) (radius : ℝ) : ℝ :=
  ∑ i ∈ (fullIndices X d.G m s).filter (fun i =>
      BadHeight d.h d.Q (binRate X d.G (s i) (s (i+1)))),
    ((slopeSites X P g A B a d.G (s i) (s (i+1)) d.Q radius).card:ℝ)

theorem FewVisits.slope (hf : Dens f g) (hd : d.GoodAt c₁ c₂ 0)
    (hτ : Agrees f d.G d.τ l r) (hda : d.a = √((d.n:ℝ)/d.G)*√(d.Q:ℝ))
    {X : Fin d.n → ℝ} (visits : FewVisits d f X t)
    (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hc : Counted f d.G X)
    (seq : GridSeq P d.G m s) (fit : GridFit f X d.G P)
    (hloc : ∀ u v, wideEligible g A B a d.G u v → l ≤ u ∧ v ≤ r) (hb : 4*b ≤ d.a)
    (ha : a ≠ 0) (hσ : d.σ = if 0 < a then 1 else -1)
    (hh : d.h ≤ |a|/4*(d.n/d.G^2*(d.Q:ℝ)^2)) :
    slopeCount X P g A B a d.G m s d.Q (4*b) ≤
      resonantSites d X P g A B a m s (4*b) +
      (2*(t:ℝ)+6)*d.Q*m + 2*(d.Q*(d.n*lossOf f X P)) := by
  let sel (u v : ℕ) := ¬ BadHeight d.h d.Q (binRate X d.G u v)
  let N (u v : ℕ) := wideEligible g A B a d.G u v ∧ sel u v
  have bound (dir : Bool) : rewarded d N X (times f X) m s dir ≤ m*(d.Q*t) := by
    unfold rewarded
    refine (Finset.sum_le_sum (g := fun _ => d.Q*t) ?_).trans_eq (by simp)
    intro i hi
    have hi' := Finset.mem_range.mp hi
    split
    · next h =>
      obtain ⟨h₁,h₂⟩ := hloc _ _ h.1
      have safe := safe_of_slope hf fit hd.clock.npos hd.clock.gpos hd.qpos ha hσ hh
        (seq.mem i hi') h.1.2.2
      exact visits _ _ (seq.lt i hi') ((seq.le_of_le hi' le_rfl).trans_eq seq.last)
        (fun j hj hj' => hτ j (h₁.trans hj) (hj'.trans h₂)) safe h.2 dir
    · exact Nat.zero_le _
  have hs := slope_rewarded_selected sel hf hd hτ hda hx hc seq fit hloc hb
  unfold slopeCount
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun i =>
    BadHeight d.h d.Q (binRate X d.G (s i) (s (i+1))))]
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr (bound true)
  have h₂ := Nat.cast_le (α := ℝ) |>.mpr (bound false)
  push_cast at h₁ h₂
  dsimp only [resonantSites,N,sel] at *
  conv_rhs => rw [add_assoc]
  refine add_le_add le_rfl (le_trans ?_ (le_trans hs ?_))
  · apply le_of_eq
    congr 2
  linarith only [h₁,h₂]

/-- The only uncharged sites are in explicit dyadic denominator bands. -/
theorem bad_band {h ν u : ℝ} {Q : ℕ} (hh : 0 < h) (hv : 0 < ν) (hq : 0 < Q)
    (bad : BadHeight h Q u) :
    ∃ j : ℕ, let R := (2:ℝ)^j
             R ≤ 4/h ∧ band ν R (64/(ν*R^2*(h*Q))) u := by
  obtain ⟨r,p,hr,hr',_,hu⟩ := bad
  let j := Nat.log 2 r
  let R := (2:ℝ)^j
  have h1 : R ≤ r := by
    unfold R j
    exact_mod_cast Nat.pow_log_le_self 2 (show r ≠ 0 by omega)
  have h2 : (r:ℝ) < 2*R := by
    have ht := Nat.lt_pow_succ_log_self (b := 2) (by decide) r
    rw [pow_succ,mul_comm] at ht
    unfold R j
    exact_mod_cast ht
  have hR : 0 < R := by unfold R; positivity
  have hr0 : 0 < (r:ℝ) := by exact_mod_cast hr
  refine ⟨j,h1.trans hr',r,p,hr,h1,h2,?_⟩
  calc
    _ = |u*r-p|/(ν*r) := by
      rw [show u/ν-p/(ν*r) = (u*r-p)/(ν*r) by field_simp,abs_div,abs_of_pos (by positivity : 0 < ν*r)]
    _ ≤ 32/(r*(h*Q))/(ν*r) := div_le_div_of_nonneg_right hu.le (by positivity)
    _ = 64/(ν*(r:ℝ)^2*(h*Q))/2 := by field_simp; ring
    _ ≤ 64/(ν*R^2*(h*Q))/2 := by gcongr

/-- At critical scale, charge all nonresonant sites to occupied bins and
the scaled loss. The loss is paid once, regardless of the bin count. -/
theorem FewVisits.critical {c D : ℝ} (hf : Dens f g) (hd : d.GoodAt c₁ c₂ 0)
    (hτ : Agrees f d.G d.τ l r) (hda : d.a = √((d.n:ℝ)/d.G)*√(d.Q:ℝ))
    {X : Fin d.n → ℝ} (visits : FewVisits d f X t)
    (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1) (hc : Counted f d.G X)
    (seq : GridSeq P d.G m s) (fit : GridFit f X d.G P)
    (hne : ∀ u v w, (u,v) ∈ P → (v,w) ∈ P → 0 < sampleMass X u v ∨ 0 < sampleMass X v w)
    (hloc : ∀ u v, wideEligible g A B a d.G u v → l ≤ u ∧ v ≤ r)
    (ha : a ≠ 0) (hσ : d.σ = if 0 < a then 1 else -1)
    (hh : d.h ≤ |a|/4*(d.n/d.G^2*(d.Q:ℝ)^2))
    (supply : SlopeSupply X f g d.G A B a c D)
    (hd1 : 1 ≤ D) (large : D^4 ≤ (d.n:ℝ)^(1/3:ℝ))
    (lo : d.n^3 ≤ d.G^4) (up : d.G ≤ d.n^2)
    (hb : 4*(D*√((d.n:ℝ)/d.G*criticalSize d.n d.G)) ≤ d.a) :
    let q := criticalSize d.n d.G
    let radius := 4*(D*√((d.n:ℝ)/d.G*q))
    c*D*q*gridOrder d.n d.G ≤ (16*D*q+2*d.Q)*occupied X P +
      (resonantSites d X P g A B a m s radius +
        (2*(t:ℝ)+6)*d.Q*(2*occupied X P+1) + 2*(d.Q*(d.n*lossOf f X P))) := by
  have h := visits.slope hf hd hτ hda hx hc seq fit hloc hb ha hσ hh
  have hm : (m:ℝ) ≤ 2*occupied X P+1 := by exact_mod_cast seq_le_twice seq hd.clock.gpos X hne
  refine (supply.critical hd1 hd.clock.npos large lo up P fit seq d.Q).trans ?_
  exact add_le_add le_rfl (h.trans (by gcongr))

end OracleCount.GridH1
