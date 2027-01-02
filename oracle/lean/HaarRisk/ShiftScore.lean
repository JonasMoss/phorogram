module
public import HaarRisk.ShiftMove
public import HaarRisk.ShiftGrid
import Mathlib.Tactic

/-! One deterministic balanced tree serves all origins in a short window. Its band score is
at most n times the loss of any keep-or-drop estimator on any of these grids, up to a
constant and a price for observations near the edges. -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk

variable {f g : ℝ → ℝ} {m a b c M B s w D θ : ℝ} {n J : ℕ} {X : Fin n → ℝ}

/-- The points s+kw, with the first and last cell stretched to 0 and 1. -/
def netPts (s w : ℝ) (q k : ℕ) : ℝ := if k = 0 then 0 else if k < q then s+k*w else 1

theorem netPts_gaps (hJ : 2 ≤ J) (hw : w = 1/2^J) (h0 : 0 ≤ s) (hs : s < w) :
    Gaps (netPts s w (2^J-1)) w 0 (2^J-1) := by
  have h4 : 4 ≤ 2^J := by
    calc 4 = 2^2 := rfl
      _ ≤ 2^J := Nat.pow_le_pow_right (by norm_num) hJ
  have hq : ((2^J-1 : ℕ):ℝ)*w = 1-w := by
    rw [Nat.cast_sub (by omega), hw]; push_cast; field_simp
  intro k _ hk
  rw [zero_add] at hk
  unfold netPts
  rw [ite_eq_right (by omega : k+1 ≠ 0)]
  by_cases hk0 : k = 0
  · subst hk0
    rw [ite_eq_left rfl, ite_eq_left (by omega)]
    push_cast
    constructor <;> linarith
  rw [ite_eq_right hk0, ite_eq_left hk]
  by_cases hk1 : k+1 < 2^J-1
  · rw [ite_eq_left hk1]
    push_cast
    constructor <;> linarith
  · rw [ite_eq_right hk1]
    have : ((k+1 : ℕ):ℝ)*w = 1-w := by rw [← hq]; congr 2; omega
    push_cast at this
    constructor <;> linarith

/-- The tree of the net point s: a balanced top, then d halvings of each cell. -/
def netTree (s w : ℝ) (J d : ℕ) : Tree := gridTree (netPts s w (2^J-1)) d (2^J-1) 0 (2^J-1)

private theorem ends {q : ℕ} (hq : 1 ≤ q) : netPts s w q 0 = 0 ∧ netPts s w q (0+q) = 1 := by
  unfold netPts
  constructor
  · simp
  · rw [zero_add, ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem top_card (hJ : 2 ≤ J) : 3 ≤ 2^J-1 := by
  have : 2^2 ≤ 2^J := Nat.pow_le_pow_right (by norm_num) hJ
  omega

theorem netTree_valid (hJ : 2 ≤ J) (hw : w = 1/2^J) (h0 : 0 ≤ s) (hs : s < w) (d : ℕ) :
    (netTree s w J d).Valid (1/5) 0 1 := by
  have hq := top_card hJ
  have h := gridTree_valid (by rw [hw]; positivity) d (2^J-1) (by omega) (by omega)
    (netPts_gaps hJ hw h0 hs)
  rwa [(ends (by omega)).1, (ends (by omega)).2] at h

theorem netTree_fine (hJ : 2 ≤ J) (hw : w = 1/2^J) (h0 : 0 ≤ s) (hs : s < w) (hm : 0 < m)
    {d : ℕ} (hd : m*(2*w) ≤ 2^d*a) : (netTree s w J d).Fine m a 0 1 := by
  have hq := top_card hJ
  have h := gridTree_fine (by rw [hw]; positivity) hm hd (2^J-1) (by omega) (by omega)
    (netPts_gaps hJ hw h0 hs)
  rwa [(ends (by omega)).1, (ends (by omega)).2] at h

/-- Constant and price in the comparison. -/
def netConst (B M a c : ℝ) (d : ℕ) : ℝ := 8*M*c/a + 2^d*(2*B^2 + 4*√M/√a*B)
def netPrice (M a : ℝ) (d : ℕ) : ℝ := d*(4*√M/√a)

theorem net_score (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) (hB : ∀ x, f x ≤ B)
    (hM : 0 ≤ M) (ha : 0 < a) (hm : 1 ≤ m) (hmn : m^3 = n)
    (hJ : 2 ≤ J) (hw : w = 1/2^J) (hb : b < m*(2*w)) (hc : m*w ≤ c)
    (h0 : 0 ≤ s) (hs : s < w) (hD : D = w/n) (d : ℕ)
    {z : ℤ} (hz0 : s ≤ θ - z*w) (hz1 : θ - z*w ≤ s+D) (hzw : θ - z*w < w)
    (hX : KeepOrDrop θ X g) (hg : IntervalIntegrable g volume 0 1)
    (hg2 : IntervalIntegrable (fun x => (f x - g x)^2) volume 0 1) :
    (netTree s w J d).score f m a b M X 0 1 ≤ n * (∫ x in (0:ℝ)..1, (f x - g x)^2) +
      netConst B M a c d + netPrice M a d * (∑ i, crosses s (w/2^d) D (X i)) / m := by
  have hm0 : 0 < m := by linarith
  have hn : (0:ℝ) < n := hmn ▸ pow_pos hm0 3
  have hw0 : 0 < w := by rw [hw]; positivity
  have hB0 : 0 ≤ B := (hf0 0).trans (hB 0)
  have hq3 := top_card hJ
  have hgap := netPts_gaps hJ hw h0 hs
  set q := 2^J-1 with hqdef
  have hq : (q:ℝ)*w = 1-w := by
    rw [hqdef, Nat.cast_sub Nat.one_le_two_pow, hw]; push_cast; field_simp
  set p := netPts s w q with hp
  let S (l r : ℝ) := (bisect d l r).score f m a b M X l r
  have hpk k (h1 : 1 ≤ k) (h2 : k < q) : p k = s+k*w := by
    rw [hp, netPts, ite_eq_right (by omega), ite_eq_left h2]
  -- the tree is a sum over cells
  have hsum : (netTree s w J d).score f m a b M X 0 1 = ∑ k ∈ Finset.Ico 0 q, S (p k) (p (k+1)) := by
    have h := gridTree_score (f := f) (X := X) (a := a) (M := M) hw0 hm0 hb d q (by omega : 1 ≤ q)
      (by omega) hgap
    have e := ends (s := s) (w := w) (by omega : 1 ≤ q)
    rw [← hp] at e
    rw [e.1, e.2, zero_add] at h
    exact h
  -- the two end cells
  have hend k (hk : k < q) : S (p k) (p (k+1)) ≤ 4*M*c/a := by
    obtain ⟨g1,g2⟩ := hgap k (by omega) (by omega)
    refine (score_upper (bisect_valid (by linarith) le_rfl d) (by norm_num) hm0 ha hM).trans ?_
    have h1 : m*(p (k+1)-p k) ≤ 2*c := by
      nlinarith [mul_le_mul_of_nonneg_left g2 hm0.le]
    calc M*(m*(p (k+1)-p k)/(1/2*a)) ≤ M*(2*c/(1/2*a)) := by gcongr
      _ = _ := by field_simp; ring
  rw [hsum, Finset.sum_eq_sum_Ico_succ_bot (by omega),
    show q = (q-1)+1 by omega, Finset.sum_Ico_succ_top (by omega)]
  have he0 := hend 0 (by omega)
  have he1 := hend (q-1) (by omega)
  -- the inner cells
  let δ := θ - z*w - s
  have hδ0 : 0 ≤ δ := by unfold δ; linarith
  have hδD : δ ≤ D := by unfold δ; linarith
  let t (k : ℕ) := s+k*w
  have ht (k : ℕ) : t (k+1) = t k+w := by unfold t; push_cast; ring
  have hcell (k : ℕ) (hk : k ∈ Finset.Ico (0+1) (q-1)) : S (p k) (p (k+1)) ≤
      n*(∫ x in (t k+δ)..(t (k+1)+δ), (f x-g x)^2) + 2^d*moveErr B M a m δ +
        d*(2*√M/√a/m * crossMass s (w/2^d) D δ X (t k) (t (k+1))) := by
    rw [Finset.mem_Ico] at hk
    rw [hpk k (by omega) (by omega), hpk (k+1) (by omega) (by omega)]
    have h1 := bisect_move (X := X) (a := a) (b := b) hf hf0 hB hM ha hm0 hmn
      (s := s) (u := w/2^d) (by positivity) hδD hδ0 d (l := t k) (r := t (k+1))
      ⟨k*2^d, by unfold t; push_cast; field_simp⟩ (by rw [ht]; field_simp)
    have hcl : ShiftCell θ (t k+δ) (t (k+1)+δ) := by
      refine ⟨J,k-z,?_,?_⟩ <;> unfold t δ <;> rw [hw] <;> push_cast <;> ring
    have hk0 : (0:ℝ) ≤ k*w := by positivity
    have hk1 : ((k+1 : ℕ):ℝ)*w ≤ q*w - w := by
      have : ((k+1 : ℕ):ℝ)+1 ≤ q := by exact_mod_cast (by omega : k+1+1 ≤ q)
      nlinarith
    have hl : 0 ≤ t k+δ := by unfold t; linarith
    have hr : t (k+1)+δ ≤ 1 := by unfold t δ; linarith
    have hsub : uIcc (t k+δ) (t (k+1)+δ) ⊆ uIcc 0 1 := by
      rw [uIcc_of_le hcl.lt.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc hl hr
    have h2 := score_le_keep (m := m) (a := a) (b := b) (M := M) hf hX d hcl hl hr
      (hg.mono_set hsub) (hg2.mono_set hsub)
    have h3 := moveErr_nonneg (M := M) (a := a) hB0 hm0.le hδ0
    change (bisect d (t k) (t (k+1))).score f m a b M X (t k) (t (k+1)) ≤ _
    linarith
  have hin := Finset.sum_le_sum hcell
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Nat.card_Ico, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum] at hin
  have hmono : Monotone (fun k => t k+δ) := monotone_nat_of_le_succ fun k => by
    rw [ht]; linarith
  have hin1 : ∀ k ∈ Ico 1 (q-1), IntervalIntegrable (fun x => (f x-g x)^2) volume
      (t k+δ) (t (k+1)+δ) := by
    intro k hk
    have hk0 : (0:ℝ) ≤ k*w := by positivity
    have hk1 : ((k+1 : ℕ):ℝ)*w ≤ q*w := by
      have : ((k+1 : ℕ):ℝ) ≤ q := by exact_mod_cast (by have := hk.2; omega : k+1 ≤ q)
      gcongr
    refine hg2.mono_set ?_
    rw [uIcc_of_le (hmono (Nat.le_succ k)), uIcc_of_le zero_le_one]
    exact Icc_subset_Icc (by unfold t; linarith) (by unfold t δ; linarith)
  have hI : (∑ k ∈ Finset.Ico (0+1) (q-1), ∫ x in (t k+δ)..(t (k+1)+δ), (f x-g x)^2) ≤
      ∫ x in (0:ℝ)..1, (f x-g x)^2 := by
    rw [zero_add, intervalIntegral.sum_integral_adjacent_intervals_Ico (a := fun k => t k+δ)
      (by omega) hin1]
    have h1 : ((q-1 : ℕ):ℝ)*w ≤ q*w := by gcongr; omega
    refine intervalIntegral.integral_mono_interval ?_ (hmono (by omega)) ?_
      (ae_of_all _ fun _ => sq_nonneg _) hg2
    · unfold t; push_cast; linarith
    · unfold t δ; linarith
  have hκ : (∑ k ∈ Finset.Ico (0+1) (q-1), crossMass s (w/2^d) D δ X (t k) (t (k+1))) ≤
      2*∑ i, crosses s (w/2^d) D (X i) := by
    have h (r : ℕ) (hr : 2 ≤ r) :
        (∑ k ∈ Finset.Ico 1 r, crossMass s (w/2^d) D δ X (t k) (t (k+1))) =
          crossMass s (w/2^d) D δ X (t 1) (t r) := by
      induction r, hr using Nat.le_induction with
      | base => simp
      | succ r hr ih =>
        rw [Finset.sum_Ico_succ_top (by omega), ih]
        have hst : t 1 < t r := by
          unfold t
          have : ((1:ℕ):ℝ) < r := by exact_mod_cast (by omega : 1 < r)
          nlinarith
        exact crossMass_add hst (by rw [ht]; linarith) _ _ _ _ _
    rw [zero_add, h (q-1) (by omega)]
    exact crossMass_le _ _ _ _ _ _ _
  have hE : ((q-1-(0+1) : ℕ):ℝ)*(2^d*moveErr B M a m δ) ≤ 2^d*(2*B^2+4*√M/√a*B) := by
    have h1 : ((q-1-(0+1) : ℕ):ℝ)*δ*n ≤ 1 := by
      have h2 : ((q-1-(0+1) : ℕ):ℝ)*w ≤ q*w := by gcongr; omega
      calc ((q-1-(0+1) : ℕ):ℝ)*δ*n ≤ ((q-1-(0+1) : ℕ):ℝ)*D*n := by gcongr
        _ = ((q-1-(0+1) : ℕ):ℝ)*w := by rw [hD]; field_simp
        _ ≤ 1 := by linarith
    have h3 : ((q-1-(0+1) : ℕ):ℝ)*δ*m^2 ≤ 1 := by
      refine le_trans ?_ h1
      rw [← hmn]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (by norm_num)) (by positivity)
    calc _ = 2^d*(2*B^2*(((q-1-(0+1) : ℕ):ℝ)*δ*n) +
          4*√M/√a*B*(((q-1-(0+1) : ℕ):ℝ)*δ*m^2)) := by unfold moveErr; rw [hmn]; ring
      _ ≤ 2^d*(2*B^2*1+4*√M/√a*B*1) := by gcongr
      _ = _ := by ring
  have hI' := mul_le_mul_of_nonneg_left hI hn.le
  have hκ' := mul_le_mul_of_nonneg_left hκ (show 0 ≤ (d:ℝ)*(2*√M/√a/m) by positivity)
  have hfin : (d:ℝ)*(2*√M/√a/m)*(2*∑ i, crosses s (w/2^d) D (X i)) =
      netPrice M a d*(∑ i, crosses s (w/2^d) D (X i))/m := by unfold netPrice; ring
  rw [show q-1+1 = q by omega] at he1 ⊢
  unfold netConst
  have h8 : 8*M*c/a = 4*M*c/a+4*M*c/a := by ring
  rw [h8]
  linarith

end OracleCount.HaarRisk
