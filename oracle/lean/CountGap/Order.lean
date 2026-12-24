module

public import CountGap.Path
import Mathlib.Tactic

/-! # A good order for removing the knots

In a block of n bins take the bin c that maximizes level/15 + log(distance to the end of the
block). The part to the left of c and the part to the right are merged into one bin each, and then
into c, the shorter one first. Removing a side of length ℓ from a block of length v adds a bias of
at most ℓv². The product of these numbers is at most K^n times the product of the cubes of the
bins, all in units of ε. -/

open Finset
noncomputable section
@[expose] public section
namespace OracleCount.CountGap
open SharpRisk SharpCount SharpCount.Mesh Mrg

/-- log⁺ of x/ε. -/
def lev (ε x : ℝ) : ℝ := max 0 (Real.log (x/ε))

/-- Half the sum of the levels of the labels. -/
def Mrg.load (ε : ℝ) (T : Mrg) : ℝ := (T.labels.map fun β => lev ε β / 2).sum

theorem lev_nonneg (ε x : ℝ) : 0 ≤ lev ε x := le_max_left _ _

private theorem lev_mono {ε x y : ℝ} (hε : 0 < ε) (hx : 0 < x) (h : x ≤ y) :
    lev ε x ≤ lev ε y :=
  max_le_max_left _ (Real.log_le_log (by positivity) (by gcongr))

private theorem lev_mix {ε a v : ℝ} (hε : 0 < ε) (ha : 0 < a) (hv : 0 < v) :
    lev ε (a*v^2) ≤ lev ε (a^3)/3 + 2*lev ε (v^3)/3 := by
  have h1 := le_max_right 0 (Real.log (a^3/ε))
  have h2 := le_max_right 0 (Real.log (v^3/ε))
  have h3 := lev_nonneg ε (a^3)
  have h4 := lev_nonneg ε (v^3)
  refine max_le (by positivity) ?_
  rw [Real.log_div (by positivity) hε.ne', Real.log_pow] at h1 h2
  rw [Real.log_div (by positivity) hε.ne', Real.log_mul ha.ne' (by positivity), Real.log_pow]
  unfold lev
  rw [Real.log_div (by positivity) hε.ne', Real.log_div (by positivity) hε.ne', Real.log_pow,
    Real.log_pow]
  push_cast at *
  linarith

private theorem lev_scale {ε x : ℝ} (hε : 0 < ε) (hx : 0 < x) {n : ℕ} (hn : 0 < n) :
    lev ε ((n*x)^3) ≤ lev ε (x^3) + 3*Real.log n := by
  have h0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have h1 := le_max_right 0 (Real.log (x^3/ε))
  have h3 := lev_nonneg ε (x^3)
  refine max_le (by positivity) ?_
  rw [mul_pow, mul_div_assoc, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  unfold lev
  push_cast
  linarith

variable {ε δ : ℝ} {κ : ℕ → ℕ}

/-- The bins of the block of n bins that starts with bin i. -/
def blk (κ : ℕ → ℕ) (i n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).map fun l => (κ (i+l), κ (i+l+1))

private theorem blk_add (κ : ℕ → ℕ) (i a b : ℕ) :
    blk κ i (a+b) = blk κ i a ++ blk κ (i+a) b := by
  unfold blk
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp_apply, add_assoc]

/-- The level of bin i. -/
def binLev (ε δ : ℝ) (κ : ℕ → ℕ) (i : ℕ) : ℝ := lev ε (wid δ (κ i) (κ (i+1))^3)

/-- What the induction shows for the block of n bins from bin i on. -/
private def Good (ε δ : ℝ) (κ : ℕ → ℕ) (i n : ℕ) (T : Mrg) : Prop :=
  T.Ok δ (κ i) (κ (i+n)) ∧ T.Mono ∧ T.top ≤ wid δ (κ i) (κ (i+n))^3 ∧
  T.bins (κ i) (κ (i+n)) = blk κ i n ∧
  T.load ε + lev ε (wid δ (κ i) (κ (i+n))^3)/6 + 15*Real.log (n+1) ≤
    ∑ l ∈ range n, (binLev ε δ κ (i+l) + 13)

/-- The choice of c, and the inequality for one step. -/
private theorem choose_bin (hε : 0 < ε) (hδ : 0 < δ) (hκ : StrictMono κ) (i : ℕ) {n : ℕ}
    (hn : 0 < n) : ∃ a b : ℕ, a+1+b = n ∧
      5/6*lev ε (wid δ (κ i) (κ (i+n))^3) + 15*Real.log (n+1) ≤
        binLev ε δ κ (i+a) + 13 + 15*(Real.log (a+1) + Real.log (b+1)) := by
  let d (j : ℕ) : ℝ := min ((j:ℝ)+1) ((n:ℝ)-j)
  obtain ⟨c, hc, hmax⟩ := (range n).exists_max_image
    (fun j => binLev ε δ κ (i+j)/15 + Real.log (d j)) ⟨0, mem_range.mpr hn⟩
  have hc' := mem_range.mp hc
  have hd (j : ℕ) (hj : j < n) : 1 ≤ d j := by
    have : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
    exact le_min (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)]) (by linarith)
  have hdc := hd c hc'
  set x := binLev ε δ κ (i+c)
  set y := Real.log (d c)
  have hx : 0 ≤ x := lev_nonneg _ _
  have hy : 0 ≤ y := Real.log_nonneg hdc
  have h2 := Real.log_two_lt_d9
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  -- every level is at most x + 15 y
  have hall (j : ℕ) (hj : j < n) : binLev ε δ κ (i+j) ≤ x + 15*y := by
    have h := hmax j (mem_range.mpr hj)
    have := Real.log_nonneg (hd j hj)
    linarith
  -- the middle bin bounds log n
  have hlog : Real.log n ≤ x/15 + y + Real.log 2 := by
    have hm : (n-1)/2 < n := by omega
    have h := hmax _ (mem_range.mpr hm)
    have h3 : (n:ℝ)/2 ≤ d ((n-1)/2) := by
      have e1 : (n:ℝ) ≤ 2*(((n-1)/2 : ℕ):ℝ) + 2 := by exact_mod_cast (by omega)
      have e2 : 2*(((n-1)/2 : ℕ):ℝ) + 1 ≤ n := by exact_mod_cast (by omega)
      exact le_min (by linarith) (by linarith)
    have h4 := Real.log_le_log (by positivity) h3
    rw [Real.log_div hn'.ne' two_ne_zero] at h4
    have := lev_nonneg ε (wid δ (κ (i+(n-1)/2)) (κ (i+(n-1)/2+1))^3)
    unfold binLev at h
    linarith
  -- the length of the block
  have hw (j : ℕ) : 0 < wid δ (κ j) (κ (j+1)) := wid_pos hδ (hκ (Nat.lt_succ_self j))
  have hlen : lev ε (wid δ (κ i) (κ (i+n))^3) ≤ x + 15*y + 3*Real.log n := by
    obtain ⟨j, hj, hjm⟩ := (range n).exists_max_image
      (fun j => wid δ (κ (i+j)) (κ (i+j+1))) ⟨0, mem_range.mpr hn⟩
    have hs (m : ℕ) : wid δ (κ i) (κ (i+m)) = ∑ l ∈ range m, wid δ (κ (i+l)) (κ (i+l+1)) := by
      induction m with
      | zero => simp [wid_self]
      | succ m ih => rw [sum_range_succ, ← ih, wid_add, add_assoc]
    have h3 : wid δ (κ i) (κ (i+n)) ≤ n * wid δ (κ (i+j)) (κ (i+j+1)) := by
      rw [hs]
      simpa using sum_le_card_nsmul (range n) _ _ hjm
    have h4 := wid_pos hδ (hκ (show i < i+n by omega))
    refine (lev_mono hε (by positivity) (pow_le_pow_left₀ h4.le h3 3)).trans
      ((lev_scale hε (hw _) hn).trans ?_)
    have := hall j (mem_range.mp hj)
    unfold binLev at this
    linarith
  refine ⟨c, n-1-c, by omega, ?_⟩
  have eb : ((n-1-c : ℕ):ℝ)+1 = n - c := by
    have : ((n-1-c : ℕ):ℝ) + 1 + c = n := by exact_mod_cast (by omega)
    linarith
  rw [eb]
  -- the last logarithm
  have hc1 : (0:ℝ) < (c:ℝ)+1 := by positivity
  have hc2 : (0:ℝ) < (n:ℝ)-c := by
    have : (c:ℝ)+1 ≤ n := by exact_mod_cast hc'
    linarith
  have hlast : Real.log (n+1) + y ≤ Real.log (c+1) + Real.log (n-c) + Real.log 2 := by
    rw [← Real.log_mul (by positivity) (by linarith), ← Real.log_mul hc1.ne' hc2.ne',
      ← Real.log_mul (by positivity) two_ne_zero]
    refine Real.log_le_log (by positivity) ?_
    rcases le_total ((c:ℝ)+1) ((n:ℝ)-c) with h | h
    · rw [show d c = (c:ℝ)+1 from min_eq_left h]
      nlinarith
    · rw [show d c = (n:ℝ)-c from min_eq_right h]
      nlinarith
  linarith

theorem Mrg.load_node (ε : ℝ) (k : ℕ) (β : ℝ) (L R : Mrg) :
    (Mrg.node k β L R).load ε = lev ε β / 2 + (L.load ε + R.load ε) := by
  simp [Mrg.load, labels]

/-- A side of length a merged into a block of length v. -/
private theorem label_ok {a b v : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a+b ≤ v) :
    0 < a*v^2 ∧ a*b*(a+b)/4 ≤ a*v^2 ∧ a^3 ≤ a*v^2 ∧ a*v^2 ≤ v^3 := by
  have hv : 0 < v := by linarith
  have h1 : b ≤ v := by linarith
  have h2 : a ≤ v := by linarith
  refine ⟨by positivity, ?_, ?_, ?_⟩
  · have := mul_le_mul h1 h (by positivity) hv.le
    nlinarith [mul_le_mul_of_nonneg_left this ha.le, mul_pos ha (mul_pos hv hv)]
  · nlinarith [mul_le_mul h2 h2 ha.le hv.le]
  · nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg v)]

private theorem good_leaf (hδ : 0 < δ) (hκ : StrictMono κ) (i : ℕ) : Good ε δ κ i 1 .leaf := by
  have h := lev_nonneg ε (wid δ (κ i) (κ (i+1))^3)
  have h2 := Real.log_two_lt_d9
  refine ⟨hκ (Nat.lt_succ_self i), trivial,
    pow_nonneg (wid_nonneg hδ (hκ (Nat.lt_succ_self i)).le) 3, by simp [bins, blk], ?_⟩
  simp only [Mrg.load, labels, List.map_nil, List.sum_nil, range_one, sum_singleton, add_zero,
    binLev, Nat.cast_one]
  norm_num
  linarith

/-- Merge the part D on [t,q] into the block on [p,t]. -/
private theorem join_right {p t q : ℕ} {v : ℝ} {T D : Mrg} (hε : 0 < ε) (hδ : 0 < δ)
    (hv : wid δ p q ≤ v) (hT : T.Ok δ p t) (mT : T.Mono) (tT : T.top ≤ wid δ t q * v^2)
    (hD : D.Ok δ t q) (mD : D.Mono) (tD : D.top ≤ wid δ t q^3) :
    let N := Mrg.node t (wid δ t q * v^2) T D
    N.Ok δ p q ∧ N.Mono ∧ N.top ≤ v^3 ∧
      N.load ε ≤ T.load ε + D.load ε + lev ε (wid δ t q^3)/6 + lev ε (v^3)/3 := by
  have w1 := wid_pos hδ hT.lt
  have w2 := wid_pos hδ hD.lt
  have e := wid_add δ p t q
  obtain ⟨h1, h2, h3, h4⟩ := label_ok w2 w1 (v := v) (by linarith)
  have h5 := lev_mix hε w2 (show 0 < v by linarith)
  refine ⟨⟨h1, ?_, hT, hD⟩, ⟨tT, tD.trans h3, mT, mD⟩, h4, ?_⟩
  · rw [← e]; convert h2 using 1; ring
  · rw [Mrg.load_node]; linarith

/-- Merge the part A on [p,s] into the block on [s,q]. -/
private theorem join_left {p s q : ℕ} {v : ℝ} {T A : Mrg} (hε : 0 < ε) (hδ : 0 < δ)
    (hv : wid δ p q ≤ v) (hA : A.Ok δ p s) (mA : A.Mono) (tA : A.top ≤ wid δ p s^3)
    (hT : T.Ok δ s q) (mT : T.Mono) (tT : T.top ≤ wid δ p s * v^2) :
    let N := Mrg.node s (wid δ p s * v^2) A T
    N.Ok δ p q ∧ N.Mono ∧ N.top ≤ v^3 ∧
      N.load ε ≤ T.load ε + A.load ε + lev ε (wid δ p s^3)/6 + lev ε (v^3)/3 := by
  have w1 := wid_pos hδ hT.lt
  have w2 := wid_pos hδ hA.lt
  have e := wid_add δ p s q
  obtain ⟨h1, h2, h3, h4⟩ := label_ok w2 w1 (v := v) (by linarith)
  have h5 := lev_mix hε w2 (show 0 < v by linarith)
  refine ⟨⟨h1, ?_, hA, hT⟩, ⟨tA.trans h3, tT, mA, mT⟩, h4, ?_⟩
  · rw [← e]; exact h2
  · rw [Mrg.load_node]; linarith

private theorem good_all (hε : 0 < ε) (hδ : 0 < δ) (hκ : StrictMono κ) (n : ℕ) :
    ∀ i, 0 < n → ∃ T, Good ε δ κ i n T := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i hn
    obtain ⟨a, b, rfl, hc⟩ := choose_bin hε hδ hκ i hn
    -- the block is [p,q], the chosen bin is [s,t]
    set p := κ i
    set s := κ (i+a) with hs
    set t := κ (i+a+1) with ht
    set q := κ (i+(a+1+b)) with hq
    have hst : s < t := hκ (Nat.lt_succ_self _)
    have hpq : p < q := hκ (by omega)
    set v := wid δ p q
    have hv : 0 < v := wid_pos hδ hpq
    have hb1 : blk κ i (a+1+b) = blk κ i a ++ ((s,t) :: blk κ (i+a+1) b) := by
      rw [show a+1+b = a+(1+b) by ring, blk_add, blk_add]
      rfl
    have hsum : ∑ l ∈ range (a+1+b), (binLev ε δ κ (i+l) + 13) =
        ∑ l ∈ range a, (binLev ε δ κ (i+l) + 13) + (binLev ε δ κ (i+a) + 13) +
          ∑ l ∈ range b, (binLev ε δ κ (i+a+1+l) + 13) := by
      rw [sum_range_add, sum_range_succ]
      simp only [add_assoc]
    have load0 : Mrg.leaf.load ε = 0 := by simp [Mrg.load, labels]
    have top0 (x : ℝ) (hx : 0 ≤ x) : Mrg.leaf.top ≤ x * v^2 := mul_nonneg hx (sq_nonneg v)
    have hv3 := lev_nonneg ε (v^3)
    rcases Nat.eq_zero_or_pos a with rfl | ha <;> rcases Nat.eq_zero_or_pos b with rfl | hb
    · exact ⟨.leaf, good_leaf hδ hκ i⟩
    · obtain ⟨D, hD, mD, tD, bD, lD⟩ := ih b (by omega) (i+0+1) hb
      rw [show i+0+1+b = i+(0+1+b) by ring] at hD tD bD lD
      obtain ⟨h1, h2, h3, h4⟩ := join_right (T := .leaf) (ε := ε) hε hδ (le_refl v) hst trivial
        (top0 _ (wid_nonneg hδ hD.lt.le)) hD mD tD
      refine ⟨_, h1, h2, h3, by rw [bins, bD, hb1]; rfl, ?_⟩
      rw [hsum, range_zero, sum_empty]
      norm_num at hc lD h4 ⊢
      linarith
    · obtain ⟨A, hA, mA, tA, bA, lA⟩ := ih a (by omega) i ha
      obtain ⟨h1, h2, h3, h4⟩ := join_left (T := .leaf) (ε := ε) hε hδ (le_refl v) hA mA tA hst
        trivial (top0 _ (wid_nonneg hδ hA.lt.le))
      refine ⟨_, h1, h2, h3, by rw [bins, bA, hb1]; rfl, ?_⟩
      rw [hsum, range_zero, sum_empty]
      norm_num at hc lA h4 ⊢
      linarith
    · obtain ⟨A, hA, mA, tA, bA, lA⟩ := ih a (by omega) i ha
      obtain ⟨D, hD, mD, tD, bD, lD⟩ := ih b (by omega) (i+a+1) hb
      rw [show i+a+1+b = i+(a+1+b) by ring] at hD tD bD lD
      have wA := wid_pos hδ hA.lt
      have wD := wid_pos hδ hD.lt
      rcases le_total (wid δ p s) (wid δ t q) with h | h
      · obtain ⟨g1, g2, -, g4⟩ := join_left (T := .leaf) (ε := ε) (v := v) hε hδ
          (wid_le hδ le_rfl hD.lt.le) hA mA tA hst trivial (top0 _ wA.le)
        obtain ⟨h1, h2, h3, h4⟩ := join_right (ε := ε) hε hδ (le_refl v) g1 g2
          (mul_le_mul_of_nonneg_right h (sq_nonneg v)) hD mD tD
        refine ⟨_, h1, h2, h3, by simp only [bins]; rw [bA, bD, hb1]; simp [s, t], ?_⟩
        rw [hsum]
        linarith
      · obtain ⟨g1, g2, -, g4⟩ := join_right (T := .leaf) (ε := ε) (v := v) hε hδ
          (wid_le hδ hA.lt.le le_rfl) hst trivial (top0 _ wD.le) hD mD tD
        obtain ⟨h1, h2, h3, h4⟩ := join_left (ε := ε) hε hδ (le_refl v) hA mA tA g1 g2
          (mul_le_mul_of_nonneg_right h (sq_nonneg v))
        refine ⟨_, h1, h2, h3, by simp only [bins]; rw [bA, bD, hb1]; simp [s, t], ?_⟩
        rw [hsum]
        linarith

/-- **A good order.** The knots of a partition with n bins can be removed so that half the sum of
the levels of the labels is at most the sum of the levels of the cubes of the bins, up to 13n. -/
theorem exists_order (hε : 0 < ε) (hδ : 0 < δ) (hκ : StrictMono κ) {n : ℕ} (hn : 0 < n) :
    ∃ T : Mrg, T.Ok δ (κ 0) (κ n) ∧ T.Mono ∧ T.bins (κ 0) (κ n) = blk κ 0 n ∧
      T.load ε ≤ ∑ l ∈ range n, binLev ε δ κ l + 13*n := by
  obtain ⟨T, h1, h2, -, h3, h4⟩ := good_all hε hδ hκ n 0 hn
  simp only [zero_add] at h1 h3 h4
  refine ⟨T, h1, h2, h3, ?_⟩
  have h5 := lev_nonneg ε (wid δ (κ 0) (κ n)^3)
  have h6 : 0 ≤ Real.log ((n:ℝ)+1) := Real.log_nonneg (by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)])
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at h4
  linarith

end OracleCount.CountGap
