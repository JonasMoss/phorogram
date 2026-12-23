module

public import GridCounts.Visited
public import GridGeneral.Basic
public import H1Counts.Density
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.GCongr

/-! # The level of two adjacent bins

Two adjacent bins cover the grid cells from a to b. With l = (b-a)/G and E the integral of f'² over
them, they fit at scale k if l⁴ E ≤ κ₁ 32^k and l ≤ κ₂ 2^k. The level is the least such k. The
condition passes to subintervals, so no cells enter, and no bound for f' is used. `lev` is the level
with κ₁ = c lam/(G² n) and κ₂ = c n lam/G², where lam ≤ inf f.
`level_group` is the reason for the two scales: the ends c with a given level, starting from b,
carry a total weight that is computed on the longest of the intervals.

**Interface to the count of visited cells.** `stopCell g w x` is the largest dyadic cell at x with
length at most w and |Q|⁴ ∫_Q f'² ≤ w⁵. `VisitBound f g` says that the number of these cells with a
positive knot of a minimizer has mean at most A √(n^{1/3}/w), for all w between 1/G and 1. The sum
of the levels, and with it the upper bound for the counts, uses the density only through
`VisitBound`. -/

open MeasureTheory Set Real
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk Filter
variable {g : ℝ → ℝ} {κ₁ κ₂ : ℝ} {G k a b c : ℕ}

/-- The integral of g² over the grid cells a, ..., b-1. -/
def gridE (g : ℝ → ℝ) (G a b : ℕ) : ℝ := ∫ x in ((a:ℝ)/G)..((b:ℝ)/G), g x ^ 2

def gridLen (G a b : ℕ) : ℝ := ((b:ℝ)-a)/G

/-- The grid cells from a to b fit at scale k. -/
def Fits (g : ℝ → ℝ) (κ₁ κ₂ : ℝ) (G k a b : ℕ) : Prop :=
  gridLen G a b ^ 4 * gridE g G a b ≤ κ₁*32^k ∧ gridLen G a b ≤ κ₂*2^k

/-- The least scale at which the cells from a to b fit. -/
def level (g : ℝ → ℝ) (κ₁ κ₂ : ℝ) (G a b : ℕ) : ℕ := sInf {k | Fits g κ₁ κ₂ G k a b}

/-- The level with the scales that belong to n observations from f. -/
def lev (g : ℝ → ℝ) (lam c : ℝ) (n G a b : ℕ) : ℕ :=
  level g (c*lam/(G^2*n)) (c*n*lam/G^2) G a b

/-- The dyadic cell j of depth N is fine enough for the length w. -/
def Fine (g : ℝ → ℝ) (w : ℝ) (N j : ℕ) : Prop :=
  Dyadic.width N ≤ w ∧
    Dyadic.width N^4 * ∫ x in Dyadic.left N j..Dyadic.right N j, g x ^ 2 ≤ w^5

/-- The least depth at which the dyadic cell of x is fine. -/
def stopDepth (g : ℝ → ℝ) (w x : ℝ) : ℕ := sInf {N | Fine g w N (cellOf N x)}

/-- The largest fine dyadic cell that contains x, as (depth, index). -/
def stopCell (g : ℝ → ℝ) (w x : ℝ) : ℕ × ℕ := (stopDepth g w x, cellOf (stopDepth g w x) x)

/-- The positive left ends of the bins. -/
def posKnots (B : Bins) : Finset ℝ := (B.filter fun e => 0 < e.1).image Prod.fst

open Classical in
/-- The bound for visited cells that the level sum needs. V may depend on w. -/
def VisitBound (f g : ℝ → ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(1/3:ℝ) ≤ G → (G:ℝ) ≤ (n:ℝ)^(3/4:ℝ) →
    ∀ w : ℝ, 1/G ≤ w → w ≤ 1 →
    ∃ V : (Fin n → ℝ) → ℝ, Integrable V (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ V X) ∧
      ∫ X, V X ∂iidLaw (densLaw f) n ≤ A*√((n:ℝ)^(1/3:ℝ)/w) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, GridFit f X G B →
        (((posKnots B).image (stopCell g w)).card:ℝ) ≤ V X

theorem gridLen_nonneg (h : a ≤ b) : 0 ≤ gridLen G a b :=
  div_nonneg (sub_nonneg.mpr (by exact_mod_cast h)) (Nat.cast_nonneg G)

theorem grid_le (G : ℕ) (h : a ≤ b) : (a:ℝ)/G ≤ (b:ℝ)/G :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg G)

theorem gridE_nonneg (h : a ≤ b) : 0 ≤ gridE g G a b :=
  intervalIntegral.integral_nonneg_of_forall (grid_le G h) fun _ => sq_nonneg _

theorem gridE_mono (hg : ∀ u v, IntervalIntegrable (fun x => g x ^ 2) volume u v) {a' b' : ℕ}
    (ha : a ≤ a') (hab : a' ≤ b') (hb : b' ≤ b) : gridE g G a' b' ≤ gridE g G a b :=
  intervalIntegral.integral_mono_interval (grid_le G ha) (grid_le G hab) (grid_le G hb)
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) (hg _ _)

theorem gridLen_mono {a' b' : ℕ} (ha : a ≤ a') (hb : b' ≤ b) :
    gridLen G a' b' ≤ gridLen G a b := by
  have h1 : (a:ℝ) ≤ a' := by exact_mod_cast ha
  have h2 : (b':ℝ) ≤ b := by exact_mod_cast hb
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg G)

/-- The condition passes to subintervals. -/
theorem Fits.sub (h : Fits g κ₁ κ₂ G k a b)
    (hg : ∀ u v, IntervalIntegrable (fun x => g x ^ 2) volume u v) {a' b' : ℕ}
    (ha : a ≤ a') (hab : a' ≤ b') (hb : b' ≤ b) : Fits g κ₁ κ₂ G k a' b' := by
  have h1 := gridLen_mono (G := G) ha hb
  refine ⟨(mul_le_mul (pow_le_pow_left₀ (gridLen_nonneg hab) h1 4) (gridE_mono hg ha hab hb)
    (gridE_nonneg hab) (by positivity)).trans h.1, h1.trans h.2⟩

theorem fits_exists (h1 : 0 < κ₁) (h2 : 0 < κ₂) (a b : ℕ) : ∃ k, Fits g κ₁ κ₂ G k a b := by
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (gridLen G a b ^ 4 * gridE g G a b/κ₁)
    (show (1:ℝ) < 32 by norm_num)
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (gridLen G a b/κ₂) (show (1:ℝ) < 2 by norm_num)
  rw [div_lt_iff₀' h1] at hi
  rw [div_lt_iff₀' h2] at hj
  refine ⟨i+j, hi.le.trans ?_, hj.le.trans ?_⟩ <;> gcongr <;> norm_num

theorem level_fits (h1 : 0 < κ₁) (h2 : 0 < κ₂) (a b : ℕ) :
    Fits g κ₁ κ₂ G (level g κ₁ κ₂ G a b) a b :=
    Nat.sInf_mem (s := {k | Fits g κ₁ κ₂ G k a b}) (fits_exists h1 h2 a b)

theorem level_le (h : Fits g κ₁ κ₂ G k a b) : level g κ₁ κ₂ G a b ≤ k := Nat.sInf_le h

/-- The level is monotone in the interval. -/
theorem level_mono (h1 : 0 < κ₁) (h2 : 0 < κ₂)
    (hg : ∀ u v, IntervalIntegrable (fun x => g x ^ 2) volume u v) {a' b' : ℕ}
    (ha : a ≤ a') (hab : a' ≤ b') (hb : b' ≤ b) :
    level g κ₁ κ₂ G a' b' ≤ level g κ₁ κ₂ G a b :=
    level_le ((level_fits h1 h2 a b).sub hg ha hab hb)

theorem sum_inv_sqrt (M : ℕ) : ∑ d ∈ Finset.range M, 1/√((d:ℝ)+1) ≤ 2*√(M:ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have h1 : 0 < √((M:ℝ)+1) := sqrt_pos.mpr (by positivity)
    have h2 := sqrt_nonneg (M:ℝ)
    have e1 := mul_self_sqrt (show (0:ℝ) ≤ (M:ℝ)+1 by positivity)
    have e2 := mul_self_sqrt (show (0:ℝ) ≤ (M:ℝ) by positivity)
    have : 1/√((M:ℝ)+1) ≤ 2*√((M:ℝ)+1) - 2*√(M:ℝ) := by
      rw [div_le_iff₀ h1]; nlinarith [sq_nonneg (√((M:ℝ)+1) - √(M:ℝ))]
    push_cast
    linarith

theorem sum_inv_len (hG : 0 < G) (b c : ℕ) :
    ∑ d ∈ Finset.Ioc b c, 1/√(gridLen G b d) ≤ 2*(G*√(gridLen G b c)) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  rcases le_total b c with hbc | hbc
  swap
  · rw [Finset.Ioc_eq_empty (by omega)]; simp only [Finset.sum_empty]; positivity
  have e (y : ℝ) (hy : 0 ≤ y) : G*√(y/G) = √G*√y := by
    rw [sqrt_div hy, mul_div_assoc', mul_comm, mul_div_assoc, div_sqrt, mul_comm]
  have h1 : ∑ d ∈ Finset.Ioc b c, 1/√(gridLen G b d) =
      √G*∑ d ∈ Finset.range (c-b), 1/√((d:ℝ)+1) := by
    rw [Finset.mul_sum, ← Finset.Ico_add_one_add_one_eq_Ioc, Finset.sum_Ico_eq_sum_range,
      show c+1-(b+1) = c-b by omega]
    refine Finset.sum_congr rfl fun d _ => ?_
    have : gridLen G b (b+1+d) = ((d:ℝ)+1)/G := by unfold gridLen; push_cast; ring_nf
    rw [this, sqrt_div (by positivity)]
    have := sqrt_pos.mpr hG'
    field_simp
  rw [h1, gridLen, e _ (sub_nonneg.mpr (by exact_mod_cast hbc)), ← Nat.cast_sub hbc]
  calc _ ≤ √G*(2*√((c-b:ℕ):ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sqrt _) (sqrt_nonneg _)
    _ = _ := by ring

/-- Total weight of the ends of one level. -/
theorem level_group (hG : 0 < G) (h1 : 0 < κ₁) (h2 : 0 < κ₂)
    (hg : ∀ u v, IntervalIntegrable (fun x => g x ^ 2) volume u v) {N : ℝ} (hN : 0 ≤ N)
    (hab : a ≤ b) (H k : ℕ) :
    ∑ c ∈ (Finset.Ioc b H).filter (fun c => level g κ₁ κ₂ G a c = k),
      (1/√(gridLen G b c) + N*(√(gridLen G b c)*√(gridLen G a c * gridE g G a c))) ≤
      2*(G*√(κ₂*2^k)) + N*(G*√(κ₁*32^k)) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  set S := (Finset.Ioc b H).filter fun c => level g κ₁ κ₂ G a c = k with hS
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty]; positivity
  obtain ⟨e, heS, hmax⟩ := Finset.exists_max_image S id hne
  obtain ⟨he1, he2⟩ := Finset.mem_filter.mp heS
  have hbe : b < e := (Finset.mem_Ioc.mp he1).1
  have hf : Fits g κ₁ κ₂ G k a e := he2 ▸ level_fits h1 h2 a e
  have hsub : S ⊆ Finset.Ioc b e := fun c hc =>
    Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hc).1).1, hmax c hc⟩
  have hL : 0 ≤ gridLen G a e := gridLen_nonneg (by omega)
  have hE : 0 ≤ gridE g G a e := gridE_nonneg (by omega)
  have hbL : gridLen G b e ≤ gridLen G a e := gridLen_mono hab le_rfl
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ hN)
  · refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans
      ((sum_inv_len hG b e).trans ?_)
    have := sqrt_le_sqrt (hbL.trans hf.2)
    gcongr
  · have h3 : ∀ c ∈ S, √(gridLen G b c)*√(gridLen G a c * gridE g G a c) ≤
        √(gridLen G a e)*√(gridLen G a e * gridE g G a e) := by
      intro c hc
      have hc' := Finset.mem_Ioc.mp (hsub hc)
      have i1 := gridLen_mono (G := G) (a := a) (a' := b) (b' := c) (b := e) hab hc'.2
      have i2 := gridLen_mono (G := G) (a := a) (a' := a) (b' := c) (b := e) le_rfl hc'.2
      have i3 := gridE_mono (G := G) hg (le_refl a) (by omega : a ≤ c) hc'.2
      have i4 : 0 ≤ gridE g G a c := gridE_nonneg (by omega)
      gcongr
    refine (Finset.sum_le_card_nsmul _ _ _ h3).trans ?_
    have h4 : (S.card:ℝ) ≤ G*gridLen G a e := by
      have := Finset.card_le_card hsub
      rw [Nat.card_Ioc] at this
      have h5 : ((e-b:ℕ):ℝ) = G*gridLen G b e := by
        rw [Nat.cast_sub hbe.le, gridLen]; field_simp
      calc (S.card:ℝ) ≤ ((e-b:ℕ):ℝ) := by exact_mod_cast this
        _ ≤ _ := by rw [h5]; gcongr
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hG'.le
    refine le_trans (le_of_eq ?_) (sqrt_le_sqrt hf.1)
    set L := gridLen G a e
    set E := gridE g G a e
    calc L*(√L*√(L*E)) = L*√(L*(L*E)) := by rw [← sqrt_mul hL]
      _ = L*√(L^2*E) := by ring_nf
      _ = L*(L*√E) := by rw [sqrt_mul (sq_nonneg _), sqrt_sq hL]
      _ = √((L^2)^2*E) := by rw [sqrt_mul (by positivity), sqrt_sq (by positivity)]; ring
      _ = √(L^4*E) := by ring_nf

theorem sqrt_scale {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 64) (k : ℕ) : (1/16:ℝ)^k*√(r^k) ≤ (1/2)^k := by
  have h1 : √(r^k) ≤ 8^k := by
    rw [sqrt_le_left (by positivity), ← pow_mul, mul_comm k 2, pow_mul]
    gcongr; linarith
  calc _ ≤ (1/16:ℝ)^k*8^k := by gcongr
    _ = _ := by rw [← mul_pow]; norm_num

/-- Total weight of all ends, discounted by the level. -/
theorem level_total (hG : 0 < G) (h1 : 0 < κ₁) (h2 : 0 < κ₂)
    (hg : ∀ u v, IntervalIntegrable (fun x => g x ^ 2) volume u v) {N : ℝ} (hN : 0 ≤ N)
    (hab : a ≤ b) (H : ℕ) :
    ∑ c ∈ Finset.Ioc b H, (1/16:ℝ)^(level g κ₁ κ₂ G a c) *
      (1/√(gridLen G b c) + N*(√(gridLen G b c)*√(gridLen G a c * gridE g G a c))) ≤
      2*(2*(G*√κ₂) + N*(G*√κ₁)) := by
  let K := (Finset.Ioc b H).sup (level g κ₁ κ₂ G a) + 1
  have hmap : ∀ c ∈ Finset.Ioc b H, level g κ₁ κ₂ G a c ∈ Finset.range K := fun c hc =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := level g κ₁ κ₂ G a) hc))
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  have key (k : ℕ) : ∑ c ∈ (Finset.Ioc b H).filter (fun c => level g κ₁ κ₂ G a c = k),
      (1/16:ℝ)^(level g κ₁ κ₂ G a c) *
        (1/√(gridLen G b c) + N*(√(gridLen G b c)*√(gridLen G a c * gridE g G a c))) ≤
      (2*(G*√κ₂) + N*(G*√κ₁))*(1/2)^k := by
    rw [Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2], ← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (level_group hG h1 h2 hg hN hab H k)
      (by positivity)).trans ?_
    rw [sqrt_mul h1.le, sqrt_mul h2.le]
    have e1 := sqrt_scale (show (0:ℝ) ≤ 2 by norm_num) (by norm_num) k
    have e2 := sqrt_scale (show (0:ℝ) ≤ 32 by norm_num) (by norm_num) k
    calc _ = 2*(G*√κ₂)*((1/16:ℝ)^k*√(2^k)) + N*(G*√κ₁)*((1/16:ℝ)^k*√(32^k)) := by ring
      _ ≤ 2*(G*√κ₂)*(1/2)^k + N*(G*√κ₁)*(1/2)^k := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum fun k _ => key k).trans ?_
  rw [← Finset.mul_sum, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [geom_sum_eq (by norm_num), div_le_iff_of_neg (by norm_num)]
  have : (0:ℝ) ≤ (1/2)^K := by positivity
  linarith

end OracleCount.GridH1
