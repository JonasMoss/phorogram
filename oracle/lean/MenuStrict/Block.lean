module

public import MenuStrict.Flatten
public import MenuStrict.Maximal
import Mathlib.Tactic

/-! # The gain in one block has positive probability

A Brownian path on [0,L] is tame around c with probability at least 1/2 (`tame_prob`), and then one
of finitely many shifts leads to a path with a gain. So the path itself has a gain with a
probability that is bounded below, whatever L, c and the rules outside the block are
(`block_prob`). -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.MenuStrict
open HaarRisk CountGap

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℝ → Ω → ℝ} {A : ℝ → ℝ}
  {L u v c b ε : ℝ} {G : Set ℝ}

section
variable (h : GaussianClock μ X A) (hA : ∀ t ∈ Icc 0 L, A t = t) (hG : G.Countable)
include h hA hG

theorem near_prob (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ L) (hε : 0 < ε) :
    μ.real {ω | ∃ x ∈ G ∩ Icc u v, ε ≤ |X x ω - X u ω|} ≤ 2048*(v-u)^2/ε^4 := by
  have e (x) (hx : x ∈ Icc u v) : A x = x := hA x ⟨hu.trans hx.1, hx.2.trans hv⟩
  have := max_prob h huv (fun x hx => by
    rw [e u ⟨le_rfl, huv⟩, e v ⟨huv, le_rfl⟩, e x hx]; exact hx) hε hG
  rwa [e u ⟨le_rfl, huv⟩, e v ⟨huv, le_rfl⟩] at this

theorem sup_prob (hu : 0 ≤ u) (hc : c ∈ Icc u v) (hv : v ≤ L) (hε : 0 < ε) :
    μ.real {ω | ∃ x ∈ G ∩ Icc u v, ε ≤ |X x ω - X c ω|} ≤ 32768*(v-u)^2/ε^4 := by
  have := h.gaussian.isProbabilityMeasure
  have h1 := near_prob h hA (hG.insert c) hu (hc.1.trans hc.2) hv (half_pos hε)
  have e : 2048*(v-u)^2/(ε/2)^4 = 32768*(v-u)^2/ε^4 := by field_simp; ring
  rw [e] at h1
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans h1
  rintro ω ⟨x, ⟨hx, hx'⟩, h2⟩
  by_contra hcon
  have a1 : |X x ω - X u ω| < ε/2 := by
    by_contra h3
    exact hcon ⟨x, ⟨mem_insert_of_mem _ hx, hx'⟩, not_lt.1 h3⟩
  have a2 : |X c ω - X u ω| < ε/2 := by
    by_contra h3
    exact hcon ⟨c, ⟨mem_insert _ _, hc⟩, not_lt.1 h3⟩
  have := abs_sub_le (X x ω) (X u ω) (X c ω)
  rw [abs_sub_comm (X u ω)] at this
  linarith

/-- Linear growth away from c. -/
theorem grow_prob (hb : 65536 ≤ b) (hc : c ∈ Icc 0 L) (hGL : G ⊆ Icc 0 L) :
    μ.real {ω | ∃ x ∈ G, b ≤ |x-c| ∧ |x-c|/4 < |X x ω - X c ω|} ≤ 1/8 := by
  have := h.gaussian.isProbabilityMeasure
  have hb0 : 0 < b := by linarith
  let F (k : ℕ) : Set Ω := {ω | ∃ x ∈ G ∩ Icc (max 0 (c-2^(k+1)*b)) (min L (c+2^(k+1)*b)),
    2^k*b/4 ≤ |X x ω - X c ω|}
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt L (one_lt_two : (1:ℝ) < 2)
  have hF (k : ℕ) : μ.real (F k) ≤ 1/32 * (1/4)^k := by
    have hp : 0 < 2^(k+1)*b := by positivity
    have h1 := sup_prob h hA hG (u := max 0 (c-2^(k+1)*b)) (v := min L (c+2^(k+1)*b)) (c := c)
      (ε := 2^k*b/4) (le_max_left _ _) ⟨max_le hc.1 (by linarith), le_min hc.2 (by linarith)⟩
      (min_le_left _ _) (by positivity)
    refine h1.trans ?_
    set l := min L (c+2^(k+1)*b) - max 0 (c-2^(k+1)*b)
    have l1 : l ≤ 2^k*b*4 := by
      have := min_le_right L (c+2^(k+1)*b)
      have := le_max_right 0 (c-2^(k+1)*b)
      have : (2:ℝ)^(k+1)*b = 2^k*b*2 := by ring
      linarith
    have l0 : 0 ≤ l := sub_nonneg.2 ((max_le hc.1 (by linarith)).trans
      (le_min hc.2 (by linarith : c ≤ _)))
    have l2 : l^2 ≤ (2^k*b*4)^2 := pow_le_pow_left₀ l0 l1 2
    have e1 : ((1:ℝ)/4)^k = 1/(2^k)^2 := by
      rw [one_div_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
    rw [e1, div_le_iff₀ (by positivity)]
    have hq : (0:ℝ) < 2^k := by positivity
    set q : ℝ := 2^k
    have e2 : 1/32*(1/q^2)*(q*b/4)^4 = q^2*b^2*b^2/8192 := by field_simp; ring
    rw [e2]
    have b2 : (65536:ℝ)^2 ≤ b^2 := pow_le_pow_left₀ (by norm_num) hb 2
    have : q^2*b^2*65536^2 ≤ q^2*b^2*b^2 := mul_le_mul_of_nonneg_left b2 (by positivity)
    nlinarith
  have hsub : {ω | ∃ x ∈ G, b ≤ |x-c| ∧ |x-c|/4 < |X x ω - X c ω|} ⊆ ⋃ k ∈ Finset.range K, F k := by
    rintro ω ⟨x, hx, h1, h2⟩
    have hx' := hGL hx
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near ((one_le_div hb0).2 h1) (one_lt_two : (1:ℝ) < 2)
    rw [le_div_iff₀ hb0] at hk1
    rw [div_lt_iff₀ hb0] at hk2
    have h3 := abs_lt.1 hk2
    refine mem_iUnion₂.2 ⟨k, Finset.mem_range.2 ?_, x, ⟨hx, max_le hx'.1 (by linarith),
      le_min hx'.2 (by linarith)⟩, by linarith⟩
    by_contra hc'
    have a1 : (2:ℝ)^K ≤ 2^k := pow_le_pow_right₀ one_le_two (not_lt.1 hc')
    have a2 : |x-c| ≤ L := abs_le.2 ⟨by linarith [hx'.1, hc.2], by linarith [hx'.2, hc.1]⟩
    nlinarith [pow_pos (two_pos : (0:ℝ) < 2) k]
  calc _ ≤ μ.real (⋃ k ∈ Finset.range K, F k) := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ k ∈ Finset.range K, μ.real (F k) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range K, 1/32 * (1/4:ℝ)^k := Finset.sum_le_sum fun k _ => hF k
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
        (by norm_num)).sum_le_tsum (Finset.range K) fun _ _ => by positivity
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at this
      norm_num at this ⊢
      linarith

end

/-- **Tame paths.** The mesh and the bound R do not depend on L and c. -/
theorem tame_prob (hb : 65536 ≤ b) (hε : 0 < ε) : ∃ (N : ℕ) (R : ℝ), 0 < N ∧
    ∀ (X : ℝ → Ω → ℝ) (A : ℝ → ℝ) (L c : ℝ) (G : Set ℝ), GaussianClock μ X A →
      (∀ t ∈ Icc 0 L, A t = t) → b ≤ c → c+b ≤ L → G.Countable → G ⊆ Icc 0 L →
      1/2 ≤ μ.real {ω | Tame G (fun t => X t ω) c (b/N) ε R N} := by
  have hb0 : 0 < b := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (32768*b^2/ε^4)
  have hN0 : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  refine ⟨N, 32*b, by exact_mod_cast hN0, fun X A L c G h hA hc hL hG hGL => ?_⟩
  have := h.gaussian.isProbabilityMeasure
  set d := b/N with hd
  have hd0 : 0 < d := by positivity
  have hNd : N*d = b := by rw [hd]; field_simp
  have hcL : c ∈ Icc 0 L := ⟨by linarith, by linarith⟩
  have hnode (i : ℕ) (hi : i ≤ 2*N) : c + node d N i ∈ Icc (c-b) (c+b) := by
    have h1 : (i:ℝ) ≤ 2*N := by exact_mod_cast hi
    have h2 : (0:ℝ) ≤ i := by positivity
    unfold node
    constructor <;> nlinarith
  let F₁ : Set Ω := ⋃ i ∈ Finset.range (2*N), {ω | ∃ x ∈ G ∩ Icc (c + node d N i)
    (c + node d N (i+1)), ε ≤ |X x ω - X (c + node d N i) ω|}
  let J : Set ℝ := (fun i : ℕ => c + node d N i) '' Iic (2*N)
  let F₂ : Set Ω := {ω | ∃ x ∈ J ∩ Icc (c-b) (c+b), 32*b ≤ |X x ω - X c ω|}
  let F₃ : Set Ω := {ω | ∃ x ∈ G, b ≤ |x-c| ∧ |x-c|/4 < |X x ω - X c ω|}
  have h1 : μ.real F₁ ≤ 1/8 := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have (i) (hi : i ∈ Finset.range (2*N)) : μ.real {ω | ∃ x ∈ G ∩ Icc (c + node d N i)
        (c + node d N (i+1)), ε ≤ |X x ω - X (c + node d N i) ω|} ≤ 2048*d^2/ε^4 := by
      have hi := Finset.mem_range.1 hi
      have a1 := hnode i hi.le
      have a2 := hnode (i+1) hi
      have := near_prob h hA hG (u := c + node d N i) (v := c + node d N (i+1)) (ε := ε)
        (by linarith [a1.1]) (by rw [node_succ]; linarith) (by linarith [a2.2]) hε
      rwa [show c + node d N (i+1) - (c + node d N i) = d by rw [node_succ]; ring] at this
    refine (Finset.sum_le_sum this).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    have e : 2*(N:ℝ)*(2048*d^2/ε^4) = (32768*b^2/ε^4)/N/8 := by rw [hd]; field_simp; norm_num
    rw [e]
    have := (div_le_one hN0).2 hN.le
    linarith
  have h2 : μ.real F₂ ≤ 1/8 := by
    have := sup_prob h hA (Set.Countable.image (Set.to_countable (Iic (2*N)))
      (fun i : ℕ => c + node d N i)) (u := c-b) (v := c+b) (c := c)
      (ε := 32*b) (by linarith) ⟨by linarith, by linarith⟩ hL (by positivity)
    refine this.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have b2 : (1:ℝ) ≤ b^2 := one_le_pow₀ (by linarith)
    have : b^2 ≤ b^2*b^2 := le_mul_of_one_le_right (by positivity) b2
    nlinarith
  have h3 : μ.real F₃ ≤ 1/8 := grow_prob h hA hG hb hcL hGL
  have hcov : (univ : Set Ω) ⊆ {ω | Tame G (fun t => X t ω) c d ε (32*b) N} ∪ (F₁ ∪ F₂ ∪ F₃) := by
    intro ω _
    by_cases hω : ω ∈ F₁ ∪ F₂ ∪ F₃
    · exact .inr hω
    left
    simp only [mem_union, not_or] at hω
    obtain ⟨⟨a1, a2⟩, a3⟩ := hω
    refine ⟨fun i hi x hx => ?_, fun i hi => ?_, fun x hx hxc => ?_⟩
    · by_contra hc'
      exact a1 (mem_iUnion₂.2 ⟨i, Finset.mem_range.2 hi, x, hx, (not_le.1 hc').le⟩)
    · by_contra hc'
      exact a2 ⟨_, ⟨⟨i, hi, rfl⟩, hnode i hi⟩, (not_le.1 hc').le⟩
    · by_contra hc'
      exact a3 ⟨x, hx, hNd ▸ hxc, not_le.1 hc'⟩
  have h4 := measureReal_mono hcov (measure_ne_top μ _)
  rw [probReal_univ] at h4
  have h5 := measureReal_union_le (μ := μ) {ω | Tame G (fun t => X t ω) c d ε (32*b) N}
    (F₁ ∪ F₂ ∪ F₃)
  have h6 := measureReal_union_le (μ := μ) (F₁ ∪ F₂) F₃
  have h7 := measureReal_union_le (μ := μ) F₁ F₂
  linarith

/-! ### The least cost as a function of the path -/

/-- The ends of [0,L] and all knots of trees. -/
def allKnots (S' : Finset ℝ) (L : ℝ) : Set ℝ := {0, L} ∪ ⋃ T : Shape S', {t | t ∈ knots T 0 L}

variable {S' : Finset ℝ} {a : ℝ → ℝ → ℝ → Prop}

theorem allKnots_countable : (allKnots S' L).Countable :=
  (Set.toFinite _).countable.union (countable_iUnion fun _ => (List.finite_toSet _).countable)

theorem allKnots_sub (hs : ∀ p ∈ S', p ∈ Ioo (0:ℝ) 1) (hL : 0 < L) : allKnots S' L ⊆ Icc 0 L := by
  rintro t (ht | ht)
  · rcases ht with rfl | rfl
    exacts [⟨le_rfl, hL.le⟩, ⟨hL.le, le_rfl⟩]
  · obtain ⟨T, hT⟩ := mem_iUnion.1 ht
    have := knots_in hs T hL t hT
    exact ⟨this.1.le, this.2.le⟩

theorem low_congr {B B' : ℝ → ℝ} (h : ∀ t ∈ allKnots S' L, B t = B' t) :
    low S' a L B = low S' a L B' :=
  iInf_congr fun T => cost_congr T.1 (h 0 (.inl (.inl rfl))) (h L (.inl (.inr rfl)))
    fun t ht => h t (.inr (mem_iUnion.2 ⟨T.1, ht⟩))

theorem treeCost_meas (T : Shape S') (u v : ℝ) : Measurable fun w : ℝ → ℝ => treeCost w T u v := by
  induction T generalizing u v with
  | leaf =>
    simp only [treeCost_leaf, binCost]
    exact measurable_const.add ((((measurable_pi_apply v).sub (measurable_pi_apply u)).pow_const 2).div_const _)
  | fork p L R ih jh =>
    simp only [treeCost_fork]
    exact (ih _ _).add (jh _ _)

theorem low_meas : Measurable (low S' a L) := Measurable.iInf fun T => treeCost_meas T.1 0 L

theorem Cheap.mono {r r' : ℝ} {φ : ℝ → ℝ} (h : Cheap r φ) (hr : r ≤ r') : Cheap r' φ :=
  let ⟨l, h1, h2, h3⟩ := h
  ⟨l, fun q hq => (h1 q hq).trans hr, h2, h3⟩

variable {S : Finset ℝ} {s0 d M m p : ℝ}

/-- **The gain in one block.** Neither the probability q nor the size ε of the gain depends on L, on
the place c of the block, or on what is allowed outside it. -/
theorem block_prob (h : Menu S s0 d M m p) (hM : M ∈ S) (hm : m ∈ S) :
    ∃ D q ε : ℝ, 0 < D ∧ 0 < q ∧ 0 < ε ∧
      ∀ S' : Finset ℝ, S ⊆ S' → p ∈ S' → (∀ s ∈ S', s0 ≤ s ∧ s ≤ 1-s0) →
      ∀ (X : ℝ → Ω → ℝ) (A : ℝ → ℝ) (L c : ℝ) (a a' : ℝ → ℝ → ℝ → Prop), GaussianClock μ X A →
        (∀ t ∈ Icc 0 L, A t = t) → D ≤ c → c+D ≤ L →
        (∀ s ∈ S, ∀ u v, a s u v) → (∀ s u v, a s u v → a' s u v) →
        (∀ s u v, c-D ≤ u → v ≤ c+D → u < v → a s u v → s ∈ S) →
        (∀ u v, c-D ≤ u → v ≤ c+D → a' p u v) →
        q ≤ μ.real {ω | low S' a' L (fun t => X t ω) + ε ≤ low S' a L (fun t => X t ω)} := by
  classical
  have h0 := h.h0
  set b := max 65536 (40/s0) with hb
  have b1 : 65536 ≤ b := le_max_left _ _
  have b2 : 40/s0 ≤ b := le_max_right _ _
  have hb0 : 0 < b := by linarith
  obtain ⟨W, η₀, ε, hη₀, hε, hW, hgain⟩ := gain h hM hm b2
  set η := min η₀ b with hη
  have η0 : 0 < η := lt_min hη₀ hb0
  obtain ⟨N, R, hN, htame⟩ := tame_prob (Ω := Ω) (μ := μ) b1 (by positivity : 0 < η/4)
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hNd : N*(b/N) = b := by field_simp
  have hd0 : 0 < b/N := by positivity
  have hdb : b/N ≤ b := div_le_self hb0.le (by exact_mod_cast hN)
  obtain ⟨V, hV, hflat⟩ := flatten hd0 hN η0 (by rw [hNd]; exact min_le_right _ _) R
  -- the shifts
  have hcheap : ∀ j ∈ V ×ˢ W, Cheap (2*b) fun x => j.1 x + j.2 x := by
    intro j hj
    obtain ⟨j1, j2⟩ := Finset.mem_product.1 hj
    refine ((hV _ j1).mono (by rw [hNd]; linarith)).add ?_
    obtain ⟨H, u, v, hu, hv, e⟩ := hW _ j2
    have cvx {s x y : ℝ} (hs : s0 ≤ s ∧ s ≤ 1-s0) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
        |x+s*(y-x)| ≤ 1 := by
      have hx := abs_le.1 hx
      have hy := abs_le.1 hy
      have hs0 : 0 ≤ s := by linarith [hs.1]
      have hs1 : 0 ≤ 1-s := by linarith [hs.2]
      rw [show x+s*(y-x) = (1-s)*x+s*y by ring, abs_le]
      constructor <;> nlinarith [mul_le_mul_of_nonneg_left hx.1 hs1,
        mul_le_mul_of_nonneg_left hx.2 hs1, mul_le_mul_of_nonneg_left hy.1 hs0,
        mul_le_mul_of_nonneg_left hy.2 hs0]
    have a1 := cvx h.hM hu hv
    have a3 := cvx h.hm a1 hv
    have a2 := cvx h.hp a1 a3
    have hr : (1:ℝ) ≤ 2*b := by linarith
    rw [e]
    exact Cheap.tents (hu.trans hr) (a1.trans hr) (a2.trans hr) (a3.trans hr) (hv.trans hr)
  choose! v hv using fun j hj => (hcheap j hj).shift (μ := μ)
  set n := (V ×ˢ W).card
  set K := ∑ j ∈ V ×ˢ W, Real.exp (v j) with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  set r := 4*(K+1) with hr
  have hr0 : 0 < r := by positivity
  refine ⟨2*b, 1/(4*(n+1)*r), ε, by positivity, by positivity, hε, fun S' hsub hpS hs' X A L c a a' hX hA
    hc hL ha haa hac hap => ?_⟩
  have := hX.gaussian.isProbabilityMeasure
  have hin := menu_in h0 hs'
  have hL0 : 0 < L := by linarith
  let G : Set ℝ := allKnots S' L ∪ (insert c ((fun i : ℕ => c + node (b/N) N i) '' Iic (2*N)))
  have hGc : G.Countable := allKnots_countable.union
    ((Set.Countable.image (Set.to_countable _) _).insert _)
  have hGL : G ⊆ Icc 0 L := by
    refine union_subset (allKnots_sub hin hL0) (insert_subset ⟨by linarith, by linarith⟩ ?_)
    rintro _ ⟨i, hi, rfl⟩
    have h1 : (i:ℝ) ≤ 2*N := by exact_mod_cast hi
    have h2 : (0:ℝ) ≤ i := by positivity
    change c + node (b/N) N i ∈ _
    unfold node
    constructor <;> nlinarith
  have hcG : c ∈ G := .inr (mem_insert _ _)
  let E : Set (ℝ → ℝ) := {w | low S' a' L w + ε ≤ low S' a L w}
  have mE : MeasurableSet E := measurableSet_le (low_meas.add_const _) low_meas
  have hshift : ∀ j ∈ V ×ˢ W, ∃ f : ℝ → ℝ, (∀ x ∈ Icc 0 L, f x = j.1 (x-c) + j.2 (x-c)) ∧
      ∀ s > 0, ∀ E, MeasurableSet E → μ {ω | (fun x => X x ω + f x) ∈ E} ≤
        ENNReal.ofReal s * μ {ω | (fun x => X x ω) ∈ E} + ENNReal.ofReal (Real.exp (v j)/s) :=
    fun j hj => hv j hj X A L c hX hA hc hL
  choose! f hf1 hf2 using hshift
  have hcov : {ω | Tame G (fun t => X t ω) c (b/N) (η/4) R N} ⊆
      ⋃ j ∈ V ×ˢ W, {ω | (fun x => X x ω + f j x) ∈ E} := by
    intro ω hω
    obtain ⟨φ₁, hφ₁, hF⟩ := hflat G (fun t => X t ω) c hcG
      (fun i hi => .inr (mem_insert_of_mem _ ⟨i, hi, rfl⟩)) hω
    let B₀ : ℝ → ℝ := fun x => if x ∈ G then X x ω + φ₁ (x-c) else X c ω + φ₁ (c-c)
    have hB1 : ∀ x ∈ G, B₀ x = X x ω + φ₁ (x-c) := fun x hx => ite_eq_left hx
    have hB2 : ∀ x ∉ G, B₀ x = B₀ c := fun x hx => (ite_eq_right hx).trans (hB1 c hcG).symm
    have hF := hF B₀ hB1 hB2
    rw [hNd] at hF
    have hF' : Flat B₀ c b η₀ := ⟨fun x hx => (hF.near x hx).trans (min_le_left _ _), hF.far⟩
    obtain ⟨φ₂, hφ₂, hg⟩ := hgain S' hsub hpS hs' L c B₀ a a' (by linarith) (by linarith) hF' ha haa
      (fun s u v h1 h2 => hac s u v (by linarith) (by linarith))
      (fun u v h1 h2 => hap u v (by linarith) (by linarith))
    have hj : (φ₁, φ₂) ∈ V ×ˢ W := Finset.mem_product.2 ⟨hφ₁, hφ₂⟩
    refine mem_iUnion₂.2 ⟨(φ₁, φ₂), hj, ?_⟩
    have e (t : ℝ) (ht : t ∈ allKnots S' L) :
        X t ω + f (φ₁, φ₂) t = B₀ t + φ₂ (t-c) := by
      rw [hB1 t (.inl ht), hf1 _ hj t (allKnots_sub hin hL0 ht), add_assoc]
    change low S' a' L (fun x => X x ω + f (φ₁, φ₂) x) + ε ≤
      low S' a L (fun x => X x ω + f (φ₁, φ₂) x)
    rwa [low_congr e, low_congr e]
  have h1 := htame X A L c G hX hA (by linarith) (by linarith) hGc hGL
  have h2 : ∀ j ∈ V ×ˢ W, μ.real {ω | (fun x => X x ω + f j x) ∈ E} ≤
      r * μ.real {ω | (fun x => X x ω) ∈ E} + Real.exp (v j)/r := fun j hj => by
    have := ENNReal.toReal_mono (by finiteness) (hf2 j hj r hr0 E mE)
    rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hr0.le, ENNReal.toReal_ofReal (by positivity)] at this
  have h3 := ((h1.trans (measureReal_mono hcov (measure_ne_top _ _))).trans
    (measureReal_biUnion_finset_le _ _)).trans (Finset.sum_le_sum h2)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div, ← hK] at h3
  have h4 : K/r ≤ 1/4 := by rw [div_le_iff₀ hr0, hr]; linarith
  set P := μ.real {ω | (fun x => X x ω) ∈ E} with hP
  have hP0 : 0 ≤ P := measureReal_nonneg
  change _ ≤ P
  rw [div_le_iff₀ (by positivity)]
  have : (n:ℝ)*(r*P) ≤ (n+1)*(r*P) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  linarith

end OracleCount.MenuStrict
