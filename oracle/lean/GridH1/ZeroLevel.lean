module

public import GridH1.StepTotal

/-! # The level of two adjacent bins, for a density with zeros

As `Level` and `StepTotal`, but the lower bound for f is taken on the two bins only. Every pair of
bins fits at scale K. So the level is at most K, also for bins that touch a zero of f. The step of
the chain sum keeps the same bound, because the bins of one level lie in one interval on which f
has one lower bound m, and m cancels. -/

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk
variable {f g : ℝ → ℝ} {c κ₁ κ₂ : ℝ} {n G K k a b : ℕ}

/-- The grid cells from a to b fit at scale k, with the infimum of f over these cells. -/
def LocFits (f g : ℝ → ℝ) (c : ℝ) (n G K k a b : ℕ) : Prop :=
  K ≤ k ∨ ∃ m, 0 < m ∧ (∀ x ∈ Icc ((a:ℝ)/G) ((b:ℝ)/G), m ≤ f x) ∧
    Fits g (c*m/(G^2*n)) (c*n*m/G^2) G k a b

/-- The least scale at which the cells from a to b fit. It is at most K. -/
def locLev (f g : ℝ → ℝ) (c : ℝ) (n G K a b : ℕ) : ℕ := sInf {k | LocFits f g c n G K k a b}

theorem locLev_fits (f g : ℝ → ℝ) (c : ℝ) (n G K a b : ℕ) :
    LocFits f g c n G K (locLev f g c n G K a b) a b :=
  Nat.sInf_mem (s := {k | LocFits f g c n G K k a b}) ⟨K, .inl le_rfl⟩

theorem locLev_le (f g : ℝ → ℝ) (c : ℝ) (n G K a b : ℕ) : locLev f g c n G K a b ≤ K :=
  Nat.sInf_le (.inl le_rfl)

/-- The level as a number of scales. -/
theorem locLev_card (f g : ℝ → ℝ) (c : ℝ) (n G K a b : ℕ) : locLev f g c n G K a b ≤
    ((Finset.range K).filter fun k => ¬ LocFits f g c n G K k a b).card := by
  calc locLev f g c n G K a b = (Finset.range (locLev f g c n G K a b)).card :=
        (Finset.card_range _).symm
    _ ≤ _ := Finset.card_le_card fun k hk => by
      have h4 := Finset.mem_range.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (h4.trans_le (locLev_le f g c n G K a b)), fun h => (Nat.sInf_le h).not_gt h4⟩

/-- Total weight of ends that lie in one interval that fits. -/
theorem ends_sum (hG : 0 < G)
    (hg : ∀ u v, IntervalIntegrable (fun x => g x ^ 2) volume u v) {N : ℝ} (hN : 0 ≤ N)
    (hab : a ≤ b) {e : ℕ} (hbe : b < e) (hf : Fits g κ₁ κ₂ G k a e) {S : Finset ℕ}
    (hsub : S ⊆ Finset.Ioc b e) :
    ∑ c ∈ S, (1/√(gridLen G b c) + N*(√(gridLen G b c)*√(gridLen G a c * gridE g G a c))) ≤
      2*(G*√(κ₂*2^k)) + N*(G*√(κ₁*32^k)) := by
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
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

/-- The bound for the probability of a count in the grid cells from a to b. -/
def massAtom (f : ℝ → ℝ) (C : ℝ) (n G a b : ℕ) : ℝ :=
  min 1 (C/√(n*(gridTime f G b - gridTime f G a)))

/-- Total weight of the ends of one level below K, with the number of admissible counts. -/
theorem loc_group (hD : Dens f g) (hn : 0 < n) (hG : 0 < G) {C : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hab : a ≤ b) (H : ℕ) (hk : k < K) :
    ∑ x ∈ (Finset.Ioc b H).filter (fun x => locLev f g c n G K a x = k),
      (2*n*(gridLen G b x*√(gridLen G a x * gridE g G a x)) + 1)*massAtom f C n G b x ≤
      C*√c*(2*√(2^k) + 2*√(32^k)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hG' : (0:ℝ) < G := by exact_mod_cast hG
  set S := (Finset.Ioc b H).filter fun x => locLev f g c n G K a x = k
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty]; positivity
  obtain ⟨e, heS, hmax⟩ := Finset.exists_max_image S id hne
  obtain ⟨he1, he2⟩ := Finset.mem_filter.mp heS
  have hbe : b < e := (Finset.mem_Ioc.mp he1).1
  have hfit := locLev_fits f g c n G K a e
  rw [he2] at hfit
  obtain ⟨m, hm, hlow, hf⟩ := hfit.resolve_left (by omega)
  have hsub : S ⊆ Finset.Ioc b e := fun x hx =>
    Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hx).1).1, hmax x hx⟩
  have hs : 0 < √(n*m) := by positivity
  have hterm : ∀ x ∈ S, (2*n*(gridLen G b x*√(gridLen G a x * gridE g G a x)) + 1)*
      massAtom f C n G b x ≤ C/√(n*m)*(1/√(gridLen G b x) +
        2*n*(√(gridLen G b x)*√(gridLen G a x * gridE g G a x))) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_Ioc.mp (hsub hx)
    have hL : 0 < gridLen G b x := div_pos (sub_pos.mpr (by exact_mod_cast hx1)) hG'
    have hmass : m*gridLen G b x ≤ gridTime f G x - gridTime f G b := by
      rw [gridTime, gridTime, prim_sub hD.cont]
      have h1 := intervalIntegral.integral_mono_on (μ := volume) (a := (b:ℝ)/G) (b := (x:ℝ)/G)
        (grid_le G hx1.le) (f := fun _ => m) (g := f) intervalIntegrable_const
        (hD.cont.intervalIntegrable _ _) fun y hy => hlow y
          ⟨(grid_le G hab).trans hy.1, hy.2.trans (grid_le G hx2)⟩
      rw [intervalIntegral.integral_const, smul_eq_mul, ← sub_div] at h1
      rw [gridLen, mul_comm]; exact h1
    have h1 : massAtom f C n G b x ≤ C/(√(n*m)*√(gridLen G b x)) := by
      refine (min_le_right _ _).trans ?_
      rw [← sqrt_mul (by positivity)]
      refine div_le_div_of_nonneg_left hC (by positivity) (sqrt_le_sqrt ?_)
      rw [mul_assoc]; gcongr
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
    have hy : 0 < √(gridLen G b x) := by positivity
    have e2 : gridLen G b x = √(gridLen G b x)*√(gridLen G b x) := (mul_self_sqrt hL.le).symm
    set y := √(gridLen G b x)
    rw [e2]
    field_simp
    ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (ends_sum hG hD.sq
    (by positivity : (0:ℝ) ≤ 2*n) hab hbe hf hsub) (by positivity)).trans (le_of_eq ?_)
  have e1 : √(c*n*m/G^2*2^k) = √c*√(n*m)/G*√(2^k) := by
    rw [sqrt_mul (by positivity), sqrt_div (by positivity), sqrt_sq hG'.le, mul_assoc,
      sqrt_mul hc.le]
  have e2 : √(c*m/(G^2*n)*32^k) = √c*√(n*m)/(G*n)*√(32^k) := by
    rw [sqrt_mul (by positivity), show c*m/(G^2*n) = c*(n*m)/(G*n)^2 by field_simp,
      sqrt_div (by positivity), sqrt_sq (by positivity), sqrt_mul hc.le]
  rw [e1, e2]
  field_simp

/-- Total weight of all ends, discounted by the level. -/
theorem loc_total (hD : Dens f g) (hn : 0 < n) (hG : 0 < G) {C : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hab : a ≤ b) (K : ℕ) :
    ∑ x ∈ Finset.Ioc b G, (1/16:ℝ)^(locLev f g c n G K a x) *
      (min ((n:ℝ)+1) (2*n*(gridLen G b x*√(gridLen G a x * gridE g G a x)) + 1)*
        massAtom f C n G b x) ≤ 8*(C*√c) + (1/16)^K*(G*(n+1)) := by
  have hat (x : ℕ) : 0 ≤ massAtom f C n G b x := le_min zero_le_one (by positivity)
  have hmap : ∀ x ∈ Finset.Ioc b G, locLev f g c n G K a x ∈ Finset.range (K+1) := fun x _ =>
    Finset.mem_range_succ_iff.mpr (locLev_le f g c n G K a x)
  rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.sum_range_succ]
  refine add_le_add ?_ ?_
  · have key (k : ℕ) (hk : k ∈ Finset.range K) :
        ∑ x ∈ (Finset.Ioc b G).filter (fun x => locLev f g c n G K a x = k),
          (1/16:ℝ)^(locLev f g c n G K a x) *
          (min ((n:ℝ)+1) (2*n*(gridLen G b x*√(gridLen G a x * gridE g G a x)) + 1)*
            massAtom f C n G b x) ≤ 4*(C*√c)*(1/2)^k := by
      rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], ← Finset.mul_sum]
      have h1 := (Finset.sum_le_sum fun x (_ : x ∈ (Finset.Ioc b G).filter
        (fun x => locLev f g c n G K a x = k)) => mul_le_mul_of_nonneg_right
          (min_le_right ((n:ℝ)+1)
            (2*n*(gridLen G b x*√(gridLen G a x * gridE g G a x)) + 1)) (hat x)).trans
        (loc_group hD hn hG hC hc hab G (Finset.mem_range.mp hk))
      refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
      have e1 := sqrt_scale (show (0:ℝ) ≤ 2 by norm_num) (by norm_num) k
      have e2 := sqrt_scale (show (0:ℝ) ≤ 32 by norm_num) (by norm_num) k
      calc _ = C*√c*(2*((1/16:ℝ)^k*√(2^k)) + 2*((1/16:ℝ)^k*√(32^k))) := by ring
        _ ≤ C*√c*(2*(1/2)^k + 2*(1/2)^k) := by gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum key).trans ?_
    rw [← Finset.mul_sum]
    have : ∑ k ∈ Finset.range K, (1/2:ℝ)^k ≤ 2 := by
      rw [geom_sum_eq (by norm_num), div_le_iff_of_neg (by norm_num)]
      have : (0:ℝ) ≤ (1/2)^K := by positivity
      linarith
    calc _ ≤ 4*(C*√c)*2 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  · rw [Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2], ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h2 (x : ℕ) : min ((n:ℝ)+1)
        (2*n*(gridLen G b x*√(gridLen G a x * gridE g G a x)) + 1)*massAtom f C n G b x ≤
        n+1 := by
      calc _ ≤ ((n:ℝ)+1)*massAtom f C n G b x :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (hat x)
        _ ≤ ((n:ℝ)+1)*1 := by gcongr; exact min_le_left _ _
        _ = _ := mul_one _
    refine (Finset.sum_le_card_nsmul _ _ _ fun x _ => h2 x).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans ?_)
    rw [Nat.card_Ioc]; omega

end OracleCount.GridH1
