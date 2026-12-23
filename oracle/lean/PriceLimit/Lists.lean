module

public import PriceLimit.Leaves
import Mathlib.Tactic

/-! # The list of the active leaves

A leaf is active if it is not wild and contains a block at which the path is close to the level.
`listOf` is the finite set of the active leaves with their integer levels. Its size is bounded in
`list_card`. The set of all possible lists does not depend on the path or on the curve, and
`fam_card` counts it. `listOf_mem` says that the list of a curve is one of them. -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.PriceLimit
open SharpRisk SharpCount.Mesh Classical

variable {d δ Λ A₀ : ℝ} {b I M i k : ℕ} {g u : ℕ → ℝ}

/-- Block k lies in an active leaf. -/
def Act (d δ : ℝ) (b I M : ℕ) (g u : ℕ → ℝ) (k : ℕ) : Prop :=
  ¬ Wild d b (lvl d δ b I u k) g (k/4^(lvl d δ b I u k)) ∧
    ∃ k' < M*4^I, k'/4^(lvl d δ b I u k) = k/4^(lvl d δ b I u k) ∧
      |path d g (k'*b) - lev d δ b I (path d g) u k| ≤ 2*(4*lgt (b*d))*√(b*d)

/-- The blocks in active leaves. -/
def actB (d δ : ℝ) (b I M : ℕ) (g u : ℕ → ℝ) : Finset ℕ :=
  (leafB d δ b I M u).filter (Act d δ b I M g u)

/-- The leaf of block k with its level. -/
def tag (d δ : ℝ) (b I : ℕ) (W u : ℕ → ℝ) (k : ℕ) : ℕ × ℕ × ℤ :=
  (lvl d δ b I u k, k/4^(lvl d δ b I u k),
    lbl d δ b W u (lvl d δ b I u k) (k/4^(lvl d δ b I u k)))

/-- The active leaves with their levels. -/
def listOf (d δ : ℝ) (b I M : ℕ) (g u : ℕ → ℝ) : Finset (ℕ × ℕ × ℤ) :=
  (actB d δ b I M g u).image (tag d δ b I (path d g) u)

/-- Block k lies in an interval of the list f. -/
def Cov (f : Finset (ℕ × ℕ × ℤ)) (k : ℕ) : Prop := ∃ p ∈ f, k/4^p.1 = p.2.1

/-- An interval of f that contains block k. -/
def sel (f : Finset (ℕ × ℕ × ℤ)) (k : ℕ) : ℕ × ℕ × ℤ :=
  if h : Cov f k then h.choose else (0, 0, 0)

/-- The blocks of the list f. -/
def covB (I M : ℕ) (f : Finset (ℕ × ℕ × ℤ)) : Finset ℕ := (Finset.range (M*4^I)).filter (Cov f)

theorem act_congr {k₀ : ℕ} (hk₀ : k₀ ∈ actB d δ b I M g u) (hk : k < M*4^I)
    (h : k/4^(lvl d δ b I u k₀) = k₀/4^(lvl d δ b I u k₀)) :
    k ∈ actB d δ b I M g u ∧ tag d δ b I (path d g) u k = tag d δ b I (path d g) u k₀ := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hk₀
  obtain ⟨h3, h4⟩ := lvl_same h1 hk h
  refine ⟨Finset.mem_filter.2 ⟨h3, ?_⟩, by unfold tag; rw [h4, h]⟩
  unfold Act lev at h2 ⊢
  rw [h4, h]; exact h2

/-- The list of a curve covers the blocks in active leaves, with the right levels. -/
theorem covB_listOf (d δ : ℝ) (b I M : ℕ) (g u : ℕ → ℝ) :
    covB I M (listOf d δ b I M g u) = actB d δ b I M g u := by
  ext k
  constructor
  · intro hk
    obtain ⟨h1, p, hp, h2⟩ := Finset.mem_filter.1 hk
    obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_image.1 hp
    exact (act_congr hk₀ (Finset.mem_range.1 h1) h2).1
  · intro hk
    have h1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).1
    exact Finset.mem_filter.2 ⟨h1, _, Finset.mem_image_of_mem _ hk, rfl⟩

theorem sel_listOf (hk : k ∈ actB d δ b I M g u) :
    sel (listOf d δ b I M g u) k = tag d δ b I (path d g) u k := by
  have h1 : Cov (listOf d δ b I M g u) k := ⟨_, Finset.mem_image_of_mem _ hk, rfl⟩
  rw [sel, dite_eq_left h1]
  obtain ⟨h2, h3⟩ := h1.choose_spec
  obtain ⟨k₀, hk₀, he⟩ := Finset.mem_image.1 h2
  rw [← he] at h3 ⊢
  exact (act_congr hk₀ (Finset.mem_range.1
    (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).1) h3).2.symm

/-- Height of the path over the level of the list f, at the start of block k. -/
def hgt (d δ : ℝ) (b : ℕ) (f : Finset (ℕ × ℕ × ℤ)) (k : ℕ) (g : ℕ → ℝ) : ℝ :=
  path d g (k*b) - (path d g (k/4^(sel f k).1*(4^(sel f k).1*b)) + (sel f k).2.2*(δ*√(b*d)))

theorem hgt_listOf (hk : k ∈ actB d δ b I M g u) :
    hgt d δ b (listOf d δ b I M g u) k g = path d g (k*b) - lev d δ b I (path d g) u k := by
  rw [hgt, sel_listOf hk]; rfl

theorem hgt_measurable (d δ : ℝ) (b : ℕ) (f : Finset (ℕ × ℕ × ℤ)) (k : ℕ) :
    Measurable (hgt d δ b f k) :=
  (path_measurable d _).sub ((path_measurable d _).add_const _)

theorem path_dep (d : ℝ) {x n : ℕ} (h : x ≤ n) : DependsOn (fun g => path d g x) (Iio n) := by
  intro g g' hg
  simp only [path]
  rw [Finset.sum_congr rfl fun l hl => hg l ((Finset.mem_range.1 hl).trans_le h)]

theorem hgt_dep (d δ : ℝ) (b : ℕ) (f : Finset (ℕ × ℕ × ℤ)) (k : ℕ) :
    DependsOn (hgt d δ b f k) (Iio (k*b)) := by
  intro g g' hg
  have h1 := path_dep d le_rfl hg
  have h2 := path_dep d (block_in (sel f k).1 k b).1 hg
  simp only at h1 h2
  rw [hgt, hgt, h1, h2]

/-! ### The size of a list -/

/-- At the start of an active leaf the path is close to the curve. -/
theorem act_start (hd : 0 < d) (hb : 0 < b) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h1 : b*d ≤ 1)
    (hk : k ∈ actB d δ b I M g u) :
    |path d g (k/4^(lvl d δ b I u k)*(4^(lvl d δ b I u k)*b)) -
      u (k/4^(lvl d δ b I u k)*(4^(lvl d δ b I u k)*b))| ≤
        4*(4*lgt (b*d))*√(4^(lvl d δ b I u k)*b*d) := by
  obtain ⟨-, hw, k', hk', he, h3⟩ := Finset.mem_filter.1 hk
  set i := lvl d δ b I u k
  set c := k/4^i
  have hL := one_le_lgt (by positivity : 0 ≤ (b:ℝ)*d) h1
  have h4 := lbl_close hd hb hδ (path d g) u i c
  have h5 : |path d g (k'*b) - path d g (c*(4^i*b))| ≤ 4*lgt (b*d)*√(4^i*b*d) := by
    by_contra h
    have h6 := block_in i k' b
    rw [he] at h6
    exact hw ⟨k'*b, h6.1, (Nat.mul_le_mul_right b (Nat.le_succ k')).trans h6.2, not_le.1 h⟩
  have h7 : √(b*d) ≤ √(4^i*b*d) := by
    refine Real.sqrt_le_sqrt ?_
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
  have h8 : δ*√(b*d)/2 ≤ √(4^i*b*d)/2 := by
    have : δ*√(b*d) ≤ 1*√(b*d) := by gcongr
    linarith
  change |path d g (k'*b) - nlev d δ b (path d g) u i c| ≤ _ at h3
  have h9 : 2*(4*lgt (b*d))*√(b*d) ≤ 2*(4*lgt (b*d))*√(4^i*b*d) := by gcongr
  have h10 : √(4^i*b*d) ≤ lgt (b*d)*√(4^i*b*d) := le_mul_of_one_le_left (by positivity) hL
  have h11 : path d g (c*(4^i*b)) - u (c*(4^i*b)) =
      -(path d g (k'*b) - path d g (c*(4^i*b))) +
        (path d g (k'*b) - nlev d δ b (path d g) u i c) -
          (u (c*(4^i*b)) - nlev d δ b (path d g) u i c) := by ring
  rw [h11]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add_left (abs_add_le _ _) _).trans ?_
  rw [abs_neg]
  have : 0 ≤ √(4^i*b*d) := Real.sqrt_nonneg _
  linarith

/-- J = (δ²τ)^(-1/3). -/
def jj (τ δ : ℝ) : ℝ := (δ^2*τ)^(-(1/3):ℝ)

theorem jj_cube {τ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) : jj τ δ^3*(δ^2*τ) = 1 := by
  have h : 0 < δ^2*τ := by positivity
  rw [jj, ← Real.rpow_natCast, ← Real.rpow_mul h.le]
  norm_num [Real.rpow_neg_one]
  field_simp

theorem jj_pos {τ : ℝ} (hτ : 0 < τ) (hδ : 0 < δ) : 0 < jj τ δ := by unfold jj; positivity

theorem one_le_jj {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 ≤ jj τ δ := by
  refine Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity) ?_ (by norm_num)
  have : δ^2 ≤ 1 := by nlinarith
  nlinarith

/-- Active leaves of 4^i b cells. -/
theorem act_count (hd : 0 < d) (hb : 0 < b) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h1 : b*d ≤ 1)
    (hΛ : 1 ≤ Λ) (hA : 1 ≤ A₀) (hI : 1/4 ≤ 4^I*b*d) (hu : Curve d Λ (M*4^I*b) u) (hi : i ≤ I)
    (hT : ∀ u, Curve d Λ (M*4^I*b) u →
      locT d (4^i*b) (M*4^I*b) (fun x => path d g x - u x) ≤ A₀*((M*4^I*b:ℕ)*d)) :
    ((((actB d δ b I M g u).filter fun k => lvl d δ b I u k = i).image (· / 4^i)).card : ℝ) ≤
      112*Λ*A₀*lgt (b*d)*jj (b*d) δ*((M*4^I*b:ℕ)*d) := by
  set C := ((actB d δ b I M g u).filter fun k => lvl d δ b I u k = i).image (· / 4^i)
  have hτ : 0 < (b:ℝ)*d := by positivity
  have hL := one_le_lgt hτ.le h1
  have hl : 0 ≤ ((M*4^I*b:ℕ):ℝ)*d := by positivity
  have hw : 0 < √(4^i*b*d) := by positivity
  -- first bound
  have b1 : (C.card : ℝ) ≤ 16*Λ*((M*4^I*b:ℕ)*d)*4^i/δ^2 := by
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card ?_)) (leaf_count hd hb hδ hδ1 hΛ hI hu hi)
    exact Finset.image_subset_image (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
  -- second bound
  have b2 : (C.card : ℝ) ≤ 7*(4*(4*lgt (b*d))+1)*A₀*((M*4^I*b:ℕ)*d)/√(4^i*b*d) := by
    have h2 := count_le (d := d) (A := A₀) (r := 4*(4*lgt (b*d))) (b := 4^i*b) (m := M*4^I*b)
      (e := fun x => path d g x - u x) hd (by positivity) (by positivity) fun y => by
        have h3 := hT (fun x => u x + y) (by
          unfold Curve ene at hu ⊢
          simpa only [add_sub_add_right_eq_sub] using hu)
        simpa only [sub_add_eq_sub_sub] using h3
    have e : M*4^I*b/(4^i*b) = M*4^(I-i) := by
      rw [show M*4^I*b = M*4^(I-i)*(4^i*b) by
        rw [show M*4^(I-i)*(4^i*b) = M*(4^(I-i)*4^i)*b by ring, ← pow_add,
          Nat.sub_add_cancel hi]]
      exact Nat.mul_div_cancel _ (by positivity)
    have e2 : (((4^i*b:ℕ)):ℝ)*d = 4^i*b*d := by push_cast; ring
    rw [e, e2] at h2
    refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun c hc => ?_)) h2
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨hk1, hk2⟩ := Finset.mem_filter.1 hk
    have h4 := act_start hd hb hδ hδ1 h1 hk1
    rw [hk2] at h4
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (div_lt_nodes hi (Finset.mem_range.1
      (Finset.mem_filter.1 (Finset.mem_filter.1 hk1).1).1)), h4⟩
  have hJ := jj_cube hτ hδ
  have hJ0 := jj_pos hτ hδ
  set L := lgt (b*d)
  set J := jj (b*d) δ
  set l := ((M*4^I*b:ℕ):ℝ)*d
  have b3 : (C.card : ℝ) ≤ 140*L*A₀*l/√(4^i*b*d) := by
    have h7 : 7*(4*(4*L)+1) ≤ 140*L := by linarith
    exact b2.trans (by gcongr)
  have hC : (0:ℝ) ≤ C.card := Nat.cast_nonneg _
  -- the product of the first bound and the square of the second
  have b4 : (C.card : ℝ)^3 ≤ (112*Λ*A₀*L*J*l)^3 := by
    calc (C.card : ℝ)^3 = C.card*(C.card:ℝ)^2 := by ring
      _ ≤ (16*Λ*l*4^i/δ^2)*(140*L*A₀*l/√(4^i*b*d))^2 := by gcongr
      _ = 313600*Λ*L^2*A₀^2*l^3*(1/(δ^2*(b*d))) := by
          rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp; ring
      _ = 313600*Λ*L^2*A₀^2*l^3*J^3 := by
          congr 1; rw [div_eq_iff (by positivity)]; exact hJ.symm
      _ = 313600*(Λ*1^2)*(L^2*1)*(A₀^2*1)*l^3*J^3 := by ring
      _ ≤ 1404928*(Λ*Λ^2)*(L^2*L)*(A₀^2*A₀)*l^3*J^3 := by gcongr; norm_num
      _ = _ := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) b4

/-- **The size of the list.** -/
theorem list_card (hd : 0 < d) (hb : 0 < b) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hΛ : 1 ≤ Λ) (hA : 1 ≤ A₀) (hI : 1/4 ≤ 4^I*b*d) (hI1 : 4^I*b*d < 1)
    (hu : Curve d Λ (M*4^I*b) u)
    (hT : ∀ u, Curve d Λ (M*4^I*b) u → ∀ i ≤ I,
      locT d (4^i*b) (M*4^I*b) (fun x => path d g x - u x) ≤ A₀*((M*4^I*b:ℕ)*d)) :
    ((listOf d δ b I M g u).card : ℝ) ≤
      112*Λ*A₀*lgt (b*d)^2*jj (b*d) δ*((M*4^I*b:ℕ)*d) := by
  have hτ : 0 < (b:ℝ)*d := by positivity
  have h1 : (b:ℝ)*d ≤ 1 := by
    have : (1:ℝ) ≤ 4^I := one_le_pow₀ (by norm_num)
    nlinarith
  have hL := one_le_lgt hτ.le h1
  have hS := scales_le hd hb hI1
  have hJ0 := jj_pos hτ hδ
  set C : ℕ → Finset ℕ := fun i =>
    ((actB d δ b I M g u).filter fun k => lvl d δ b I u k = i).image (· / 4^i)
  have h2 : listOf d δ b I M g u ⊆ (Finset.range (I+1)).biUnion fun i =>
      (C i).image fun c => (i, c, lbl d δ b (path d g) u i c) := fun p hp => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hp
    exact Finset.mem_biUnion.2 ⟨lvl d δ b I u k,
      Finset.mem_range.2 (Nat.lt_succ_of_le (lvl_le d δ b I u k)), Finset.mem_image.2
        ⟨_, Finset.mem_image.2 ⟨k, Finset.mem_filter.2 ⟨hk, rfl⟩, rfl⟩, rfl⟩⟩
  have h3 : (listOf d δ b I M g u).card ≤ ∑ i ∈ Finset.range (I+1), (C i).card :=
    (Finset.card_le_card h2).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun i _ => Finset.card_image_le))
  have h4 : ((listOf d δ b I M g u).card : ℝ) ≤ ∑ _i ∈ Finset.range (I+1),
      112*Λ*A₀*lgt (b*d)*jj (b*d) δ*((M*4^I*b:ℕ)*d) := by
    refine (Nat.cast_le.2 h3).trans ?_
    push_cast
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' : i ≤ I := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have := act_count hd hb hδ hδ1 h1 hΛ hA hI hu hi' fun u hu => hT u hu i hi'
    push_cast at this
    exact this
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h4
  refine h4.trans ?_
  push_cast
  calc _ ≤ lgt (b*d) * (112*Λ*A₀*lgt (b*d)*jj (b*d) δ*(M*4^I*b*d)) := by gcongr
    _ = _ := by ring

/-! ### All lists -/

/-- All tree intervals with all levels up to Z. -/
def nodes (I M Z : ℕ) : Finset (ℕ × ℕ × ℤ) := (Finset.range (I+1)).biUnion fun i =>
  ({i} : Finset ℕ) ×ˢ (Finset.range (M*4^(I-i)) ×ˢ Finset.Icc (-(Z:ℤ)) Z)

/-- All lists with at most N intervals. -/
def fam (I M Z N : ℕ) : Finset (Finset (ℕ × ℕ × ℤ)) :=
  (nodes I M Z).powerset.filter fun f => f.card ≤ N

theorem nodes_card (I M Z : ℕ) : (nodes I M Z).card ≤ 2*(M*4^I)*(2*Z+1) := by
  have h1 (n : ℕ) : 3*∑ i ∈ Finset.range n, 4^i + 1 = 4^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, pow_succ]; omega
  have h2 : ∑ i ∈ Finset.range (I+1), 4^(I-i) = ∑ i ∈ Finset.range (I+1), 4^i := by
    simpa using Finset.sum_range_reflect (fun i => 4^i) (I+1)
  have h3 := h1 (I+1)
  have h4 : ∑ i ∈ Finset.range (I+1), 4^(I-i) ≤ 2*4^I := by rw [h2]; rw [pow_succ] at h3; omega
  refine Finset.card_biUnion_le.trans ?_
  have h5 : ∀ i, (({i} : Finset ℕ) ×ˢ (Finset.range (M*4^(I-i)) ×ˢ
      Finset.Icc (-(Z:ℤ)) Z)).card = M*4^(I-i)*(2*Z+1) := fun i => by
    rw [Finset.card_product, Finset.card_product, Finset.card_singleton, one_mul,
      Finset.card_range, Int.card_Icc]
    congr 1; omega
  simp only [h5]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  calc _ ≤ M*(2*4^I)*(2*Z+1) := by gcongr
    _ = _ := by ring

theorem fam_card (I M Z N : ℕ) {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) :
    ((fam I M Z N).card : ℝ) ≤ ((2*Z+1)/τ)^N * Real.exp (2*(M*4^I*τ)) := by
  have h1 : fam I M Z N ⊆ (Finset.range (N+1)).biUnion fun i =>
      Finset.powersetCard i (nodes I M Z) := fun f hf => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hf
    exact Finset.mem_biUnion.2 ⟨f.card, Finset.mem_range.2 (Nat.lt_succ_of_le h2),
      Finset.mem_powersetCard.2 ⟨Finset.mem_powerset.1 h1, rfl⟩⟩
  have h2 : (fam I M Z N).card ≤ ∑ i ∈ Finset.range (N+1), (nodes I M Z).card.choose i :=
    (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun i _ => (Finset.card_powersetCard _ _).le))
  have hZ : (0:ℝ) < 2*Z+1 := by positivity
  have h3 := lists_le (nodes I M Z).card N (K := 1) (t := τ/(2*Z+1)) le_rfl (by positivity)
    ((div_le_one hZ).2 (hτ1.trans (by linarith [Nat.cast_nonneg (α := ℝ) Z])))
  simp only [one_pow, mul_one] at h3
  calc ((fam I M Z N).card : ℝ) ≤ ∑ i ∈ Finset.range (N+1), ((nodes I M Z).card.choose i : ℝ) := by
        exact_mod_cast h2
    _ ≤ _ := h3
    _ ≤ _ := by
        have h4 : ((nodes I M Z).card : ℝ) ≤ 2*(M*4^I)*(2*Z+1) := by
          exact_mod_cast nodes_card I M Z
        have h5 : ((nodes I M Z).card : ℝ)*(τ/(2*Z+1)) ≤ 2*(M*4^I*τ) := by
          rw [← mul_div_assoc, div_le_iff₀ hZ]
          calc _ ≤ 2*(M*4^I)*(2*Z+1)*τ := by gcongr
            _ = _ := by ring
        rw [one_div_div]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h5) (by positivity)

/-- The list of a curve is one of the lists. -/
theorem listOf_mem (hd : 0 < d) (hb : 0 < b) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hI1 : 4^I*b*d < 1)
    {Z N : ℕ} (hN : (listOf d δ b I M g u).card ≤ N)
    (hZ : 4*(4*lgt (b*d))/(δ*√(b*d)) + 1/2 < Z + 1) : listOf d δ b I M g u ∈ fam I M Z N := by
  have hτ : 0 < (b:ℝ)*d := by positivity
  have h4I : (1:ℝ) ≤ 4^I := one_le_pow₀ (by norm_num)
  have h1 : (b:ℝ)*d ≤ 1 := by nlinarith
  have hL := one_le_lgt hτ.le h1
  refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun p hp => ?_, hN⟩
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hp
  have h2 := act_start hd hb hδ hδ1 h1 hk
  have hi := lvl_le d δ b I u k
  have hkn := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).1
  unfold tag
  set i := lvl d δ b I u k
  set c := k/4^i
  refine Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), ?_⟩
  simp only [Finset.mem_product, Finset.mem_singleton, true_and, Finset.mem_range]
  refine ⟨div_lt_nodes hi hkn, Finset.mem_Icc.2 (abs_le.1 (Int.lt_add_one_iff.1 ?_))⟩
  have hr : 0 < δ*√(b*d) := by positivity
  have h3 : √(4^i*b*d) ≤ 1 := by
    refine Real.sqrt_le_one.2 ?_
    have : (4:ℝ)^i ≤ 4^I := pow_le_pow_right₀ (by norm_num) hi
    calc _ ≤ 4^I*b*d := by gcongr
      _ ≤ 1 := hI1.le
  set y := (u (c*(4^i*b)) - path d g (c*(4^i*b))) / (δ*√(b*d)) with hy
  have h4 : |y| ≤ 4*(4*lgt (b*d))/(δ*√(b*d)) := by
    rw [hy, abs_div, abs_of_pos hr, abs_sub_comm]
    gcongr
    refine h2.trans ?_
    exact mul_le_of_le_one_right (by positivity) h3
  have h5 := abs_sub_round y
  have h6 : |(round y : ℝ)| < Z + 1 := by
    have : |(round y : ℝ)| ≤ |y| + |y - round y| := by
      have := abs_sub y (y - round y)
      rwa [sub_sub_cancel] at this
    linarith
  have h7 : ((|round y| : ℤ) : ℝ) < ((Z:ℤ) + 1 : ℤ) := by push_cast; exact h6
  exact_mod_cast h7

end OracleCount.PriceLimit
