module

public import SharpCount.LowerMoves
public import SharpCount.Basic

/-! # The lower bound at one sample

If a sample has many good blocks, then every partition of small excess has many up-crossings. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {T p d lo hi A B η β a H L ρ γ V κ δ : ℝ}
  {P : Bins} {O : Set ℝ}

/-- At an observation the right limit of the empirical distribution is one step higher. -/
theorem right_left (hX : Function.Injective X) (i : Fin n) :
    rightCDF X (X i) = leftCDF X (X i) + 1/n := by
  have heq (j : Fin n) : (if X j ≤ X i then (1:ℝ) else 0) =
      (if X j < X i then 1 else 0) + (if j = i then 1 else 0) := by
    rcases lt_trichotomy (X j) (X i) with h | h | h
    · have hj : j ≠ i := fun e => h.ne (congrArg X e)
      simp [h, h.le, hj]
    · simp [hX h]
    · have hj : j ≠ i := fun e => h.ne' (congrArg X e)
      simp [h.not_ge, h.not_gt, hj]
  unfold rightCDF leftCDF
  simp_rw [heq, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i), add_div]

/-- Every robust crossing is an up-crossing. -/
theorem crossing_ups (hP : FreePartition P) (hn : 0 < n) (hX : Reg f X) (hβ : 0 < β)
    {e : ℝ × ℝ} (he : e ∈ P) {x : ℝ} (hx : x ∈ Ico e.1 e.2)
    (h : RobustCrossing X e.1 e.2 (β/n) x) : ∃ i, X i = x ∧ gap X P (X i) ∈ Ioc (-1:ℝ) 0 := by
  have hinj : Function.Injective X := fun i j h => hX.inj (congrArg (prim f) h)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h0 : 0 < β/n := by positivity
  obtain ⟨h1, h2⟩ := h
  obtain ⟨i, rfl⟩ : ∃ i, X i = x := by
    by_contra! hno
    have : rightCDF X x = leftCDF X x := by
      unfold rightCDF leftCDF
      congr 1
      exact Finset.sum_congr rfl fun j _ => by simp only [(hno j).le_iff_lt]
    linarith
  refine ⟨i, rfl, ?_⟩
  rw [right_left hinj i] at h2
  rw [gap, hP.integral_eq_fittedCDF (fun j => (hX.mem j).1.le) he (Ico_subset_Icc_self hx)]
  have h3 : (n:ℝ)*(1/n) = 1 := by field_simp
  constructor
  · have := mul_lt_mul_of_pos_left (show fittedCDF X e.1 e.2 (X i) < leftCDF X (X i) + 1/n by
      linarith) hn'
    linarith
  · exact mul_nonpos_of_nonneg_of_nonpos hn'.le (by linarith)

theorem card_le_ups (S : Finset ℝ) (h : ∀ x ∈ S, ∃ i, X i = x ∧ gap X P (X i) ∈ Ioc (-1:ℝ) 0) :
    S.card ≤ ups X P univ := by
  have h1 : (S : Set ℝ) ⊆ X '' {i : Fin n | X i ∈ univ ∧ gap X P (X i) ∈ Ioc (-1:ℝ) 0} := by
    intro x hx
    obtain ⟨i, h2, h3⟩ := h x hx
    exact ⟨i, ⟨mem_univ _, h3⟩, h2⟩
  rw [← Set.ncard_coe_finset]
  exact (Set.ncard_le_ncard h1 (toFinite _)).trans (Set.ncard_image_le (toFinite _))

/-- A block with all properties that the proof uses. -/
structure Blk (f g : ℝ → ℝ) (X : Fin n → ℝ) (a A B hi : ℝ) (O : Set ℝ)
    (T H L d δ η β γ p : ℝ) : Prop where
  left : T*prim f (A+(B-A)/4) ≤ p-4*L
  right : p+2*d+4*L ≤ T*prim f (B-(B-A)/4)
  keep : Keep f g a A B hi O T L d δ p
  buff : Buff (batchZ n T (times f X)) T H L d γ p
  good : ∃ D, GoodOff η β (1/√((n:ℝ)*(d/T))) D (windowJumps (p/T) (d/T) (times f X))

/-- The three cases for one block. -/
theorem Blk.cases {p : ℝ} (hb : Blk f g X a A B hi O T H L d δ η β γ p) (hP : FreePartition P)
    (hD : Dens f g) (s : Spot f lo hi A B) (hc : Calm g a A B O) (q : Par a lo hi H L d ρ γ V κ η)
    (hVe : V = 2*a^2*((8*L+2)/lo) + 2) (hδ : δ ≤ 1) (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (hX : Reg f X) (hT1 : 1 ≤ T^2*d) (hj : 1/T ≤ γ/2)
    (hin : ∀ e ∈ P, ∀ x ∈ Icc (A+(B-A)/4) (B-(B-A)/4), x ∈ Ico e.1 e.2 → A ≤ e.1 ∧ e.2 ≤ B) :
    BlockUps f X P T β d p ∨ BlockMove f X P T κ (p-4*L) (p+2*d+4*L) ∨
      BlockBin f X P T L (p-4*L) (p+2*d+4*L) := by
  obtain ⟨hl, hr, hk, hbf, D, hg⟩ := hb
  have hAB := s.lt
  have hL := q.wide.one
  have hd := q.hd
  let c := batchZ n T (times f X) p
  have hmo {x y : ℝ} (hxy : x ≤ y) : T*prim f x ≤ T*prim f y :=
    mul_le_mul_of_nonneg_left (hD.mono hxy) hT.le
  have hrange (x) (hx : x ∈ Icc A B) : T*prim f x ∈ Icc (0:ℝ) T := by
    have h1 := hmo (s.left.trans hx.1)
    have h2 := hmo (hx.2.trans s.right)
    rw [prim_zero, mul_zero] at h1
    rw [hD.prim_one, mul_one] at h2
    exact ⟨h1, h2⟩
  have henv (z) (hz : z ∈ Icc (p-4*L) (p+2*d+4*L)) (x) (hx : x ∈ Icc A B) :
      |discr f X T x - c| ≤ (H+1) + |T*prim f x - z| := by
    have h1 := (hD.discr_close hT hn hX (s.fpos hx)).trans hj
    have h2 := abs_sub_le (discr f X T x) (batchZ n T (times f X) (T*prim f x)) c
    have h3 := hbf.env z hz _ (hrange x hx)
    linarith [q.hγ1]
  -- a bin over one of the two buffers
  have bin (z : ℝ) (hz : p-4*L ≤ z) (hz' : z+2*L ≤ p+2*d+4*L) (h : ∃ e ∈ P, ∃ x ∈ Ioo e.1 e.2,
      A ≤ e.1 ∧ e.2 ≤ B ∧ T*prim f x = z+L ∧ T*prim f e.1 ≤ z ∧ z+2*L ≤ T*prim f e.2) :
      BlockBin f X P T L (p-4*L) (p+2*d+4*L) := by
    obtain ⟨e, he, x, hx, h1, h2, h3, h4, h5⟩ := h
    have h6 := hk.near hD s hc hT hL hd q.hd1 hδ h1 (hP.proper e he).2.1 h2 h4 h5 hz hz'
    exact ⟨e, he, x, hx, by linarith, by linarith, by linarith, by linarith,
      cover_gain hD s q.wide hT hn h1 hx.1 hx.2 h2 h6
        (henv (T*prim f x) ⟨by linarith, by linarith⟩) (by linarith) (by linarith)⟩
  rcases knot_or_bin (u := A+(B-A)/4) (v := B-(B-A)/4) (q := p-4*L) hP hD s hT
    (by linarith : 0 < L) (by linarith) (by linarith) (by linarith) hin hl (by linarith)
    with ⟨k₁, hk₁, kk₁, t₁⟩ | h
  swap
  · exact Or.inr (Or.inr (bin _ le_rfl (by linarith) h))
  rcases knot_or_bin (u := A+(B-A)/4) (v := B-(B-A)/4) (q := p+2*d+2*L) hP hD s hT
    (by linarith : 0 < L) (by linarith) (by linarith) (by linarith) hin (by linarith) (by linarith)
    with ⟨k₂, hk₂, kk₂, t₂⟩ | h
  swap
  · exact Or.inr (Or.inr (bin _ (by linarith) (by linarith) h))
  rcases block_of_knots (u := A+(B-A)/4) (v := B-(B-A)/4) hP hD s q hT hn hX
    (by rw [hn, show T^3*(d/T) = T^2*d by field_simp]; exact hT1) hj (by linarith) (by linarith)
    (by linarith) hl hr
    (fun l r h1 h2 h3 h4 h5 => by rw [hVe]; exact hk.energy hD s hT q.hd1 h1 h2 h3 h4 h5)
    hbf hg hk₁ hk₂ kk₁ kk₂ t₁ t₂ with h | ⟨C, hC, hgain⟩
  · exact Or.inl h
  · refine Or.inr (Or.inl ⟨k₁, k₂, C, s.left.trans hk₁.1.le, ?_, hk₂.2.le.trans s.right, kk₁, kk₂,
      t₁.1, by linarith [t₂.2], hC, hgain⟩)
    exact lt_of_not_ge fun h => by linarith [hmo h, t₁.2, t₂.1]

/-- **Up-crossings at one sample.** All blocks that do not fail carry many up-crossings. -/
theorem sample_ups {K : ℝ} (hP : FreePartition P) (hn0 : 0 < n)
    (hD : Dens f g) (s : Spot f lo hi A B) (hc : Calm g a A B O) (q : Par a lo hi H L d ρ γ V κ η)
    (hVe : V = 2*a^2*((8*L+2)/lo) + 2) (hδ : δ ≤ 1) (hκ : 0 < κ) (hβ : 0 < β) (hT : 0 < T)
    (hn : (n:ℝ) = T^3) (hX : Reg f X) (hT1 : 1 ≤ T^2*d) (hj : 1/T ≤ γ/2)
    (hin : ∀ e ∈ P, ∀ x ∈ Icc (A+(B-A)/4) (B-(B-A)/4), x ∈ Ico e.1 e.2 → A ≤ e.1 ∧ e.2 ≤ B)
    (hK : ∀ Q, FreePartition Q → K ≤ lossOf f X Q) (S : Finset ℝ)
    (hS : ∀ p ∈ S, Blk f g X a A B hi O T H L d δ η β γ p)
    (hd : (S : Set ℝ).PairwiseDisjoint fun p => Ioc (p-4*L) (p+2*d+4*L)) :
    (S.card - n*(lossOf f X P - K)/κ)*(β*T*√d) ≤ ups X P univ := by
  have hL := q.wide.one
  have hd0 := q.hd
  let S₁ := S.filter (BlockUps f X P T β d)
  let R := S.filter fun p => ¬ BlockUps f X P T β d p
  let S₂ := R.filter fun p => BlockMove f X P T κ (p-4*L) (p+2*d+4*L)
  let S₃ := R.filter fun p => ¬ BlockMove f X P T κ (p-4*L) (p+2*d+4*L)
  have h23 : S₂ ∪ S₃ = R := Finset.filter_union_filter_not_eq _ _
  have hRS : R ⊆ S := Finset.filter_subset _ _
  have c1 : (S₁.card:ℝ) + R.card = S.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := S) (BlockUps f X P T β d)
  have c2 : (S₂.card:ℝ) + S₃.card = R.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := R)
      (fun p => BlockMove f X P T κ (p-4*L) (p+2*d+4*L))
  have h1 := moves_card (T := T) (L := L) (κ := κ) hP hD hT (by linarith) hK S₂ S₃
    (Finset.disjoint_filter_filter_not _ _ _) (α := fun p => p-4*L) (β := fun p => p+2*d+4*L)
    (fun p hp => (Finset.mem_filter.mp hp).2)
    (fun p hp => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
      obtain ⟨h3, h4⟩ := Finset.mem_filter.mp h1
      exact ((((hS p h3).cases hP hD s hc q hVe hδ hT hn hX hT1 hj hin).resolve_left
        h4).resolve_left h2))
    (fun p => by linarith) (by rw [h23]; exact hd.subset (Finset.coe_subset.mpr hRS))
  have h2 : (R.card:ℝ) ≤ n*(lossOf f X P - K)/κ := by
    rw [le_div_iff₀ hκ]
    have : (S₃.card:ℝ)*κ ≤ S₃.card := mul_le_of_le_one_right (by positivity) q.hκ
    rw [← c2]; linarith
  have hU : ∀ p ∈ S₁, BlockUps f X P T β d p := fun p hp => (Finset.mem_filter.mp hp).2
  choose! U hU1 hU2 using hU
  have hdU : (S₁ : Set ℝ).PairwiseDisjoint U := by
    intro p hp r hr hpr
    have h3 := hd (Finset.mem_coe.mpr (Finset.filter_subset _ _ (Finset.mem_coe.mp hp)))
      (Finset.mem_coe.mpr (Finset.filter_subset _ _ (Finset.mem_coe.mp hr))) hpr
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨a1, a2⟩ := (hU2 p hp x hx).1
    obtain ⟨b1, b2⟩ := (hU2 r hr x hy).1
    exact disjoint_left.mp h3 (show T*prim f x ∈ Ioc (p-4*L) (p+2*d+4*L) from
      ⟨by linarith, by linarith⟩) ⟨by linarith, by linarith⟩
  have h3 := card_le_ups (P := P) (X := X) (S₁.biUnion U) fun x hx => by
    obtain ⟨p, hp, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨-, e, he, hxe, hr⟩ := hU2 p hp x hx
    exact crossing_ups hP hn0 hX hβ he hxe hr
  rw [Finset.card_biUnion hdU] at h3
  have h4 : (S₁.card:ℝ)*(β*T*√d) ≤ ups X P univ := by
    refine le_trans ?_ (Nat.cast_le.mpr h3)
    push_cast
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hU1
  refine le_trans ?_ h4
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end OracleCount.SharpCount
