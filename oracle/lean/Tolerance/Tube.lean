module

public import SharpCount.SampleSmall
public import Budget.SmallTube
import Mathlib.Tactic

/-! # Observations near a level, outside a small set

Let G be a fixed finite union of intervals, and s a finite union of intervals of small length that
may depend on n. The number of up-crossings in G is at most the number of observations in G outside
s with a gap in (bT-1,bT], up to a small multiple of T². This holds for all small b and for all
partitions of bounded loss at once (`tube_small`). -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Tolerance
open GeneralPilot SharpRisk AlmostSure SharpCount Budget Threshold

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {T p h δ lo hi c d : ℝ}

theorem likely_and {G₁ G₂ : ℝ → Finset ℝ → Prop} {ε₁ ε₂ ν : ℝ} (h1 : Likely G₁ ε₁ (ν/2))
    (h2 : Likely G₂ ε₂ (ν/2)) : Likely (fun ε τ => G₁ ε τ ∧ G₂ ε τ) (min ε₁ ε₂) ν := by
  intro Ω _ P _ ε τ hM hε
  obtain ⟨A, a1, a2, a3⟩ := h1 hM (hε.trans_le (min_le_left _ _))
  obtain ⟨A', a4, a5, a6⟩ := h2 hM (hε.trans_le (min_le_right _ _))
  refine ⟨A ∩ A', a1.inter a4, ?_, fun ω hω => ⟨a3 ω hω.1, a6 ω hω.2⟩⟩
  rw [compl_inter]
  exact (measureReal_union_le _ _).trans (by linarith)

/-- Few observations of a cell lie in a small set and near the level y. -/
theorem level_small (hD : Dens f g) (hr : Reg f X) (hpos : ∀ i, 0 < f (X i)) (hT : 0 < T)
    (hn : (n:ℝ) = T^3) (hB : FreePartition B) (hh : 0 < h) (hnh : 1 ≤ (n:ℝ)*h) {D : Set ℝ}
    (hu : HasEnergyOn (timeCurve f X B T) p (p+h) 1)
    (hG : SmallGood (cellPart D p h) δ (1/√((n:ℝ)*h)) (windowJumps p h (times f X))) (y : ℝ) :
    (atLevel f X B y (Ioc p (p+h) ∩ D) : ℝ) ≤ √((n:ℝ)*h)*δ := by
  obtain ⟨u, hu1, hgap⟩ := window_gap hD hr hT hn hB hh hnh hu
  have hs : 0 < √((n:ℝ)*h) := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨s, hsd⟩ : ∃ s, s = √((n:ℝ)*h) := ⟨_, rfl⟩
  have h4 := cell_ncard hr hpos hh hnh hgap fun t z => t ∈ cellPart D p h ∧ z ∈ Ioc (y-1) y
  have hu2 : HasEnergyOn (fun t => u t + y/s) 0 1 1 := energy_add hu1 _
  have h5 := mul_le_mul_of_nonneg_left (hG _ hu2) hs.le
  rw [← mul_assoc, mul_one_div_cancel hs.ne', one_mul] at h5
  refine le_trans ?_ h5
  rw [← hsd] at h4 hs ⊢
  have h6 : atLevel f X B y (Ioc p (p+h) ∩ D) ≤
      unitUps (1/s) 0 (windowJumps p h (times f X)) (fun t => u t + y/s) (cellPart D p h) := by
    refine le_trans (le_of_eq ?_) (h4.le.trans (Set.ncard_le_ncard ?_ ?_))
    · unfold atLevel
      congr 1; ext i
      have e1 : prim f (X i) ∈ D ↔ (prim f (X i)-p)/h ∈ cellPart D p h := by
        change _ ↔ p + h*((prim f (X i)-p)/h) ∈ D
        rw [mul_div_cancel₀ _ hh.ne', add_sub_cancel]
      simp only [mem_ofPred_eq, mem_inter_iff, e1, and_assoc]
    · rintro t ⟨h6, h7, h8, h9⟩
      have e2 : s*(y/s) = y := by field_simp
      have e3 : s*(1/s) = 1 := by field_simp
      refine ⟨h6, h7, ⟨?_, ?_⟩, .inl rfl⟩
      · refine lt_of_mul_lt_mul_left ?_ hs.le
        rw [mul_neg, e3, mul_sub, mul_add, e2]
        rw [mul_sub] at h8; linarith
      · refine le_of_mul_le_mul_left ?_ hs
        rw [mul_zero, mul_sub, mul_add, e2]
        rw [mul_sub] at h9; linarith
    · exact (Finset.finite_toSet _).subset fun t ht => ht.1
  exact_mod_cast h6

/-- The ends in time of the parts inside [c,d]. -/
def endTimes (f : ℝ → ℝ) (G : Finset (ℝ × ℝ)) (c d : ℝ) : Finset ℝ := by
  classical
  exact G.image (fun q => prim f (max q.1 c)) ∪ G.image fun q => prim f (min q.2 d)

/-- An interval without an end lies in the set or misses it. -/
theorem piece_split (hD : Dens f g) (G : Finset (ℝ × ℝ)) {q r : ℝ}
    (h : ∀ e ∈ endTimes f G c d, e ∉ Ioc q r) :
    Ioc q r ⊆ prim f '' (pieces G ∩ Icc c d) ∨
      Disjoint (Ioc q r) (prim f '' (pieces G ∩ Icc c d)) := by
  classical
  refine or_iff_not_imp_right.mpr fun h1 => ?_
  obtain ⟨_, ht, ⟨x, ⟨hx, hxc⟩, rfl⟩⟩ := Set.not_disjoint_iff.mp h1
  obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx
  have e1 : prim f (max a.1 c) ∉ Ioc q r :=
    h _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))
  have e2 : prim f (min a.2 d) ∉ Ioc q r :=
    h _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha))
  have b1 : max a.1 c ≤ x := max_le hxa.1 hxc.1
  have b2 : x ≤ min a.2 d := le_min hxa.2 hxc.2
  have c1 := hD.mono b1
  have c2 := hD.mono b2
  intro t ht'
  have d1 : prim f (max a.1 c) ≤ t := by
    by_contra! h2; exact e1 ⟨ht'.1.trans h2, c1.trans ht.2⟩
  have d2 : t ≤ prim f (min a.2 d) := by
    by_contra! h2; exact e2 ⟨ht.1.trans_le c2, h2.le.trans ht'.2⟩
  obtain ⟨z, hz, rfl⟩ := intermediate_value_Icc (b1.trans b2) (prim_cont hD.cont).continuousOn
    ⟨d1, d2⟩
  exact ⟨z, ⟨mem_iUnion₂.mpr ⟨a, ha, (le_max_left _ _).trans hz.1, hz.2.trans (min_le_left _ _)⟩,
    (le_max_right _ _).trans hz.1, hz.2.trans (min_le_right _ _)⟩, rfl⟩

theorem atLevel_mono (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) (y : ℝ) {I J : Set ℝ} (h : I ⊆ J) :
    atLevel f X B y I ≤ atLevel f X B y J :=
  Set.ncard_le_ncard (fun _ hi => ⟨h hi.1, hi.2⟩) (Set.toFinite _)

theorem atLevel_empty (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) (y : ℝ) :
    atLevel f X B y ∅ = 0 := by simp [atLevel]

/-- **The statement.** -/
theorem tube_small {Λ δ lo hi : ℝ} (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hlo : 0 < lo) (hhi : 0 < hi) :
    ∃ δ₀ b₁ : ℝ, 0 < δ₀ ∧ 0 < b₁ ∧ ∀ (f g : ℝ → ℝ) (c d : ℝ), Dens f g → Spot f lo hi c d →
    ∀ G : Finset (ℝ × ℝ), ∀ᶠ n : ℕ in atTop, ∀ s : Finset (ℝ × ℝ),
      volume.real (pieces s ∩ Icc c d) ≤ δ₀ →
      ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (iidLaw (densLaw f) n) ∧
      (∫ X, R X ∂iidLaw (densLaw f) n) ≤ δ*(n:ℝ)^(2/3:ℝ) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B →
        (n:ℝ)*(∫ x in c..d, (histogram X B x - f x)^2) ≤ Λ*(n:ℝ)^(1/3:ℝ) →
        ∀ b : ℝ, |b| ≤ b₁ → (ups X B (pieces G ∩ Icc c d) : ℝ) ≤
          Set.ncard {i | X i ∈ (pieces G ∩ Icc c d) \ pieces s ∧
            gap X B (X i) ∈ Ioc (b*(n:ℝ)^(1/3:ℝ)-1) (b*(n:ℝ)^(1/3:ℝ))} + R X := by
  classical
  obtain ⟨w, hw, hw1, H⟩ := spot_sum hΛ hδ hlo
  obtain ⟨κ, ε₁, hκ, hε₁, hunit⟩ := unit_small.{0} (show 0 < w^5/2 by positivity)
    (show 0 < w^8/2 by positivity)
  obtain ⟨β, ε₂, hβ, hε₂, hshift⟩ := unit_shift (show 0 < w^5/2 by positivity)
    (show 0 < w^8/2 by positivity)
  refine ⟨κ*w^8/2/hi, β*w^4, by positivity, by positivity, fun f g c d hD sp G => ?_⟩
  obtain ⟨T₀, hT₀, H⟩ := H f g hi c d (min ε₂ ε₁) hD sp (by positivity)
  filter_upwards [large_root (max T₀ (2*((endTimes f G c d).card:ℝ)))] with n n1 s hs
  obtain ⟨n1, n2⟩ := max_le_iff.mp n1
  obtain ⟨T, hTn⟩ : ∃ T, T = (n:ℝ)^(1/3:ℝ) := ⟨_, rfl⟩
  have hT : 0 < T := by rw [hTn]; linarith
  have hnT : (n:ℝ) = T^3 := by rw [hTn]; exact root_cube n
  rw [← hTn] at n1 n2
  obtain ⟨D, hDd⟩ : ∃ D, D = prim f '' (pieces s ∩ Icc c d) := ⟨_, rfl⟩
  obtain ⟨G', hGd⟩ : ∃ G', G' = prim f '' (pieces G ∩ Icc c d) := ⟨_, rfl⟩
  obtain ⟨hDc, hDf⟩ := image_pieces hD s c d
  have hEm : MeasurableSet (pieces s ∩ Icc c d) :=
    (s.measurableSet_biUnion fun _ _ => measurableSet_Icc).inter measurableSet_Icc
  obtain ⟨hfin, hvol⟩ := image_volume hD sp hEm inter_subset_right
  rw [← hDd] at hDc hDf hfin hvol
  have hvol' : volume.real D ≤ κ*w^8/2 := by
    refine hvol.trans ?_
    rw [le_div_iff₀' hhi] at hs; exact hs
  obtain ⟨h, hhd⟩ : ∃ h, h = w^8/T := ⟨_, rfl⟩
  have hh : 0 < h := by rw [hhd]; positivity
  let J₁ := {j : ℕ | κ < volume.real (cellPart D (prim f c+j*h) h ∩ Ico 0 1)}
  let J₂ := {j : ℕ | ∃ e ∈ endTimes f G c d, e ∈ Ioc (prim f c+j*h) (prim f c+j*h+h)}
  obtain ⟨c1, c2⟩ := cells_hit (endTimes f G c d) hh (prim f c)
  obtain ⟨R, r1, r2, r3, r4⟩ := H n T n1 hTn
    (fun j ε τ => ShiftGood β (w^5/2) ε τ ∧ SmallGood (cellPart D (prim f c+j*h) h) (w^5/2) ε τ)
    (J₁ ∪ J₂)
    (fun j hj => likely_and hshift fun {Ω} _ {P} _ {ε τ} hm he => hunit hm he _
      (hDc.measurableSet.preimage (by fun_prop)) (cellPart_weight hDf hh _)
        (not_lt.mp fun h => hj (.inl h)))
    (fun N _ => by
      have a1 := full_cells hDc.measurableSet hκ hh hfin hvol' (prim f c) N
      have a2 : κ*w^8/2/(κ*h) = T/2 := by rw [hhd]; field_simp
      rw [a2] at a1
      have a3 : ((J₁ ∪ J₂) ∩ Set.Iio N).ncard ≤ (J₁ ∩ Set.Iio N).ncard + J₂.ncard := by
        rw [union_inter_distrib_right]
        refine (Set.ncard_union_le _ _).trans ?_
        exact Nat.add_le_add_left (Set.ncard_le_ncard inter_subset_left c1) _
      have a4 : (((J₁ ∪ J₂) ∩ Set.Iio N).ncard : ℝ) ≤ (J₁ ∩ Set.Iio N).ncard + J₂.ncard := by
        exact_mod_cast a3
      have a5 : (J₂.ncard:ℝ) ≤ (endTimes f G c d).card := by exact_mod_cast c2
      change ((J₁ ∩ Set.Iio N).ncard:ℝ) ≤ _ at a1
      linarith)
  refine ⟨R, r1, r2, r3, ?_⟩
  rw [← hTn] at r4 ⊢
  filter_upwards [r4, ae_ne hD n c] with X hX hXc B hB hl b hb
  obtain ⟨hr, hpos, hX⟩ := hX
  let Z (I : Set ℝ) : ℝ := (atLevel f X B 0 (I ∩ G') : ℝ) - atLevel f X B (b*T) ((I ∩ G') \ D)
  have hZ := hX B hB hl (1/T) le_rfl Z (fun p q r h1 h2 => by
      have h3 : Disjoint (Ioc p q) (Ioc q r) := Ioc_disjoint_Ioc_of_le le_rfl
      simp only [Z]
      rw [← Ioc_union_Ioc_eq_Ioc h1 h2, union_inter_distrib_right, union_sdiff_distrib,
        atLevel_union _ _ _ _ (h3.mono inter_subset_left inter_subset_left),
        atLevel_union _ _ _ _ (h3.mono (sdiff_subset.trans inter_subset_left)
          (sdiff_subset.trans inter_subset_left))]
      push_cast; linarith)
    (fun S => by
      refine le_trans ?_ (le_max_left _ _)
      have h5 : (atLevel f X B 0 S : ℝ) = upsTime f X B S := by
        simp only [atLevel, upsTime, ups, zero_sub, mem_preimage]
      rw [← h5]
      have h6 : (atLevel f X B 0 (S ∩ G') : ℝ) ≤ atLevel f X B 0 S := by
        exact_mod_cast atLevel_mono f X B 0 inter_subset_left
      simp only [Z]
      linarith [show (0:ℝ) ≤ atLevel f X B (b*T) ((S ∩ G') \ D) from Nat.cast_nonneg _]) ?_
  · have e0 : (ups X B (pieces G ∩ Icc c d) : ℝ) ≤
        atLevel f X B 0 (Ioc (prim f c) (prim f d) ∩ G') := by
      refine Nat.cast_le.mpr (Set.ncard_le_ncard ?_ (Set.toFinite _))
      rintro i ⟨h1, h2⟩
      refine ⟨⟨?_, hGd ▸ mem_image_of_mem _ h1⟩, by rwa [zero_sub]⟩
      exact (prim_mem_Ioc hD (sp.fpos (left_mem_Icc.mpr sp.lt.le))
        (sp.fpos (right_mem_Icc.mpr sp.lt.le)) _).mpr ⟨h1.2.1.lt_of_ne (hXc i).symm, h1.2.2⟩
    have e1 : (atLevel f X B (b*T) ((Ioc (prim f c) (prim f d) ∩ G') \ D) : ℝ) ≤
        Set.ncard {i | X i ∈ (pieces G ∩ Icc c d) \ pieces s ∧
          gap X B (X i) ∈ Ioc (b*T-1) (b*T)} := by
      refine Nat.cast_le.mpr (Set.ncard_le_ncard ?_ (Set.toFinite _))
      rintro i ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      rw [prim_mem_Ioc hD (sp.fpos (left_mem_Icc.mpr sp.lt.le))
        (sp.fpos (right_mem_Icc.mpr sp.lt.le))] at h1
      rw [hGd] at h2
      obtain ⟨y, hy, hyi⟩ := h2
      have h5 : y = X i := by
        rcases lt_trichotomy y (X i) with h6 | h6 | h6
        · exact absurd hyi ((hD.lt_iff' (sp.fpos hy.2)).mpr h6).ne
        · exact h6
        · exact absurd hyi ((hD.lt_iff' (sp.fpos (Ioc_subset_Icc_self h1))).mpr h6).ne'
      rw [h5] at hy
      refine ⟨⟨hy, fun h6 => h3 ?_⟩, h4⟩
      rw [hDd]; exact mem_image_of_mem _ ⟨h6, hy.2⟩
    simp only [Z] at hZ
    linarith
  · intro j p h' hj hh' hp hh0 hp0 _ hnh hTh he hg
    have hh'' : h' = h := by rw [hh', hhd]
    subst hh''
    rw [← hp] at hg
    have hs : √((n:ℝ)*h') = T*w^4 := by
      rw [← hTh, hnT, show T^3*h' = T^2*(T*h') by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq hT.le]
    have h5 := level_cell (b := b) hD hr hpos hT hnT hB hh0 hnh he hg.1 (by
      rw [hs, abs_mul, abs_of_pos hT]
      calc |b| * T ≤ β*w^4*T := by gcongr
        _ = _ := by ring)
    have h6 := level_small hD hr hpos hT hnT hB hh0 hnh he hg.2 (b*T)
    have hj2 : ∀ e ∈ endTimes f G c d, e ∉ Ioc p (p+h') := fun e he1 he2 =>
      hj (.inr ⟨e, he1, hp ▸ he2⟩)
    simp only [Z]
    rcases piece_split hD G hj2 with h7 | h7
    · rw [← hGd] at h7
      rw [inter_eq_left.mpr h7]
      have h8 : atLevel f X B (b*T) (Ioc p (p+h')) = atLevel f X B (b*T) (Ioc p (p+h') ∩ D) +
          atLevel f X B (b*T) (Ioc p (p+h') \ D) := by
        rw [← atLevel_union _ _ _ _ disjoint_sdiff_inter.symm, inter_union_sdiff]
      rw [h8] at h5
      push_cast at h5
      linarith
    · rw [← hGd] at h7
      rw [h7.inter_eq, atLevel_empty, empty_sdiff, atLevel_empty]
      simp only [Nat.cast_zero, sub_zero]; positivity

end OracleCount.Tolerance
