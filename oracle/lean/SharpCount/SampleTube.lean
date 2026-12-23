module

public import SharpCount.SampleGrid

/-! # Lemma 6 for tubes and for crossings that are not robust

Section 3.3 of `oracle/notes/sharp-count-lean.md`, for a density on the whole line with derivative
g. The width a₀ and the margin β₀ depend on Λ, δ and the lower bound lo only. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {T a h l r p q : ℝ}

/-! ### Sums over neighbouring intervals -/

theorem ups_disjoint (X : Fin n → ℝ) (B : Bins) {I J : Set ℝ} (h : Disjoint I J) :
    ups X B (I ∪ J) = ups X B I + ups X B J := by
  unfold ups
  have hd : Disjoint {i | X i ∈ I ∧ gap X B (X i) ∈ Ioc (-1:ℝ) 0}
      {i | X i ∈ J ∧ gap X B (X i) ∈ Ioc (-1:ℝ) 0} := Set.disjoint_left.mpr fun i hi hj =>
    Set.disjoint_left.mp h hi.1 hj.1
  rw [← Set.ncard_union_eq hd (Set.toFinite _) (Set.toFinite _)]
  congr 1
  ext i
  simp only [mem_ofPred_eq, mem_union, or_and_right]

/-- Up-crossings minus tube mass, for the times in U. -/
def excessOn (a T : ℝ) (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) (U S : Set ℝ) : ℝ :=
  |upsTime f X B (S ∩ U) - tubeTime a T f X B (S ∩ U)|

theorem excessOn_add (hD : Dens f g) (ha : 0 < a) (T : ℝ) (X : Fin n → ℝ) (B : Bins) {U : Set ℝ}
    (hU : MeasurableSet U) (hpq : p ≤ q) (hqr : q ≤ r) :
    excessOn a T f X B U (Ioc p r) ≤
      excessOn a T f X B U (Ioc p q) + excessOn a T f X B U (Ioc q r) := by
  have := tubeMeasure_finite hD ha T X B
  have hd : Disjoint (Ioc p q ∩ U) (Ioc q r ∩ U) :=
    (Ioc_disjoint_Ioc_of_le le_rfl).mono inter_subset_left inter_subset_left
  have h1 : Ioc p r ∩ U = Ioc p q ∩ U ∪ Ioc q r ∩ U := by
    rw [← Ioc_union_Ioc_eq_Ioc hpq hqr, union_inter_distrib_right]
  have h2 : upsTime f X B (Ioc p r ∩ U) =
      upsTime f X B (Ioc p q ∩ U) + upsTime f X B (Ioc q r ∩ U) := by
    rw [h1, upsTime, preimage_union, ups_disjoint X B (hd.preimage _)]; push_cast; rfl
  have h3 : tubeTime a T f X B (Ioc p r ∩ U) =
      tubeTime a T f X B (Ioc p q ∩ U) + tubeTime a T f X B (Ioc q r ∩ U) := by
    rw [h1, tubeTime, preimage_union, measureReal_union (hd.preimage _)
      ((prim_cont hD.cont).measurable (measurableSet_Ioc.inter hU))]
    rfl
  unfold excessOn
  rw [h2, h3, add_sub_add_comm]
  exact abs_add_le _ _

theorem excessOn_le (hD : Dens f g) (ha : 0 < a) (T : ℝ) (X : Fin n → ℝ) (B : Bins) (U S : Set ℝ) :
    excessOn a T f X B U S ≤ max (upsTime f X B S) (tubeTime a T f X B S) := by
  have hu := upsTime_sub f X B
  have ht := tubeTime_sub hD ha T X B
  have h1 := hu.mono (inter_subset_left (s := S) (t := U))
  have h2 := ht.mono (inter_subset_left (s := S) (t := U))
  have h3 := hu.nonneg (S ∩ U)
  have h4 := ht.nonneg (S ∩ U)
  rw [excessOn, abs_le]
  constructor
  · linarith [le_max_right (upsTime f X B S) (tubeTime a T f X B S)]
  · linarith [le_max_left (upsTime f X B S) (tubeTime a T f X B S)]

/-! ### From times to positions -/

/-- Up-crossings of an interval, with or without its end points. -/
theorem ups_interval (hD : Dens f g) (hl : 0 < f l) (hr : 0 < f r) (hX : ∀ i, X i ≠ l) {I : Set ℝ}
    (h1 : Ioo l r ⊆ I) (h2 : I ⊆ Icc l r) (hX' : ∀ i, X i ≠ r) (B : Bins) :
    (ups X B I : ℝ) = upsTime f X B (Ioc (prim f l) (prim f r)) := by
  unfold upsTime ups
  congr 2
  ext i
  simp only [mem_ofPred_eq, mem_preimage, prim_mem_Ioc hD hl hr]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · exact ⟨(h2 h).1.lt_of_ne (hX i).symm, (h2 h).2⟩
  · exact h1 ⟨h.1, h.2.lt_of_ne (hX' i)⟩

theorem tube_interval (hD : Dens f g) (ha : 0 < a) (hT : 0 < T) (hn : (n:ℝ) = T^3) (hl0 : 0 ≤ l)
    (hlr : l ≤ r) (hr1 : r ≤ 1) (hl : 0 < f l) (hr : 0 < f r) (X : Fin n → ℝ) (B : Bins) :
    T*histTube a f X B l r = tubeTime a T f X B (Ioc (prim f l) (prim f r)) := by
  rw [histTube_eq hT hn, tube_integral hD ha T X B hl0 hlr hr1, tubeTime]
  congr 1
  ext x
  rw [mem_preimage, prim_mem_Ioc hD hl hr]

/-! ### The two statements -/

/-- Up-crossings against tube mass, on finitely many intervals. -/
theorem dens_tube {Λ δ lo : ℝ} (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hlo : 0 < lo) : ∃ a₀ : ℝ, 0 < a₀ ∧
    ∀ (f g : ℝ → ℝ) (hi c d : ℝ), Dens f g → Spot f lo hi c d → ∀ a, 0 < a → a ≤ a₀ →
    ∀ S : Finset (ℝ × ℝ), (∀ q ∈ S, c ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ d) →
    ∀ᶠ n : ℕ in atTop, ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧
      Integrable R (iidLaw (densLaw f) n) ∧
      (∫ X, R X ∂iidLaw (densLaw f) n) ≤ δ*(n:ℝ)^(2/3:ℝ) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B →
        (n:ℝ)*(∫ x in c..d, (histogram X B x - f x)^2) ≤ Λ*(n:ℝ)^(1/3:ℝ) →
        ∀ q ∈ S, ∀ I, Ioo q.1 q.2 ⊆ I → I ⊆ Icc q.1 q.2 →
          |(ups X B I : ℝ) - (n:ℝ)^(1/3:ℝ)*histTube a f X B q.1 q.2| ≤ R X := by
  classical
  obtain ⟨w, hw, hw1, H⟩ := spot_sum hΛ hδ hlo
  obtain ⟨a₁, ha₁, hunit⟩ := unit_tube.{0} (show 0 < w^5 by positivity)
    (show 0 < w^8 by positivity)
  refine ⟨a₁*w^4, by positivity, fun f g hi c d hD s a ha haa S hS => ?_⟩
  obtain ⟨ε₀, hε₀, hlik⟩ := hunit (a/w^4) (by positivity) (by rwa [div_le_iff₀ (by positivity)])
  obtain ⟨T₀, hT₀, H⟩ := H f g hi c d ε₀ hD s hε₀
  let E := S.image (fun q => prim f q.1) ∪ S.image fun q => prim f q.2
  filter_upwards [large_root (max T₀ (max (1/a) E.card))] with n hn
  simp only [max_le_iff] at hn
  obtain ⟨n1, n2, n3⟩ := hn
  let T := (n:ℝ)^(1/3:ℝ)
  have hT : 0 < T := by have : T₀ ≤ T := n1; linarith
  have hnT : (n:ℝ) = T^3 := root_cube n
  have haT : 1/T ≤ a := by
    rw [div_le_iff₀ hT]; rw [div_le_iff₀ ha] at n2; linarith [show T*a = a*T from mul_comm _ _]
  have hh : 0 < w^8/T := by positivity
  let J := {j : ℕ | ∃ e ∈ E, e ∈ Ioc (prim f c+j*(w^8/T)) (prim f c+j*(w^8/T)+w^8/T)}
  obtain ⟨hJf, hJc⟩ := cells_hit E hh (prim f c)
  obtain ⟨R, r1, r2, r3, r4⟩ := H n T n1 rfl (fun _ => TubeGood (a/w^4) (w^5)) J
    (fun _ _ => fun {Ω} _ {P} _ {ε τ} hm he => hlik hm he) (fun N _ => by
      refine le_trans ?_ n3
      exact_mod_cast (Set.ncard_le_ncard inter_subset_left hJf).trans hJc)
  refine ⟨R, r1, r2, r3, ?_⟩
  have hne : ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ q ∈ S, (∀ i, X i ≠ q.1) ∧ ∀ i, X i ≠ q.2 :=
    (Finset.eventually_all S).mpr fun q _ => (ae_ne hD n q.1).and (ae_ne hD n q.2)
  filter_upwards [r4, hne] with X hX hXS B hB hl q hq I hI1 hI2
  obtain ⟨hr, hpos, hX⟩ := hX
  obtain ⟨q1, q2, q3⟩ := hS q hq
  have p1 := s.fpos ⟨q1, q2.trans q3⟩
  have p2 := s.fpos ⟨q1.trans q2, q3⟩
  let U := Ioc (prim f q.1) (prim f q.2)
  have hZ := hX B hB hl a haT (excessOn a T f X B U)
    (fun p q r h1 h2 => excessOn_add hD ha T X B measurableSet_Ioc h1 h2)
    (excessOn_le hD ha T X B U) ?_
  · have hUs : Ioc (prim f c) (prim f d) ∩ U = U :=
      inter_eq_right.mpr (Ioc_subset_Ioc (hD.mono q1) (hD.mono q3))
    rw [excessOn, hUs] at hZ
    change |_ - T*_| ≤ _
    rwa [ups_interval hD p1 p2 (hXS q hq).1 hI1 hI2 (hXS q hq).2,
      tube_interval hD ha hT hnT (s.left.trans q1) q2 (q3.trans s.right) p1 p2]
  · intro j p h hj hh hp hh0 hp0 hp1 hnh hroot he hG
    have hc := cell_tube hD hr hpos ha hT hnT hB hp0 hh0 hp1 hnh he (by rw [hroot]; exact hG)
    have hend (e : ℝ) (heE : e ∈ E) : e ≤ p ∨ p+h < e := by
      by_contra hcon
      push Not at hcon
      exact hj ⟨e, heE, by rw [← hh, ← hp]; exact hcon⟩
    have e1 := hend (prim f q.1) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq))
    have e2 := hend (prim f q.2) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))
    by_cases hin : prim f q.1 ≤ p ∧ p+h < prim f q.2
    · have : Ioc p (p+h) ∩ U = Ioc p (p+h) :=
        inter_eq_left.mpr (Ioc_subset_Ioc hin.1 hin.2.le)
      rwa [excessOn, this]
    · have : Ioc p (p+h) ∩ U = ∅ := by
        refine Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_left.mpr fun x hx hx' => hin ?_)
        exact ⟨e1.resolve_right fun h1 => by linarith [hx.2, hx'.1],
          e2.resolve_left fun h1 => by linarith [hx.1, hx'.2]⟩
      rw [excessOn, this, (upsTime_sub f X B).empty, (tubeTime_sub hD ha T X B).empty, sub_zero,
        abs_zero]
      positivity

/-- Few up-crossings are not β-robust. One remainder serves all β ≤ β₀. -/
theorem dens_robust {Λ δ lo : ℝ} (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (hlo : 0 < lo) : ∃ β₀ : ℝ, 0 < β₀ ∧
    ∀ (f g : ℝ → ℝ) (hi c d : ℝ), Dens f g → Spot f lo hi c d →
    ∀ᶠ n : ℕ in atTop, ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧
      Integrable R (iidLaw (densLaw f) n) ∧
      (∫ X, R X ∂iidLaw (densLaw f) n) ≤ δ*(n:ℝ)^(2/3:ℝ) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B →
        (n:ℝ)*(∫ x in c..d, (histogram X B x - f x)^2) ≤ Λ*(n:ℝ)^(1/3:ℝ) →
        ∀ β ≤ β₀, (weakUps β X B (Icc c d) : ℝ) ≤ R X := by
  obtain ⟨w, hw, hw1, H⟩ := spot_sum hΛ hδ hlo
  obtain ⟨β₀, ε₀, hβ₀, hε₀, hunit⟩ := unit_robust.{0} (show 0 < w^5 by positivity)
    (show 0 < w^8 by positivity)
  refine ⟨β₀, hβ₀, fun f g hi c d hD s => ?_⟩
  obtain ⟨T₀, hT₀, H⟩ := H f g hi c d ε₀ hD s hε₀
  filter_upwards [large_root T₀] with n n1
  let T := (n:ℝ)^(1/3:ℝ)
  have hT : 0 < T := by have : T₀ ≤ T := n1; linarith
  have hnT : (n:ℝ) = T^3 := root_cube n
  obtain ⟨R, r1, r2, r3, r4⟩ := H n T n1 rfl (fun _ => RobustGood β₀ (w^5)) ∅
    (fun _ _ => fun {Ω} _ {P} _ {ε τ} hm he => hunit β₀ hβ₀ le_rfl hm he)
    (fun N _ => by simpa using hT.le)
  refine ⟨R, r1, r2, r3, ?_⟩
  filter_upwards [r4, ae_ne hD n c] with X hX hXc B hB hl β hβ
  obtain ⟨hr, hpos, hX⟩ := hX
  have hZ := hX B hB hl (1/T) le_rfl (fun S => weakUps β₀ X B (prim f ⁻¹' S))
    (fun p q r h1 h2 => by
      rw [← Ioc_union_Ioc_eq_Ioc h1 h2, preimage_union]
      exact_mod_cast weakUps_union β₀ X B _ _)
    (fun S => (Nat.cast_le.mpr (weakUps_le β₀ X B _)).trans (le_max_left _ _))
    (fun j p h _ _ _ hh0 _ _ hnh _ he hG => cell_robust hD hr hpos hT hnT hB hh0 hnh hβ₀ he hG)
  refine le_trans (Nat.cast_le.mpr ?_) hZ
  refine (weakUps_mono X B le_rfl hβ).trans (Set.ncard_le_ncard ?_ (Set.toFinite _))
  rintro i ⟨h1, h2⟩
  refine ⟨?_, h2⟩
  exact (prim_mem_Ioc hD (s.fpos (left_mem_Icc.mpr s.lt.le))
    (s.fpos (right_mem_Icc.mpr s.lt.le)) _).mpr ⟨h1.1.lt_of_ne (hXc i).symm, h1.2⟩

end OracleCount.SharpCount
