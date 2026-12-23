module

public import Threshold.Shift
public import Threshold.FewCells
import Mathlib.Tactic

/-! # Quiet cells contain few up-crossings

An interval on which f ≥ lo is cut into cells of length w⁸/T in time. All cells outside a set J of
at most D T cells miss the set S or miss one of the levels b and -b. Then S contains at most δ T²
up-crossings in the mean, uniformly over the partition, S, b and J. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.Threshold
open GeneralPilot SharpRisk SharpCount

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {T h p b β δ : ℝ}

/-- No observation with time in I has a gap in (bT-1, bT]. -/
def NoLevel (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) (b T : ℝ) (I : Set ℝ) : Prop :=
  ∀ i, prim f (X i) ∈ I → gap X B (X i) ∉ Ioc (b*T-1) (b*T)

/-- The cell with index j, in times. -/
def cell (t₀ h : ℝ) (j : ℕ) : Set ℝ := Ioc (t₀+j*h) (t₀+j*h+h)

/-- Lemma 4 of the note. Only full cells are assumed to be quiet. The last piece of the interval
lies in a window of full length, and `grid_sum` bounds it without quietness. -/
theorem quiet_sum {lo Λ D δ : ℝ} (hlo : 0 < lo) (hΛ : 0 ≤ Λ) (hD0 : 0 ≤ D) (hδ : 0 < δ) :
    ∃ w b₁ : ℝ, 0 < w ∧ w ≤ 1 ∧ 0 < b₁ ∧
    ∀ (f g : ℝ → ℝ) (hi c d : ℝ), Dens f g → Spot f lo hi c d → ∀ᶠ n : ℕ in atTop,
    ∃ R : (Fin n → ℝ) → ℝ, (∀ X, 0 ≤ R X) ∧ Integrable R (iidLaw (densLaw f) n) ∧
      (∫ X, R X ∂iidLaw (densLaw f) n) ≤ δ*(n:ℝ)^(2/3:ℝ) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ B, FreePartition B →
        (n:ℝ)*(∫ x in c..d, (histogram X B x - f x)^2) ≤ Λ*(n:ℝ)^(1/3:ℝ) →
        ∀ (S : Set ℝ) (b : ℝ), |b| ≤ b₁ → ∀ J : Finset ℕ, (J.card:ℝ) ≤ D*(n:ℝ)^(1/3:ℝ) →
        (∀ j ∉ J, prim f c+j*(w^8/(n:ℝ)^(1/3:ℝ))+w^8/(n:ℝ)^(1/3:ℝ) ≤ prim f d →
          (∀ i, prim f (X i) ∈ cell (prim f c) (w^8/(n:ℝ)^(1/3:ℝ)) j → X i ∉ S) ∨
          NoLevel f X B b ((n:ℝ)^(1/3:ℝ)) (cell (prim f c) (w^8/(n:ℝ)^(1/3:ℝ)) j) ∨
          NoLevel f X B (-b) ((n:ℝ)^(1/3:ℝ)) (cell (prim f c) (w^8/(n:ℝ)^(1/3:ℝ)) j)) →
        (ups X B (S ∩ Icc c d) : ℝ) ≤ R X := by
  classical
  obtain ⟨C₁, hC₁, H₁⟩ := grid_sum
  obtain ⟨C₂, hC₂, H₂⟩ := few_cells
  have hL : 0 ≤ Λ/lo := by positivity
  have hK : 0 < (C₁+C₂)*(1+Λ/lo+D) := by positivity
  set w := min 1 (δ/((C₁+C₂)*(1+Λ/lo+D))) with hwdef
  have hw : 0 < w := by positivity
  have hw1 : w ≤ 1 := min_le_left _ _
  have hwδ : (C₁+C₂)*(1+Λ/lo+D)*w ≤ δ := by
    rw [← le_div_iff₀' hK]; exact min_le_right _ _
  clear_value w
  obtain ⟨β, ε₀, hβ, hε₀, hlik⟩ := unit_shift (show 0 < w^5 by positivity)
    (show 0 < w^8 by positivity)
  refine ⟨w, β*w^4, hw, hw1, by positivity, fun f g hi c d hD s => ?_⟩
  have ht : 0 < prim f d - prim f c := sub_pos.mpr (hD.prim_lt s.lt
    (.inl (s.fpos (left_mem_Icc.mpr s.lt.le))))
  filter_upwards [large_root (max 2 (max (1/w^4) (max (2/(ε₀*w^4)) (w^8/(prim f d-prim f c)))))]
    with n hTm
  set T := (n:ℝ)^(1/3:ℝ) with hTn
  simp only [max_le_iff] at hTm
  obtain ⟨m1, m2, m3, m4⟩ := hTm
  have hT : 0 < T := by linarith
  have hn : (n:ℝ) = T^3 := by rw [hTn]; exact root_cube n
  rw [div_le_iff₀ (by positivity)] at m2 m4
  have h1 : 1/(T*w^4) < ε₀ := by
    rw [div_le_iff₀ (by positivity)] at m3
    rw [div_lt_iff₀ (by positivity)]; linarith [show T*(ε₀*w^4) = ε₀*(T*w^4) by ring]
  have h2 : w^8/T ≤ prim f d - prim f c := by rw [div_le_iff₀' hT]; exact m4
  have hh : 0 < w^8/T := by positivity
  have h01 {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : prim f x ∈ Icc (0:ℝ) 1 := by
    rw [← hD.image]; exact mem_image_of_mem _ hx
  have hc := h01 ⟨s.left, s.lt.le.trans s.right⟩
  have hd := h01 ⟨s.left.trans s.lt.le, s.right⟩
  have hnh : (n:ℝ)*(w^8/T) = (T*w^4)^2 := by rw [hn]; field_simp
  have hnh1 : 1 ≤ (n:ℝ)*(w^8/T) := by rw [hnh]; exact one_le_pow₀ m2
  have hs : √((n:ℝ)*(w^8/T)) = T*w^4 := by rw [hnh, Real.sqrt_sq (by positivity)]
  set h := w^8/T with hhdef
  set t₀ := prim f c with ht₀
  set t₁ := prim f d with ht₁
  let N := ⌊(t₁-t₀)/h⌋₊
  have hN : t₀+N*h ≤ t₁ := by
    have := Nat.floor_le (show 0 ≤ (t₁-t₀)/h from div_nonneg (by linarith) hh.le)
    rw [le_div_iff₀ hh] at this; linarith
  have hfull (j : ℕ) (hj : t₀+j*h+h ≤ t₁) : j < N := by
    refine Nat.lt_of_succ_le (Nat.le_floor ?_)
    rw [le_div_iff₀ hh]; push_cast; linarith
  obtain ⟨R₁, r1, r2, r3, r4⟩ := H₁ (fun _ => ShiftGood β (w^5)) ∅ ε₀ w hw hw1
    (fun _ _ => hlik) f g hD n T m1 hn h t₀ t₁ (Λ/lo) m2 h1 rfl hc.1 hd.2 (by linarith) hL
    (fun _ _ => by simpa using hT.le)
  obtain ⟨R₂, q1, q2, q3, q4⟩ := H₂ f g hD n T m1 hn w h t₀ t₁ (Λ/lo) D hw hw1 m2 rfl hc.1 hd.2
    hL hD0 N hN
  refine ⟨fun X => R₁ X + R₂ X, fun X => add_nonneg (r1 X) (q1 X), r2.add q2, ?_, ?_⟩
  · rw [integral_add r2 q2, root_sq, ← hTn]
    refine (add_le_add r3 q3).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hwδ (sq_nonneg T)))
    have : 0 ≤ C₁*D*w*T^2 := by positivity
    calc _ ≤ C₁*(1+Λ/lo)*w*T^2 + C₂*(1+Λ/lo+D)*w*T^2 + C₁*D*w*T^2 := by linarith
      _ = _ := by ring
  · filter_upwards [r4, q4, hD.reg n, hD.positive n, ae_ne hD n c] with X hX hX' hr hpos hne
      B hB hl S b hb J hJ hq
    have hE := interval_energy hD s hB hT hn hl
    let J' := J.filter fun j : ℕ => t₀+j*h+h ≤ t₁
    let U : Set ℝ := ⋃ j ∈ J', cell t₀ h j
    let Z (I : Set ℝ) : ℝ := ups X B (prim f ⁻¹' I ∩ (S \ prim f ⁻¹' U))
    have a1 : Z (Ioc t₀ t₁) ≤ R₁ X := by
      refine hX B hB hE (1/T) le_rfl Z (fun p q r hpq hqr => ?_) (fun I => ?_)
        fun j _ h3 h4 he hg => ?_
      · have : Ioc p r = Ioc p q ∪ Ioc q r := (Ioc_union_Ioc_eq_Ioc hpq hqr).symm
        simp only [Z, this, preimage_union, union_inter_distrib_right]
        exact_mod_cast ups_union X B _ _
      · refine le_trans ?_ (le_max_left _ _)
        exact Nat.cast_le.mpr (ups_mono X B inter_subset_left)
      · rw [hs]
        have hz : (0:ℝ) ≤ T*w^4*w^5 := by positivity
        have empty (h5 : ∀ i, prim f (X i) ∈ cell t₀ h j → X i ∉ S \ prim f ⁻¹' U) :
            Z (Ioc (t₀+j*h) (t₀+j*h+h)) = 0 := by
          have : {i : Fin n | X i ∈ prim f ⁻¹' (Ioc (t₀+j*h) (t₀+j*h+h)) ∩ (S \ prim f ⁻¹' U) ∧
              gap X B (X i) ∈ Ioc (-1:ℝ) 0} = ∅ :=
            eq_empty_iff_forall_notMem.mpr fun i hi => h5 i hi.1.1 hi.1.2
          simp only [Z, ups, this, ncard_empty, Nat.cast_zero]
        have quiet (a : ℝ) (ha : |a| ≤ β*w^4) (h5 : NoLevel f X B a T (cell t₀ h j)) :
            Z (Ioc (t₀+j*h) (t₀+j*h+h)) ≤ T*w^4*w^5 := by
          have h6 := quiet_cell (b := a) hD hr hpos hT hn hB hh hnh1 he hg (by
            rw [hs, abs_mul, abs_of_pos hT]
            calc |a| * T ≤ β*w^4*T := by gcongr
              _ = _ := by ring) h5
          rw [hs] at h6
          exact le_trans (Nat.cast_le.mpr (ups_mono X B inter_subset_left)) h6
        by_cases hj : j ∈ J
        · rw [empty fun i hi h5 => h5.2 (mem_iUnion₂.mpr ⟨j, Finset.mem_filter.mpr ⟨hj, h4⟩, hi⟩)]
          exact hz
        · rcases hq j hj h4 with h5 | h5 | h5
          · rw [empty fun i hi h6 => h5 i hi h6.1]; exact hz
          · exact quiet b hb h5
          · exact quiet (-b) (by rwa [abs_neg]) h5
    have a2 := hX' B hB hE J' (fun j hj => Finset.mem_range.mpr
      (hfull j (Finset.mem_filter.mp hj).2)) (le_trans (by
        exact_mod_cast Finset.card_filter_le _ _) hJ)
    have a3 : upsTime f X B U ≤ ∑ j ∈ J', upsTime f X B (cell t₀ h j) :=
      (upsTime_sub f X B).biUnion J' _
    have a4 : (ups X B (S ∩ Icc c d) : ℝ) ≤ Z (Ioc t₀ t₁) + upsTime f X B U := by
      have : ups X B (S ∩ Icc c d) ≤ ups X B ((prim f ⁻¹' Ioc t₀ t₁ ∩ (S \ prim f ⁻¹' U)) ∪
          prim f ⁻¹' U) := by
        refine Set.ncard_le_ncard (fun i hi => ⟨?_, hi.2⟩) (Set.toFinite _)
        obtain ⟨h5, h6⟩ := hi.1
        have h7 : prim f (X i) ∈ Ioc t₀ t₁ :=
          (prim_mem_Ioc hD (s.fpos (left_mem_Icc.mpr s.lt.le))
            (s.fpos (right_mem_Icc.mpr s.lt.le)) _).mpr ⟨h6.1.lt_of_ne (hne i).symm, h6.2⟩
        by_cases h8 : X i ∈ prim f ⁻¹' U
        · exact .inr h8
        · exact .inl ⟨h7, h5, h8⟩
      simp only [Z, upsTime]
      exact_mod_cast this.trans (ups_union X B _ _)
    simp only [cell] at a3
    linarith

end OracleCount.Threshold
