module

public import SharpCount.Basic
public import SharpCount.Envelope
public import SharpCount.WindowTree

/-! # Up-crossings and tube time of one cell

Time is probability time in [0,1]. In window coordinates the scaled Poisson path minus the curve is
the gap divided by the square root of the expected number of observations. So up-crossings and the
time in a tube are both counted by `tubeMass`. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount
open GeneralPilot SharpRisk

variable {f g : ℝ → ℝ} {n : ℕ} {X : Fin n → ℝ} {B : Bins} {T a b p x K d : ℝ}

/-! ### The gap in probability time -/

/-- Where f is positive, `place` returns the position. -/
theorem place_eq (hD : Dens f g) (hB : FreePartition B) (hx : x ∈ Icc (0:ℝ) 1) (hf : 0 < f x) :
    place f X B (prim f x) = x := by
  have ht : prim f x ∈ Icc (0:ℝ) 1 := by rw [← hD.image]; exact mem_image_of_mem _ hx
  have h := (hD.place_mem (X := X) hB ht).2
  rcases lt_trichotomy (place f X B (prim f x)) x with h1 | h1 | h1
  · exact ((hD.prim_lt h1 (.inr hf)).ne h).elim
  · exact h1
  · exact ((hD.prim_lt h1 (.inl hf)).ne h.symm).elim

theorem sqrt_cube (hT : 0 < T) (hn : (n:ℝ) = T^3) : √(n:ℝ) = T*√T := by
  rw [hn, show T^3 = T^2*T by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hT.le]

/-- The curve is the centered count minus the gap. -/
theorem curve_gap (hD : Dens f g) (hB : FreePartition B) (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (hx : x ∈ Icc (0:ℝ) 1) (hf : 0 < f x) :
    √(n:ℝ) * timeCurve f X B T (prim f x) =
      before (times f X) (prim f x) - n*prim f x - gap X B x := by
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have h1 (i : Fin n) : prim f (X i) < prim f x ↔ X i < x :=
    ⟨fun h => lt_of_not_ge fun hle => (hD.mono hle).not_gt h, fun h => hD.prim_lt h (.inr hf)⟩
  have h2 : before (times f X) (prim f x) = n*leftCDF X x := by
    unfold before times draw leftCDF
    simp only [h1]
    field_simp
  have h3 : 0 < √T := Real.sqrt_pos.mpr hT
  rw [h2, gap, timeCurve, place_eq hD hB hx hf, sqrt_cube hT hn]
  field_simp
  rw [hn]
  ring

/-- In window coordinates the path minus the curve is the scaled gap. -/
theorem window_gap (hD : Dens f g) (hr : Reg f X) (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (hB : FreePartition B) (hb : 0 < b) (hnb : 1 ≤ (n:ℝ)*b)
    (hu : HasEnergyOn (timeCurve f X B T) p (p+b) 1) :
    ∃ u, HasEnergyOn u 0 1 1 ∧ ∀ x ∈ Icc (0:ℝ) 1, 0 < f x → prim f x ∈ Ioc p (p+b) →
      preState (1/√((n:ℝ)*b)) (windowJumps p b (times f X)) ((prim f x-p)/b) -
        u ((prim f x-p)/b) = gap X B x/√((n:ℝ)*b) := by
  let C := ∑ i, if (times f X).2 i ≤ p then (1:ℝ) else 0
  refine ⟨_, hu.rescale hb ((C - (n:ℝ)*p)/√(n:ℝ)), fun x hx hf hp => ?_⟩
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have h1 := window_preState (w := times f X) hr.inj hb hnb hp
  have h2 := curve_gap (X := X) hD hB hT hn hx hf
  change preState (1/√((n:ℝ)*b)) _ _ = (_ - (n:ℝ)*prim f x - (C - (n:ℝ)*p))/√((n:ℝ)*b) at h1
  rw [h1, show p + b*((prim f x-p)/b) = prim f x by field_simp; ring]
  have h3 : timeCurve f X B T (prim f x) =
      (before (times f X) (prim f x) - n*prim f x - gap X B x)/√(n:ℝ) := by
    rw [← h2]; field_simp
  rw [h3, Real.sqrt_mul hn0.le]
  field_simp
  ring

/-! ### Up-crossings -/

/-- The up-crossings in a set of times. -/
def upsTime (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) (S : Set ℝ) : ℝ := ups X B (prim f ⁻¹' S)

theorem ups_mono (X : Fin n → ℝ) (B : Bins) {I J : Set ℝ} (h : I ⊆ J) : ups X B I ≤ ups X B J :=
  Set.ncard_le_ncard (fun _ hi => ⟨h hi.1, hi.2⟩) (Set.toFinite _)

theorem ups_union (X : Fin n → ℝ) (B : Bins) (I J : Set ℝ) :
    ups X B (I ∪ J) ≤ ups X B I + ups X B J := by
  refine (Set.ncard_le_ncard ?_ (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  rintro i ⟨h1 | h1, h2⟩
  · exact .inl ⟨h1, h2⟩
  · exact .inr ⟨h1, h2⟩

theorem upsTime_sub (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) : SubCount (upsTime f X B) where
  empty := by simp [upsTime, ups]
  mono h := Nat.cast_le.mpr (ups_mono X B (preimage_mono h))
  union S R := by unfold upsTime; rw [preimage_union]; exact_mod_cast ups_union X B _ _

/-- Up-crossings are observations. -/
theorem upsTime_le_count (f : ℝ → ℝ) (X : Fin n → ℝ) (B : Bins) (S : Set ℝ) :
    upsTime f X B S ≤ countIn S (times f X) := by
  classical
  have h : (countIn S (times f X)) = (Finset.univ.filter fun i => prim f (X i) ∈ S).card := by
    unfold countIn times draw
    rw [Finset.card_filter]
  have h' : ups X B (prim f ⁻¹' S) ≤ (Finset.univ.filter fun i => prim f (X i) ∈ S).card := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun i hi => by simpa using hi.1) (Set.toFinite _)
  rw [h]
  exact Nat.cast_le.mpr h'

/-- The tube bound at radius one observation. -/
theorem upsTime_charge (hD : Dens f g) (hr : Reg f X) (hpos : ∀ i, 0 < f (X i)) (hT : 0 < T)
    (hn : (n:ℝ) = T^3) (hB : FreePartition B) (hb : 0 < b) (hnb : 1 ≤ (n:ℝ)*b)
    (hu : HasEnergyOn (timeCurve f X B T) p (p+b) 1)
    (hK : ∀ u, HasEnergyOn u 0 1 1 → ∀ d ∈ Icc (1/√((n:ℝ)*b)) 1,
      tubeMass (1/√((n:ℝ)*b)) (windowJumps p b (times f X)) u d ≤ K*d) :
    upsTime f X B (Ioc p (p+b)) ≤ √((n:ℝ)*b)*K := by
  classical
  obtain ⟨u, hu1, hgap⟩ := window_gap hD hr hT hn hB hb hnb hu
  have hs : 1 ≤ √((n:ℝ)*b) := Real.one_le_sqrt.mpr hnb
  have hs0 : 0 < √((n:ℝ)*b) := by linarith
  let ε := 1/√((n:ℝ)*b)
  have he : 0 < ε := by unfold ε; positivity
  let τ := windowJumps p b (times f X)
  let S := τ.filter fun t => |preState ε τ t - u t| ≤ ε
  have h1 : upsTime f X B (Ioc p (p+b)) ≤ S.card := by
    rw [upsTime, ups, ← Set.ncard_coe_finset]
    have : Set.ncard {i : Fin n | X i ∈ prim f ⁻¹' Ioc p (p+b) ∧ gap X B (X i) ∈ Ioc (-1:ℝ) 0} ≤
        Set.ncard (S : Set ℝ) := by
      refine Set.ncard_le_ncard_of_injOn (fun i => (prim f (X i) - p)/b) ?_ ?_ (Set.toFinite _)
      · rintro i ⟨h2, h3⟩
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, ?_⟩)
        · unfold τ
          rw [windowJumps, ite_eq_left hr.inj]
          exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩
        · rw [hgap _ (Ioo_subset_Icc_self (hr.mem i)) (hpos i) h2, abs_div, abs_of_pos hs0]
          refine div_le_div_of_nonneg_right (abs_le.mpr ⟨h3.1.le, h3.2.trans zero_le_one⟩) hs0.le
      · intro i _ j _ hij
        have hij : (prim f (X i) - p)/b = (prim f (X j) - p)/b := hij
        exact hr.inj (sub_left_injective ((div_left_inj₀ hb.ne').mp hij))
    exact_mod_cast this
  have h2 : (S.card:ℝ)*ε^2 ≤ tubeMass ε τ u ε := by
    rw [tubeMass, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact le_add_of_nonneg_left measureReal_nonneg
  have h3 := h2.trans (hK u hu1 ε ⟨le_rfl, (div_le_one hs0).mpr hs⟩)
  have h4 : (S.card:ℝ)*ε ≤ K := by
    have : (S.card:ℝ)*ε*ε ≤ K*ε := by linarith [show (S.card:ℝ)*ε^2 = S.card*ε*ε by ring]
    exact le_of_mul_le_mul_right this he
  refine h1.trans ?_
  have h5 : (S.card:ℝ) = √((n:ℝ)*b)*(S.card*ε) := by unfold ε; field_simp
  rw [h5]
  gcongr

end OracleCount.SharpCount
