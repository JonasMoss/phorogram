module

public import SharpCount.Rigidity
import Mathlib.Tactic

/-! # Rigidity for a fixed length

Lemma 11 of `oracle/notes/clt-lean.md`. `rigidity` is for long chains, with an error that is small
compared with the length. Here the length L is fixed, and the error tends to zero with the tilt η.
All chains start at the same point, so no pins and no blocks are needed. The bound for one path is
linear in the shift costs of the cells and in the least cost, so no events are needed either. -/

open MeasureTheory Set Filter
noncomputable section
@[expose] public section
namespace OracleCount.SharpCount.Mesh
open GeneralPilot SharpRisk

section path
variable {δ a : ℝ} {W : ℕ → ℝ} {π π' : Finset ℕ} {k H x : ℕ} {z t η : ℝ}

/-- Bound for the distance of two nearly optimal interpolations. H is the length of a cell. -/
def itpBound (δ : ℝ) (W : ℕ → ℝ) (t z : ℝ) (H k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k/H), (second δ W t (j*H) H 0 k + 2*z)/(2*t) +
    2*√(H*δ*(best (cst δ W) 0 k + z))

/-- The mean slopes of one cell. -/
theorem cell_close (hδ : 0 < δ) (hp : 0 ∈ π) (hq : k ∈ π) (hp' : 0 ∈ π') (hq' : k ∈ π')
    (hz : tot (cst δ W) π 0 k ≤ best (cst δ W) 0 k + z)
    (hz' : tot (cst δ W) π' 0 k ≤ best (cst δ W) 0 k + z) (ht : 0 < t) {y : ℕ} (hy : y+H ≤ k) :
    |cellSlope δ W π y H - cellSlope δ W π' y H| ≤ (second δ W t y H 0 k + 2*z)/(2*t) := by
  have h1 := slope_compare hδ hp hq hp' hq' (Nat.zero_le y) hy hz hz' t
  have h2 := slope_compare hδ hp' hq' hp hq (Nat.zero_le y) hy hz' hz t
  rw [abs_le, le_div_iff₀ (by positivity), ← neg_div, div_le_iff₀ (by positivity)]
  constructor <;> linarith

/-- **The interpolations of two nearly optimal partitions** are close everywhere. -/
theorem itp_all (hδ : 0 < δ) (hH : 0 < H) (hp : 0 ∈ π) (hq : k ∈ π) (hp' : 0 ∈ π') (hq' : k ∈ π')
    (hz0 : 0 ≤ z) (hz : tot (cst δ W) π 0 k ≤ best (cst δ W) 0 k + z)
    (hz' : tot (cst δ W) π' 0 k ≤ best (cst δ W) 0 k + z) (ht : 0 < t) (hx : x ≤ k) :
    |Itp δ W π x - Itp δ W π' x| ≤ itpBound δ W t z H k := by
  set F := fun x => δ * (Slp δ W π x - Slp δ W π' x) with hF
  set u := fun j => (second δ W t (j*H) H 0 k + 2*z)/(2*t) with hu
  have e : Itp δ W π x - Itp δ W π' x = ∑ v ∈ Finset.Ico 0 x, F v := by
    have h1 := Itp_sub (W := W) hδ hq (Nat.zero_le x) hx
    have h2 := Itp_sub (W := W) hδ hq' (Nat.zero_le x) hx
    rw [Itp_knot δ W hp] at h1
    rw [Itp_knot δ W hp'] at h2
    simp only [hF, mul_sub, Finset.sum_sub_distrib]
    linarith
  have cells (N : ℕ) (hN : N*H ≤ k) :
      |∑ v ∈ Finset.Ico 0 (N*H), F v| ≤ ∑ j ∈ Finset.range N, u j := by
    induction N with
    | zero => simp
    | succ N ih =>
      have e1 : (N+1)*H = N*H+H := by ring
      rw [e1] at hN ⊢
      rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le (N*H)) (Nat.le_add_right _ H),
        Finset.sum_range_succ]
      refine (abs_add_le _ _).trans (add_le_add (ih (by omega)) ?_)
      have h1 := cell_close hδ hp hq hp' hq' hz hz' ht hN
      rwa [cellSlope, cellSlope, ← Finset.sum_sub_distrib,
        Finset.sum_congr rfl fun v _ => (mul_sub δ _ _).symm] at h1
  have k1 : x/H*H ≤ x := Nat.div_mul_le_self _ _
  have k2 : x < x/H*H + H := Nat.lt_div_mul_add hH
  have rest (ρ : Finset ℕ) (h : tot (cst δ W) ρ 0 k ≤ best (cst δ W) 0 k + z) :
      ∑ v ∈ Finset.Ico (x/H*H) x, δ * |Slp δ W ρ v| ≤ √(H*δ*(best (cst δ W) 0 k + z)) := by
    refine Real.le_sqrt_of_sq_le ((slope_sum_sq hδ _ k1).trans ?_)
    have h3 : wid δ (x/H*H) x ≤ H*δ := by
      have : wid δ (x/H*H) (x/H*H+H) = H*δ := by unfold wid; push_cast; ring
      rw [← this]; exact wid_le hδ le_rfl k2.le
    have h4 : ∑ v ∈ Finset.Ico (x/H*H) x, δ * Slp δ W ρ v ^ 2 ≤ best (cst δ W) 0 k + z :=
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico (Nat.zero_le _) hx)
        fun _ _ _ => by positivity).trans (energy_le hδ ρ 0 k)).trans h
    have h5 : 0 ≤ ∑ v ∈ Finset.Ico (x/H*H) x, δ * Slp δ W ρ v ^ 2 :=
      Finset.sum_nonneg fun _ _ => by positivity
    gcongr
  have b1 : |∑ v ∈ Finset.Ico (x/H*H) x, F v| ≤ 2*√(H*δ*(best (cst δ W) 0 k + z)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ v ∈ Finset.Ico (x/H*H) x, (δ * |Slp δ W π v| + δ * |Slp δ W π' v|) := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [hF, abs_mul, abs_of_pos hδ, ← mul_add]
          gcongr
          exact abs_sub _ _
      _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith [rest π hz, rest π' hz']
  have b2 : ∑ j ∈ Finset.range (x/H), u j ≤ ∑ j ∈ Finset.range (k/H), u j := by
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.mpr (Nat.div_le_div_right hx)) fun j hj _ => ?_
    have h1 : j*H+H ≤ k := by
      have := Nat.mul_le_mul_right H (Finset.mem_range.1 hj)
      have h2 := Nat.div_mul_le_self k H
      rw [Nat.succ_mul] at this; omega
    have := second_nonneg (W := W) hδ (Nat.zero_le (j*H)) h1 t
    simp only [hu]; positivity
  rw [e, ← Finset.sum_Ico_consecutive _ (Nat.zero_le (x/H*H)) k1, itpBound]
  exact (abs_add_le _ _).trans (add_le_add ((cells _ (k1.trans hx)).trans b2) b1)

/-- **The second difference in η for one path.** -/
theorem gap_chain (ha : 0 < a) (hδ : 0 < δ) (hH : 0 < H) (hη : 0 ≤ η) (ht : 0 < t)
    (hz : z = η*(wid δ 0 k/a)) :
    gapOf (cst δ W) (tub a δ W) η 0 k ≤
      η * (wid δ 0 k * ((3*itpBound δ W t z H k + 2*√(z*wid δ 0 k))/a^2)) := by
  have hk := Nat.zero_le k
  have hw := wid_nonneg hδ hk
  have hz0 : 0 ≤ z := by rw [hz]; positivity
  have hg := gapOf_nonneg (G := cst δ W) (F := tub a δ W) (η := η) hk
  obtain ⟨π, π', h1, h2, h3, h4, he⟩ := gapOf_eq (cst δ W) (tub a δ W) η hk
  have a1 := best_le_tot (G := cst δ W) h1 h2 hk
  have a2 := best_le_tot (G := cst δ W) h3 h4 hk
  have a3 := tot_tub_le (W := W) ha hδ π hk
  have a4 := tot_tub_nonneg (W := W) ha hδ π' 0 k
  have a5 := mul_le_mul_of_nonneg_left (show tot (tub a δ W) π 0 k - tot (tub a δ W) π' 0 k ≤
    wid δ 0 k / a by linarith) hη
  rw [← hz] at a5
  have z1 : tot (cst δ W) π 0 k ≤ best (cst δ W) 0 k + z := by linarith
  have z2 : tot (cst δ W) π' 0 k ≤ best (cst δ W) 0 k + z := by linarith
  set s := itpBound δ W t z H k
  have hs (j : ℕ) (hj : j ≤ k) : |Itp δ W π j - Itp δ W π' j| ≤ s :=
    itp_all hδ hH h1 h2 h3 h4 hz0 z1 z2 ht hj
  have hs0 : 0 ≤ s := (abs_nonneg _).trans (hs 0 hk)
  have hr : √(4*z*wid δ 0 k + 4*s^2) ≤ 2*√(z*wid δ 0 k) + 2*s := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have h5 := Real.sq_sqrt (mul_nonneg hz0 hw)
    nlinarith [mul_nonneg (Real.sqrt_nonneg (z*wid δ 0 k)) hs0]
  have cell (x : ℕ) (hx : x ∈ Finset.Ico 0 k) :
      tub a δ W (lo π x) (hi π x) x - tub a δ W (lo π' x) (hi π' x) x ≤
        δ * ((3*s + 2*√(z*wid δ 0 k))/a^2) := by
    have hx := (Finset.mem_Ico.1 hx).2
    have h5 := hi_le h2 hx
    have h6 := hi_le h4 hx
    refine (le_abs_self _).trans ((cell_tube ha hδ h1 h2 h3 h4 (Nat.zero_le x) hx hz0 z1 z2
      (fun j _ hj => hs j (by omega)) (wid_le hδ (Nat.zero_le _) h5)
      (wid_le hδ (Nat.zero_le _) h6)).trans ?_)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (sq_nonneg a)) hδ.le
  have h7 : tot (tub a δ W) π 0 k - tot (tub a δ W) π' 0 k ≤
      wid δ 0 k * ((3*s + 2*√(z*wid δ 0 k))/a^2) := by
    rw [tot, tot, ← Finset.sum_sub_distrib, ← sum_const_cells hk]
    exact Finset.sum_le_sum cell
  have h8 := mul_le_mul_of_nonneg_left h7 hη
  rw [he]; linarith

end path

/-- The mean of the least cost. -/
theorem best_mean {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 0 < k) :
    ∫ g, best (cst δ (path δ g)) 0 k ∂gaussLaw ≤ (k*δ)^3/12 + 1 := by
  have h := integral_mono (best_cst_integrable hδ 0 k) (modelCost_integrable 1 1 δ 0 k)
    fun g => by
      change best (cst δ (path δ g)) 0 k ≤ modelCost 1 1 δ g 0 k
      rw [modelCost_eq hδ g hk]; exact best_le_step _ hk
  refine h.trans (le_of_eq ?_)
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  simp only [modelCost, one_pow, one_mul, Nat.cast_zero, sub_zero]
  rw [integral_add (integrable_const _) ((gaussLaw_sum_sq_integrable _).div_const _),
    integral_const, probReal_univ, one_smul, integral_div, gaussLaw_sum_sq, Nat.card_Ico,
    Nat.sub_zero, div_self hk'.ne']

/-- **Rigidity for a fixed length** (Lemma 11). For small η the tilted least cost is linear in η up
to ϑ η, for all fine meshes at once. -/
theorem rigid_window {L a ϑ : ℝ} (hL : 0 < L) (ha : 0 < a) (hϑ : 0 < ϑ) : ∃ η₀ δ₀ : ℝ,
    0 < η₀ ∧ 0 < δ₀ ∧ ∀ (δ : ℝ) (k : ℕ), 0 < δ → δ ≤ δ₀ → k*δ = L → ∀ η, 0 < η → η ≤ η₀ →
      Integrable (fun g => gapOf (cst δ (path δ g)) (tub a δ (path δ g)) η 0 k) gaussLaw ∧
      ∫ g, gapOf (cst δ (path δ g)) (tub a δ (path δ g)) η 0 k ∂gaussLaw ≤ ϑ*η := by
  obtain ⟨C, hC, hsec⟩ := second_mean
  set κ := ϑ*a^2/(4*L) with hκ
  have hκ0 : 0 < κ := by positivity
  set M := L^3/12 + 3 with hM
  have hM0 : 0 < M := by positivity
  set r := min 1 ((κ/(3*M))^2) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := min_le_left _ _
  have hr2 : 3*(√r*M) ≤ κ := by
    have h1 : √r ≤ κ/(3*M) := Real.sqrt_le_iff.mpr ⟨by positivity, min_le_right _ _⟩
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  set B := 2*L/r with hB
  have hB0 : 0 < B := by positivity
  set t := min 1 (2*κ/(3*B*C)) with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : 3*(B*(C*t/2)) ≤ κ := by
    have h1 : t ≤ 2*κ/(3*B*C) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  set ζ := min 1 (min (κ*t/(3*B)) ((κ/2)^2/L)) with hζ
  have hζ0 : 0 < ζ := by positivity
  refine ⟨ζ*(a/L), r/2, by positivity, by positivity, fun δ k hδ hδ0 hk η hη hη0 => ?_⟩
  have hw : wid δ 0 k = L := by rw [← hk]; simp [wid]
  have hk0 : 0 < k := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.cast_zero, zero_mul] at hk; exact hL.ne hk
  set z := η*(wid δ 0 k/a) with hz
  have hz0 : 0 < z := by rw [hz, hw]; positivity
  have hzζ : z ≤ ζ := by
    rw [hz, hw]
    calc _ ≤ ζ*(a/L)*(L/a) := by gcongr
      _ = ζ := by field_simp
  have z1 : z ≤ 1 := hzζ.trans (min_le_left _ _)
  have z2 : 3*(B*(z/t)) ≤ κ := by
    have h1 : z ≤ κ*t/(3*B) := hzζ.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    calc _ = z*(3*B)/t := by ring
      _ ≤ κ*t/t := by gcongr
      _ = κ := by field_simp
  have z3 : 2*√(z*L) ≤ κ := by
    have h1 : z ≤ (κ/2)^2/L := hzζ.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hL] at h1
    have := Real.sqrt_le_iff.mpr ⟨show 0 ≤ κ/2 by positivity, h1⟩
    linarith
  -- the length of a cell
  obtain ⟨H, hH1, hH2⟩ : ∃ H : ℕ, r/2 ≤ H*δ ∧ H*δ ≤ r := by
    have e1 := Nat.floor_le (show 0 ≤ r/δ by positivity)
    have e2 := (Nat.lt_floor_add_one (r/δ)).le
    rw [le_div_iff₀ hδ] at e1
    rw [div_le_iff₀ hδ] at e2
    exact ⟨⌊r/δ⌋₊, by linarith, e1⟩
  have hH : 0 < H := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.cast_zero, zero_mul] at hH1; linarith
  have hN : ((k/H : ℕ):ℝ) ≤ B := by
    have h1 : ((k/H : ℕ):ℝ)*H ≤ k := by exact_mod_cast Nat.div_mul_le_self k H
    have h2 : ((k/H : ℕ):ℝ)*(r/2) ≤ L := by
      calc _ ≤ ((k/H : ℕ):ℝ)*(H*δ) := by gcongr
        _ = ((k/H : ℕ):ℝ)*H*δ := by ring
        _ ≤ k*δ := by gcongr
        _ = L := hk
    rw [hB, le_div_iff₀ hr0]; linarith
  -- the shift costs
  have hs (j : ℕ) (hj : j ∈ Finset.range (k/H)) :
      Integrable (fun g => second δ (path δ g) t (j*H) H 0 k) gaussLaw ∧
        ∫ g, second δ (path δ g) t (j*H) H 0 k ∂gaussLaw ≤ C*t^2 := by
    have h1 : j*H+H ≤ k := by
      have := Nat.mul_le_mul_right H (Finset.mem_range.1 hj)
      have h2 := Nat.div_mul_le_self k H
      rw [Nat.succ_mul] at this; omega
    exact hsec δ t (j*H) H k hδ (by linarith) hH (by linarith) ht0 ht1 (fun _ => 0) (fun _ => k)
      measurable_const measurable_const (fun _ => Nat.zero_le _) (fun _ => h1) (fun _ => le_rfl)
      (fun _ _ => rfl) fun _ _ => rfl
  have ib := best_cst_integrable hδ 0 k
  -- a bound that is linear in the shift costs and in the least cost
  let R (g : ℕ → ℝ) : ℝ :=
    ∑ j ∈ Finset.range (k/H), (second δ (path δ g) t (j*H) H 0 k + 2*z)/(2*t) +
      √r*(1 + (best (cst δ (path δ g)) 0 k + z))
  have hsq (g : ℕ → ℝ) : itpBound δ (path δ g) t z H k ≤ R g := by
    have hE : 0 ≤ best (cst δ (path δ g)) 0 k + z := add_nonneg (best_nonneg hδ _ _ _) hz0.le
    unfold itpBound
    refine add_le_add le_rfl ?_
    have h1 : √(H*δ*(best (cst δ (path δ g)) 0 k + z)) ≤ √r*√(best (cst δ (path δ g)) 0 k + z) := by
      rw [← Real.sqrt_mul hr0.le]
      exact Real.sqrt_le_sqrt (by gcongr)
    have h2 : 2*√(best (cst δ (path δ g)) 0 k + z) ≤ 1 + (best (cst δ (path δ g)) 0 k + z) := by
      nlinarith [Real.sq_sqrt hE, sq_nonneg (√(best (cst δ (path δ g)) 0 k + z) - 1)]
    nlinarith [mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg r)]
  have i1 (j : ℕ) (hj : j ∈ Finset.range (k/H)) : Integrable
      (fun g => (second δ (path δ g) t (j*H) H 0 k + 2*z)/(2*t)) gaussLaw :=
    ((hs j hj).1.add (integrable_const _)).div_const _
  have i2 : Integrable (fun g => ∑ j ∈ Finset.range (k/H),
      (second δ (path δ g) t (j*H) H 0 k + 2*z)/(2*t)) gaussLaw := integrable_finsetSum _ i1
  have i3 : Integrable (fun g => best (cst δ (path δ g)) 0 k + z) gaussLaw :=
    ib.add (integrable_const _)
  have i4 : Integrable (fun g => 1 + (best (cst δ (path δ g)) 0 k + z)) gaussLaw :=
    (integrable_const _).add i3
  have i5 : Integrable (fun g => √r*(1 + (best (cst δ (path δ g)) 0 k + z))) gaussLaw :=
    i4.const_mul _
  have iR : Integrable R gaussLaw := i2.add i5
  have mR : ∫ g, R g ∂gaussLaw ≤ B*(C*t/2 + z/t) + √r*M := by
    have e1 : ∫ g, R g ∂gaussLaw = ∑ j ∈ Finset.range (k/H),
        ∫ g, (second δ (path δ g) t (j*H) H 0 k + 2*z)/(2*t) ∂gaussLaw +
          √r*(1 + (∫ g, best (cst δ (path δ g)) 0 k ∂gaussLaw + z)) := by
      change ∫ g, (_ + _) ∂gaussLaw = _
      rw [integral_add i2 i5, integral_finsetSum _ i1, integral_const_mul,
        integral_add (integrable_const _) i3, integral_add ib (integrable_const _),
        integral_const, integral_const, probReal_univ, one_smul, one_smul]
    rw [e1]
    refine add_le_add ?_ ?_
    · have h1 : ∀ j ∈ Finset.range (k/H),
          ∫ g, (second δ (path δ g) t (j*H) H 0 k + 2*z)/(2*t) ∂gaussLaw ≤ C*t/2 + z/t := by
        intro j hj
        rw [integral_div, integral_add (hs j hj).1 (integrable_const _), integral_const,
          probReal_univ, one_smul, div_le_iff₀ (by positivity)]
        have : (C*t/2 + z/t)*(2*t) = C*t^2 + 2*z := by field_simp
        rw [this]; linarith [(hs j hj).2]
      refine (Finset.sum_le_sum h1).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      gcongr
    · have h1 := best_mean hδ hk0
      rw [hk] at h1
      gcongr
      linarith
  -- the second difference
  have hgap (g : ℕ → ℝ) : gapOf (cst δ (path δ g)) (tub a δ (path δ g)) η 0 k ≤
      η*(L*((3*R g + 2*√(z*L))/a^2)) := by
    have h1 := gap_chain (W := path δ g) ha hδ hH hη.le ht0 hz
    rw [hw] at h1
    refine h1.trans ?_
    gcongr
    exact hsq g
  have ig : Integrable (fun g => gapOf (cst δ (path δ g)) (tub a δ (path δ g)) η 0 k)
      gaussLaw :=
    (((ib.const_mul 2).sub (best_til_integrable ha hδ η (Nat.zero_le k))).sub
      (best_til_integrable ha hδ (-η) (Nat.zero_le k)))
  refine ⟨ig, ?_⟩
  have j1 : Integrable (fun g => 3*R g + 2*√(z*L)) gaussLaw :=
    (iR.const_mul 3).add (integrable_const _)
  refine (integral_mono ig (((j1.div_const _).const_mul _).const_mul _) hgap).trans ?_
  rw [integral_const_mul, integral_const_mul, integral_div, integral_add (iR.const_mul 3)
    (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
  calc _ ≤ η*(L*((4*κ)/a^2)) := by
        gcongr
        linarith
    _ = ϑ*η := by rw [hκ]; field_simp

end OracleCount.SharpCount.Mesh
