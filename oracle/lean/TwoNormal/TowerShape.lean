module

public import TwoNormal.TowerStep
import Mathlib.Tactic

/-!
# The density with steps is in the class

A new cut is put at both ends and at the middle of each step. Between two cuts the density with
steps is the old one plus a constant, or a constant plus half of a smooth step
(`Mild.steps_shape`).
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable section
@[expose] public section
namespace TwoNormal
open TameBins CantorBins
open CantorBins.Bumps (dens dens_eq dens_zero)

variable {U V : ℝ → ℝ} {M m : ℕ} {τ δ x y a b c : ℝ} {S : Set ℝ}

/-- A smooth function with a slope, convex or concave, gives a curved density. -/
theorem Mild.curved (h : Mild U) (h0 : 0 ≤ a) (h1 : b ≤ 1) (hd : ∀ x ∈ Ioo a b, deriv U x ≠ 0)
    (hc : ConvexOn ℝ (Ioo a b) U ∨ ConcaveOn ℝ (Ioo a b) U) : Curved (dens U) a b := by
  have e : EqOn (fun x => 1 + U x) (dens U) (Ioo a b) := fun x hx =>
    (dens_eq ⟨h0.trans hx.1.le, hx.2.le.trans h1⟩).symm
  refine ⟨fun x hx => by rw [← e hx]; exact h.pos x, ?_, fun x hx => ?_, ?_⟩
  · exact ((contDiff_const.add h.smooth).of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn.congr
      fun x hx => (e hx).symm
  · rw [deriv_dens ⟨h0.trans_lt hx.1, hx.2.trans_le h1⟩]; exact hd x hx
  · exact hc.imp (fun h => ((convexOn_const 1 h.1).add h).congr e)
      fun h => ((concaveOn_const 1 h.1).add h).congr e

/-- What a curved density says about the function. -/
theorem Mild.of_curved (h0 : 0 ≤ a) (h1 : b ≤ 1) (h : Curved (dens U) a b) :
    (∀ x ∈ Ioo a b, deriv U x ≠ 0) ∧ (ConvexOn ℝ (Ioo a b) U ∨ ConcaveOn ℝ (Ioo a b) U) := by
  have e : EqOn (fun x => -1 + dens U x) U (Ioo a b) := fun x hx => by
    change -1 + dens U x = U x
    rw [dens_eq ⟨h0.trans hx.1.le, hx.2.le.trans h1⟩]; ring
  refine ⟨fun x hx => ?_, h.convex.imp (fun h => ((convexOn_const _ h.1).add h).congr e)
    fun h => ((concaveOn_const _ h.1).add h).congr e⟩
  rw [← deriv_dens ⟨h0.trans_lt hx.1, hx.2.trans_le h1⟩]; exact h.slope x hx

/-- The function plus a constant is curved where the function is. -/
theorem Mild.curved_const (hV : Mild V) (h0 : 0 ≤ a) (h1 : b ≤ 1) (h : Curved (dens U) a b)
    (hc : ∀ x ∈ Ioo a b, V x = c + U x) : Curved (dens V) a b := by
  obtain ⟨h2, h3⟩ := Mild.of_curved h0 h1 h
  have e : EqOn (fun x => c + U x) V (Ioo a b) := fun x hx => (hc x hx).symm
  refine hV.curved h0 h1 (fun x hx => ?_) (h3.imp
    (fun h => ((convexOn_const c h.1).add h).congr e)
    fun h => ((concaveOn_const c h.1).add h).congr e)
  have : V =ᶠ[𝓝 x] fun x => c + U x := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using hc y hy
  rw [this.deriv_eq, deriv_const_add]; exact h2 x hx

/-- Half of a smooth step is curved. -/
theorem Mild.curved_foot (hV : Mild V) (hM : 0 < M) (hτ : 0 < τ) (h0 : 0 ≤ a) (h1 : b ≤ 1)
    {B : ℝ} (hB : 0 < B) (hc : ∀ x ∈ Ioo a b, V x = c + B * riser M τ m x)
    (hI : (∀ x ∈ Ioo a b, (x * M - m) / τ ∈ Ioo (0 : ℝ) (1 / 2)) ∨
      ∀ x ∈ Ioo a b, (x * M - m) / τ ∈ Ioo (1 / 2 : ℝ) 1) : Curved (dens V) a b := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have e : EqOn (fun x => c + B * riser M τ m x) V (Ioo a b) := fun x hx => (hc x hx).symm
  let L : ℝ →ᵃ[ℝ] ℝ := AffineMap.lineMap (-(m : ℝ) / τ) (-(m : ℝ) / τ + M / τ)
  have hL (x : ℝ) : L x = (x * M - m) / τ := by
    simp only [L, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul]; ring
  have hf : riser M τ m = rise ∘ L := funext fun x => by simp [riser, hL]
  refine hV.curved h0 h1 (fun x hx => ?_) (hI.imp (fun hI => ?_) fun hI => ?_)
  · have h2 : V =ᶠ[𝓝 x] fun x => c + B * riser M τ m x := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using hc y hy
    rw [h2.deriv_eq, deriv_const_add, deriv_const_mul _ (foot_deriv x).differentiableAt,
      (foot_deriv x).deriv]
    have h3 : (x * M - m) / τ ∈ Ioo (0 : ℝ) 1 := by
      rcases hI with hI | hI
      · have := hI x hx; exact ⟨this.1, this.2.trans (by norm_num)⟩
      · have := hI x hx; exact ⟨lt_trans (by norm_num) this.1, this.2⟩
    have := hump_pos h3
    have := humpMass_pos
    positivity
  · have h2 : ConvexOn ℝ (Ioo a b) (riser M τ m) := by
      rw [hf]
      exact (rise_convex.comp_affineMap L).subset (fun x hx => by
        rw [mem_preimage, hL]; exact hI x hx) (convex_Ioo _ _)
    exact ((convexOn_const c h2.1).add (h2.smul hB.le)).congr e
  · have h2 : ConcaveOn ℝ (Ioo a b) (riser M τ m) := by
      rw [hf]
      exact (rise_concave.comp_affineMap L).subset (fun x hx => by
        rw [mem_preimage, hL]; exact hI x hx) (convex_Ioo _ _)
    exact ((concaveOn_const c h2.1).add (h2.smul hB.le)).congr e

/-- **The density with steps is in the class.** -/
theorem Mild.steps_shape (h : Mild U) (hs : Shape (dens U))
    (hV : Mild fun x => U x + steps U M τ δ x) (hM : 0 < M) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hδ : 0 < δ) : Shape (dens fun x => U x + steps U M τ δ x) := by
  classical
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  obtain ⟨Z, hZ⟩ := hs.pieces
  let P (r : ℝ) : Finset ℝ := (Finset.range (M + 1)).image fun m : ℕ => ((m : ℝ) + r) / M
  have hP {r : ℝ} {m : ℕ} (hm : m ≤ M) : ((m : ℝ) + r) / M ∈ P r :=
    Finset.mem_image.2 ⟨m, Finset.mem_range.2 (Nat.lt_succ_of_le hm), rfl⟩
  refine hV.shape (Z := Z ∪ (P 0 ∪ P (τ / 2) ∪ P τ)) ?_ ?_ fun a b h0 hab h1 hz => ?_
  · refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
    simpa using hP (r := 0) (Nat.zero_le M)
  · refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
    have := hP (r := 0) (le_refl M)
    rwa [add_zero, div_self hM'.ne'] at this
  simp only [Finset.mem_union] at hz
  -- the cell
  set z := (a + b) / 2 with hzd
  set m := ⌊z * M⌋₊
  have z0 : 0 ≤ z := by linarith
  have m1 : (m : ℝ) ≤ z * M := Nat.floor_le (by positivity)
  have m2 : z * M < m + 1 := Nat.lt_floor_add_one _
  have m3 : m < M := by
    have : (m : ℝ) < M := m1.trans_lt (mul_lt_of_lt_one_left hM' (by linarith))
    exact_mod_cast this
  have side {r : ℝ} {k : ℕ} (hk : k ≤ M) (hr : r ∈ ({0, τ / 2, τ} : Set ℝ)) :
      ((k : ℝ) + r) / M ≤ a ∨ b ≤ ((k : ℝ) + r) / M := by
    by_contra! h3
    refine hz _ (.inr ?_) h3
    rcases hr with rfl | rfl | rfl
    exacts [.inl (.inl (hP hk)), .inl (.inr (hP hk)), .inr (hP hk)]
  have a1 : (m : ℝ) / M ≤ a := by
    have := side (k := m) m3.le (.inl rfl)
    rw [add_zero] at this
    refine this.resolve_right fun h3 => ?_
    have := (div_le_iff₀ hM').2 m1
    linarith
  have b1 : b ≤ ((m : ℝ) + 1) / M := by
    have := side (k := m + 1) m3 (.inl rfl)
    rw [add_zero, Nat.cast_add_one] at this
    refine this.resolve_left fun h3 => ?_
    have := (lt_div_iff₀ hM').2 m2
    linarith
  have hx {x : ℝ} (hx : x ∈ Ioo a b) : x ∈ Icc ((m : ℝ) / M) ((m + 1) / M) :=
    ⟨a1.trans hx.1.le, hx.2.le.trans b1⟩
  by_cases hm : m ∈ cells U M
  · -- a cell with a step
    obtain ⟨-, d, hd⟩ := mem_cells.1 hm
    set c := d + δ * (stair M τ (cells U M) (m / M) - ∫ t in (0 : ℝ)..1, stair M τ (cells U M) t)
    have hc : ∀ x ∈ Ioo a b, U x + steps U M τ δ x = c + δ / M * riser M τ m x := by
      intro x hx'
      have h3 := hx hx'
      rw [hd x ⟨a1.trans_lt hx'.1, hx'.2.trans_le b1⟩, steps, stair_cell hM hτ hτ1 hm
        ((div_le_iff₀ hM').1 h3.1) ((le_div_iff₀ hM').1 h3.2)]
      simp only [c]; ring
    have lin {x : ℝ} : 0 < (x * M - m) / τ ↔ (m : ℝ) / M < x := by
      rw [div_pos_iff_of_pos_right hτ, sub_pos, div_lt_iff₀ hM']
    have lin2 {x r : ℝ} : (x * M - m) / τ < r ↔ x < (m + r * τ) / M := by
      rw [div_lt_iff₀ hτ, lt_div_iff₀ hM', sub_lt_iff_lt_add']
    have lin3 {x r : ℝ} : r < (x * M - m) / τ ↔ (m + r * τ) / M < x := by
      rw [lt_div_iff₀ hτ, div_lt_iff₀ hM', lt_sub_iff_add_lt']
    have hB : 0 < δ / M := by positivity
    rcases side (k := m) m3.le (.inr (.inl rfl)) with k1 | k1
    · rcases side (k := m) m3.le (.inr (.inr rfl)) with k2 | k2
      · refine .inl ⟨c + δ / M, fun x hx' => ?_⟩
        rw [hc x hx', riser_one hτ ((div_le_iff₀ hM').1 (k2.trans hx'.1.le)), mul_one]
      · refine .inr (hV.curved_foot hM hτ h0 h1 hB hc (.inr fun x hx' => ⟨lin3.2 ?_, lin2.2 ?_⟩))
        · rw [one_div_mul_eq_div]; exact k1.trans_lt hx'.1
        · rw [one_mul]; exact hx'.2.trans_le k2
    · refine .inr (hV.curved_foot hM hτ h0 h1 hB hc (.inl fun x hx' => ⟨lin.2 ?_, lin2.2 ?_⟩))
      · exact a1.trans_lt hx'.1
      · rw [one_div_mul_eq_div]; exact hx'.2.trans_le k1
  · -- a cell without a step
    have hc : ∀ x ∈ Ioo a b, U x + steps U M τ δ x = steps U M τ δ (m / M) + U x := fun x hx' => by
      rw [steps_off hM hτ hτ1 hm (hx hx'), add_comm]
    rcases hZ a b hab fun w hw => hz w (.inl hw) with h3 | ⟨d, -, h3⟩ | h3
    · have h4 : z ∈ Ioo a b := ⟨by linarith, by linarith⟩
      have h5 := h3 z h4
      rw [dens_eq ⟨z0, by linarith⟩] at h5
      exact absurd h5 (h.pos z).ne'
    · refine .inl ⟨steps U M τ δ (m / M) + (d - 1), fun x hx' => ?_⟩
      have h5 := h3 x hx'
      rw [dens_eq ⟨h0.trans hx'.1.le, hx'.2.le.trans h1⟩] at h5
      rw [hc x hx']; linarith
    · exact .inr (hV.curved_const h0 h1 h3 hc)

end TwoNormal
