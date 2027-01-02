module
public import GridCounts.StableEnergyFit
import Mathlib.Tactic

/-! # A sufficient slope test for zero-price stability

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
First fix a length bound, then choose the energy threshold, then
the allowable missed variation and loss. No count condition enters
the test. Its validity for the Gaussian lattice is open.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


theorem stable_energy_reduction {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ c > (0:ℝ), ∀ η : ℝ, 0 < η → ∀ d : ℝ, 0 < d → ∃ δ > (0:ℝ),
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let L := (k:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          energyFits k u (d*L*u) (c*L*u) η p → p ∉ nearGap k u (δ*L*u) (ε*L*t) := by
  let v := min 1 (q/3)
  have hv : 0 < v := lt_min one_pos (by positivity)
  have he : 0 < ε/3 := by positivity
  obtain ⟨c,hc,a,ha,h⟩ := stable_energy hR he hv
  obtain ⟨b,hb,hn⟩ := stable_nested hR he hv
  obtain ⟨C,hC,hv'⟩ := stable_subset_variation hR
  refine ⟨c,hc,fun η hη d hd => ?_⟩
  let e := min 1 η
  have he' : 0 < e := lt_min one_pos hη
  let f := C*v^6*e^5
  let δ := min (min a b) (min d f)
  have hδ : 0 < δ := lt_min (lt_min ha hb) (lt_min hd (by unfold f; positivity))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h,hn,hv' v hv (min_le_left _ _),self_mem_nhdsWithin]
    with u h hn hv' hu k hk hl hr
  change 0 < u at hu
  obtain ⟨E,hE,h₁⟩ := h k hk hl hr
  obtain ⟨F,hF,h₂⟩ := hn k hk hl hr
  obtain ⟨G,hG,h₃⟩ := hv' k hk hl hr e he' (min_le_left _ _)
  have hp : lineLaw.real (E ∪ F ∪ G) ≤ q :=
    (measureReal_union_le _ _).trans ((add_le_add ((measureReal_union_le _ _).trans
      (add_le_add hE hF)) hG).trans (by linarith only [show v ≤ q/3 from min_le_right _ _]))
  refine ⟨E ∪ F ∪ G,hp,?_⟩
  intro p hp hf
  let L := (k:ℝ)*u
  let t := (1/u)^((1:ℝ)/5)
  have hle {w : ℝ} (hw : δ ≤ w) : δ*L*u ≤ w*L*u :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw (zero_le_one.trans hl)) hu.le
  have h₄ := hle (show δ ≤ a from (min_le_left _ _).trans (min_le_left _ _))
  have h₅ := hle (show δ ≤ b from (min_le_left _ _).trans (min_le_right _ _))
  have h₆ := hle (show δ ≤ f from (min_le_right _ _).trans (min_le_right _ _))
  rw [show ε*L*t = 3*(ε/3*L*t) by ring]
  refine hf.no_gap hu (by positivity)
    (hle ((min_le_right _ _).trans (min_le_left _ _))) ?_ ?_ ?_
  · intro x y j m hx hy hs
    exact h₁ p (fun h => hp (Or.inl (Or.inl h))) (hx.mono h₄) hy hs
  · intro x y j m hx hy hs
    exact h₂ p (fun h => hp (Or.inl (Or.inr h))) (hx.mono h₅) (hy.mono h₅) hs
  · intro x y j m hx hb hy
    exact (h₃ p (fun h => hp (Or.inr h)) (hx.mono h₆) hb (hy.mono h₆)).trans (min_le_right _ _)

/-- One positive probability, even for arbitrarily small capped error.
The tolerance and the bound on missed variation may depend on the
error threshold and block count, and must precede the mesh. -/
def StableEnergy : Prop :=
  ∃ q > (0:ℝ), ∃ᶠ m : ℕ in atTop, ∃ R ≥ (1:ℝ),
    ∀ c : ℝ, 0 < c → ∃ η > (0:ℝ), ∃ d > (0:ℝ),
      ∀ᶠ u in 𝓝[>] (0:ℝ), ∃ k : ℕ, (m:ℝ) ≤ (k:ℝ)*u ∧
        let L := ((m*k:ℕ):ℝ)*u
        L ≤ R ∧ ∃ E : Set (Path × Path), lineLaw.real E ≤ 1-q ∧
          ∀ p ∉ E, energyFits (m*k) u (d*L*u) (c*L*u) η p

theorem StableEnergy.stableWindow (h : StableEnergy) : StableWindow := by
  obtain ⟨q,hq,h⟩ := h
  intro ε hε
  refine ⟨q/2,half_pos hq,(h.and_eventually (eventually_gt_atTop 0)).mono ?_⟩
  rintro m ⟨⟨R,hR,hr⟩,hm⟩
  obtain ⟨c,hc,h⟩ := stable_energy_reduction hR hε (half_pos hq)
  obtain ⟨η,hη,d,hd,hd'⟩ := hr c hc
  obtain ⟨δ,hδ,h'⟩ := h η hη d hd
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hd',h',self_mem_nhdsWithin] with u hu h' hu'
  change 0 < u at hu'
  obtain ⟨k,hk,hl,E,hE,he⟩ := hu
  have hk' : 0 < k := Nat.cast_pos.mp (pos_of_mul_pos_left ((Nat.cast_pos.mpr hm).trans_le hk) hu'.le)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hL : 1 ≤ ((m*k:ℕ):ℝ)*u := by
    rw [Nat.cast_mul,mul_assoc]
    exact one_le_mul_of_one_le_of_one_le hm' (hm'.trans hk)
  obtain ⟨F,hF,hf⟩ := h' _ (Nat.mul_pos hm hk') hL hl
  refine ⟨k,hk,(measureReal_mono ?_).trans ((measureReal_union_le E F).trans
    ((add_le_add hE hF).trans_eq (by ring)))⟩
  intro p hp
  by_contra hn
  exact hf p (fun h => hn (Or.inr h)) (he p (fun h => hn (Or.inl h))) hp

theorem StableEnergy.noJump (h : StableEnergy) : NoJump := h.stableWindow.noJump

end OracleCount.GridCone
