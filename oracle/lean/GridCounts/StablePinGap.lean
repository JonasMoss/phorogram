module
public import GridCounts.StablePinPrice
import Mathlib.Tactic

/-! # Charging an unrestricted count gap to the price of pinning

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Compare the unrestricted minima to any two zero-price rivals. A
single price, even chosen from the data, suffices if it has a
positive lower bound chosen before the mesh.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {n j : ℕ} {u h L t B a ε d γ b : ℝ} {p : Path × Path} {x : ℕ → ℝ}

theorem pin_gap_cost (hu : 0 < u) (hh : 0 < h) (hp : p ∈ nearGap n u γ b) :
    let S := latticeSites 0 u
    let W := linePath p
    let v := linePrice u h
    v*b < 2*lineZeroMin n u p -
      (segmentValue S 0 (u*n) (fee W id (-v)) + segmentValue S 0 (u*n) (fee W id v)) + 2*γ := by
  intro S W v
  have hv : 0 < v := by unfold v linePrice; positivity
  obtain ⟨j,m,hgap,⟨y,hy,hc⟩,⟨z,hz,hc'⟩⟩ := hp
  have hs := sampleSites_finite 0 0 (u*n) hu
  have hcost (v : ℝ) {x : ℕ → ℝ} {l : ℕ} (hx : Route S 0 (u*n) x l) :
      segmentValue S 0 (u*n) (fee W id v) ≤ pathCost (fee W id 0) x 0 l + l*v := by
    rw [← fee_path_price]
    exact (hx.minimum (P:=fun _ _ => True) trivial hs _).2
      (mem_routeCosts.mpr ⟨x,l,hx,trivial,rfl⟩)
  have h₁ := hcost (-v) hy
  have h₂ := hcost v hz
  unfold W
  unfold W at h₁ h₂
  linarith only [h₁,h₂,hc,hc',mul_lt_mul_of_pos_left hgap hv]

def pinSuccess (n : ℕ) (u B d a ε : ℝ) (p : Path × Path) : Prop :=
  let S := latticeSites 0 u
  let L := (n:ℝ)*u
  let t := (1/u)^((1:ℝ)/5)
  ∃ x j, Route S 0 (u*n) x j ∧ BestPath S (fee (linePath p) id 0) x j ∧
    ∃ h ∈ Icc d a,
      pinCost S 0 (u*n) (linePath p) (B/t^2) x j (linePrice u h) ≤ h*ε*L*u

theorem stable_pin_gap {R q : ℝ} (hR : 1 ≤ R) (B : ℝ) (hε : 0 < ε) (hq : 0 < q) :
    ∃ a > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ n : ℕ,
      0 < n → 1 ≤ (n:ℝ)*u → (n:ℝ)*u ≤ R →
        let L := (n:ℝ)*u
        let t := (1/u)^((1:ℝ)/5)
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ d > (0:ℝ),
          pinSuccess n u B d a ε p →
            p ∉ nearGap n u (d*ε*L*u) (4*ε*L*t) := by
  obtain ⟨a,ha,hp⟩ := stable_pin_price hR B hε hq
  refine ⟨a,ha,?_⟩
  filter_upwards [hp,self_mem_nhdsWithin] with u hp hu n hn hl hr
  change 0 < u at hu
  intro L t
  obtain ⟨E,hE,he⟩ := hp n hn hl hr
  refine ⟨E,hE,?_⟩
  rintro p hpe d hd ⟨x,j,hx,hb,h,⟨hdh,hha⟩,hc⟩ hgap
  have hh := hd.trans_le hdh
  have h₁ := he p hpe hx hb h hh.le hha
  have h₂ := pin_gap_cost hu hh hgap
  have h₃ : d*ε*L*u ≤ h*ε*L*u :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hdh hε.le) (zero_le_one.trans hl)) hu.le
  dsimp only at h₁ h₂
  unfold pinCost at hc
  unfold L t at *
  rw [linePrice_window hu] at h₁ h₂
  linarith only [h₁,h₂,h₃,hc]

end OracleCount.GridCone
