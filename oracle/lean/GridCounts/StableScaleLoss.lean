module
public import GridCounts.StableTollFamily
import Mathlib.Tactic

/-! # The price gap pays for zero-price losses across scales

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
At price h, compare both minimizers to the two at ρ h. A single difference
of count gaps controls the loss, up to ρ times the smaller gap.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u h ρ : ℝ} {n : ℕ} {p : Path × Path}

def scaleLoss (n : ℕ) (u h ρ : ℝ) (p : Path × Path) :=
  lineBinsGap n u h p - (1-ρ)*lineBinsGap n u (ρ*h) p

theorem scale_count_anti (hn : 0 < n) (hu : 0 < u) (p : Path × Path) :
    Antitone (fun β => (lineBins n u β p:ℝ)) := by
  intro β β' h
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  obtain ⟨x,hl,hr,hx⟩ := lineBins_attained hn hu β p
  obtain ⟨y,hl',hr',hy⟩ := lineBins_attained hn hu β' p
  exact Nat.cast_le.mpr (hx.count_antitone hy (hl.trans hl'.symm) (hr.trans hr'.symm)
    (mul_lt_mul_of_pos_right h (by positivity)))

theorem scaleLoss_bounds (hn : 0 < n) (hu : 0 < u) (hh : 0 < h)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (p : Path × Path) :
    0 ≤ lineBinsGap n u h p - lineBinsGap n u (ρ*h) p ∧
    lineBinsGap n u h p - lineBinsGap n u (ρ*h) p ≤ scaleLoss n u h ρ p := by
  have hm := scale_count_anti hn hu p
  have he := mul_le_of_le_one_left hh.le hρ'
  exact ⟨sub_nonneg.mpr (sub_le_sub (hm (neg_le_neg he)) (hm he)),
    sub_le_sub le_rfl (mul_le_of_le_one_left
      (lineBinsGap_nonneg hn hu (mul_pos hρ hh) p) (by linarith))⟩

def priceGain (n : ℕ) (u h : ℝ) (p : Path × Path) :=
  let V := fun w => segmentValue (latticeSites 0 u) 0 (u*n) (fee (linePath p) id w)
  2 * lineZeroMin n u p - (V (-linePrice u h) + V (linePrice u h))

theorem priceGain_support (hn : 0 < n) (hu : 0 < u) (p : Path × Path) (a b : ℝ) :
    priceGain n u a p + (linePrice u b - linePrice u a) * lineBinsGap n u a p ≤
      priceGain n u b p := by
  have hs := sampleSites_finite 0 0 (u*n) hu
  have bound (c d : ℝ) :
      segmentValue (latticeSites 0 u) 0 (u*n) (fee (linePath p) id (linePrice u d)) ≤
        segmentValue (latticeSites 0 u) 0 (u*n) (fee (linePath p) id (linePrice u c)) +
          (linePrice u d - linePrice u c)*lineBins n u c p := by
    obtain ⟨x,hl,hr,hx⟩ := lineBins_attained hn hu c p
    have hr' := hx.route hl hr
    refine ((hr'.minimum (P:=fun _ _ => True) trivial hs (fee (linePath p) id (linePrice u d))).2
      (mem_routeCosts.mpr ⟨x,_,hr',trivial,rfl⟩)).trans_eq ?_
    rw [← hr'.optimum_cost hs hx,fee_path_price,fee_path_price _ _ (linePrice u c)]
    ring
  have h₁ := bound (-a) (-b)
  rw [show linePrice u (-a) = -linePrice u a by simp [linePrice],
      show linePrice u (-b) = -linePrice u b by simp [linePrice]] at h₁
  dsimp only [priceGain,lineBinsGap]
  linarith only [h₁,bound a b]

theorem priceGain_zero (n : ℕ) (u : ℝ) (p : Path × Path) : priceGain n u 0 p = 0 := by
  simp only [priceGain,linePrice,zero_mul,neg_zero,segmentValue,lineZeroMin]
  ring

theorem priceGain_bounds (hn : 0 < n) (hu : 0 < u) (h ρ : ℝ) (p : Path × Path) :
    0 ≤ linePrice u h * lineBinsGap n u h p - priceGain n u h p ∧
    linePrice u h * lineBinsGap n u h p - priceGain n u h p ≤
      linePrice u h * scaleLoss n u h ρ p := by
  have h₀ := priceGain_support hn hu p h 0
  have h₁ := priceGain_support hn hu p (ρ*h) h
  have h₂ := priceGain_support hn hu p 0 (ρ*h)
  rw [priceGain_zero,show linePrice u 0 = 0 by simp [linePrice]] at h₀ h₂
  rw [show linePrice u (ρ*h) = ρ*linePrice u h by unfold linePrice; ring] at h₁ h₂
  have hg : lineBinsGap n u 0 p = 0 := by simp [lineBinsGap]
  rw [hg] at h₂
  unfold scaleLoss
  constructor <;> linarith only [h₀,h₁,h₂]

end OracleCount.GridCone
