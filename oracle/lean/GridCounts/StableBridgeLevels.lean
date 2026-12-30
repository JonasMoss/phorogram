module
public import GridCounts.StableBridgeLLN
public import GridCounts.JumpMono
import Mathlib.Tactic

/-! # Strict price brackets from a finite set of intensity levels

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Fixed-mesh continuity suffices to choose the brackets. Their number
depends only on the range and the desired vertical error, even if a
very small price interval carries most of the intensity change.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


private theorem bridge_level {a b B ε : ℝ} (ha : 0 ≤ a) (hab : a+ε < b)
    (hb : b ≤ B) (hε : 0 < ε) :
    ∃ i ∈ range (⌈B/ε⌉₊+1), a < (i:ℝ)*ε ∧ (i:ℝ)*ε < b := by
  let i := ⌊a/ε⌋₊+1
  have hlo : a < (i:ℝ)*ε := (div_lt_iff₀ hε).mp (by
    simpa [i] using Nat.lt_floor_add_one (a/ε))
  have hhi : (i:ℝ)*ε < b := by
    simp only [i,Nat.cast_add,Nat.cast_one]
    linarith only [hab,(le_div_iff₀ hε).mp (Nat.floor_le (div_nonneg ha hε.le))]
  have hi : (i:ℝ) ≤ ⌈B/ε⌉₊ :=
    ((le_div_iff₀ hε).mpr (hhi.le.trans hb)).trans (Nat.le_ceil _)
  exact ⟨i,mem_range.mpr (Nat.lt_succ_of_le (by exact_mod_cast hi)),hlo,hhi⟩

theorem bridge_levels {f : ℝ → ℝ} {B ε : ℝ} (hε : 0 < ε)
    (hf : AntitoneOn f (Icc (-1) 1)) (hc : ContinuousOn f (Icc (-1) 1))
    (hl : 0 ≤ f 1) (hr : f (-1) ≤ B) :
    ∃ S : Finset ℝ, S.card ≤ ⌈B/ε⌉₊+3 ∧ (∀ z ∈ S, |z| ≤ 1) ∧
      ∀ β : ℝ, |β| < 1 → ∃ a ∈ S, ∃ b ∈ S, a < β ∧ β < b ∧
        f a ≤ f β + 2*ε ∧ f β ≤ f b + 2*ε := by
  have h₁ : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨le_rfl,by norm_num⟩
  have h₂ : (1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num,le_rfl⟩
  have hp (i : ℕ) : ∃ z ∈ Icc (-1:ℝ) 1, (i:ℝ)*ε ∈ Icc (f 1) (f (-1)) → f z = i*ε := by
    by_cases h : (i:ℝ)*ε ∈ Icc (f 1) (f (-1))
    · obtain ⟨z,hz,he⟩ := intermediate_value_Icc' h₁.2 hc h
      exact ⟨z,hz,fun _ => he⟩
    exact ⟨1,h₂,fun he => (h he).elim⟩
  choose z hz he using hp
  let I := range (⌈B/ε⌉₊+1)
  let S := insert (-1:ℝ) (insert 1 (I.image z))
  have hi (i : ℕ) (h : i ∈ I) : z i ∈ S :=
    mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_image_of_mem z h))))
  refine ⟨S,?_,?_,?_⟩
  · have h₀ := card_insert_le (-1:ℝ) (insert 1 (I.image z))
    have h₃ := card_insert_le (1:ℝ) (I.image z)
    have h₄ : (I.image z).card ≤ ⌈B/ε⌉₊+1 := card_image_le.trans_eq (card_range _)
    unfold S
    omega
  · intro y hy
    simp only [S,mem_insert,mem_image] at hy
    rcases hy with rfl|rfl|⟨i,_,rfl⟩
    · norm_num
    · norm_num
    · exact abs_le.mpr (hz i)
  intro β hβ
  have hβ' : β ∈ Icc (-1:ℝ) 1 := abs_le.mp hβ.le
  have hf₁ := hf h₁ hβ' hβ'.1
  have hf₂ := hf hβ' h₂ hβ'.2
  have hleft : ∃ a ∈ S, a < β ∧ f a ≤ f β + 2*ε := by
    by_cases h : f (-1) ≤ f β + 2*ε
    · exact ⟨-1,mem_insert_self _ _,(abs_lt.mp hβ).1,h⟩
    obtain ⟨i,hI,hlo,hhi⟩ := bridge_level (hl.trans hf₂)
      (show f β + ε < f β + 2*ε by linarith) ((not_le.mp h).le.trans hr) hε
    have hei := he i ⟨hf₂.trans hlo.le,hhi.le.trans (not_le.mp h).le⟩
    exact ⟨z i,hi i hI,lt_of_not_ge fun ha =>
      (hlo.trans_eq hei.symm).not_ge (hf hβ' (hz i) ha),hei.trans_le hhi.le⟩
  obtain ⟨a,ha,ha',ha''⟩ := hleft
  by_cases h : f β ≤ f 1 + 2*ε
  · exact ⟨a,ha,1,by simp [S],ha',(abs_lt.mp hβ).2,ha'',h⟩
  obtain ⟨i,hI,hlo,hhi⟩ := bridge_level (show 0 ≤ f β - 2*ε by linarith)
    (show f β - 2*ε + ε < f β by linarith) (hf₁.trans hr) hε
  have hei := he i ⟨by linarith,hhi.le.trans hf₁⟩
  exact ⟨a,ha,z i,hi i hI,ha',lt_of_not_ge fun hb =>
    (hei.trans_lt hhi).not_ge (hf (hz i) hβ' hb),ha'',by linarith only [hei,hlo]⟩

end OracleCount.GridCone
