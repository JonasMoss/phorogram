module
public import GridCounts.StableTollCut
import Mathlib.Tactic

/-! # A common cut for both signed prices and all zero-price optima

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The forcing event has a fixed physical length. Choose that length
before the mesh, then absorb the count error into the window size.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r v γ s R : ℝ} {W : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    {x y z : ℕ → ℝ} {j m n a b c d : ℕ} {N : Finset ℝ}
variable {u h ε q L t : ℝ} {k K : ℕ} {p : Path × Path}

theorem stable_toll_middle (hε : 0 < ε) (hq : 0 < q) :
    ∃ M > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ n : ℕ, M ≤ (n:ℝ)*u →
      ∀ h : ℝ, |h| ≤ 1 →
      let L := (n:ℝ)*u
      let t := (1/u)^((1:ℝ)/5)
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∃ z : ℝ,
        TollCut n u (-h) p z (ε*L*t) ∧ TollCut n u h p z (ε*L*t) ∧
        ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, Route (latticeSites 0 u) 0 (u*(n+n:ℕ)) x j →
          BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j →
          ∃ i, 0 < i ∧ i < j ∧ x i = z := by
  have hq' : 0 < q/3 := by positivity
  obtain ⟨C,c,u₀,_,hc,hu₀,hr⟩ := wiener_line_rate
  have ht : Tendsto (fun B : ℕ => C * exp (-c*√(B:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul,mul_zero] using
      (tendsto_exp_neg_atTop_nhds_zero.comp
        ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hc)).const_mul C
  obtain ⟨B,hB,hB'⟩ := ((eventually_gt_atTop (0:ℕ)).and (ht.eventually (gt_mem_nhds hq'))).exists
  obtain ⟨D,hD,hd⟩ := stable_toll_cut hB hq'
  refine ⟨max (B:ℝ) (D/ε),by positivity,?_⟩
  filter_upwards [hd,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu₀)]
    with u hd hu hu' n hn h hh L t
  change 0 < u at hu
  have hn' : (B:ℝ) ≤ u*n := by rw [mul_comm]; exact (max_le_iff.mp hn).1
  have hdt : D*t ≤ ε*L*t := by
    apply mul_le_mul_of_nonneg_right _ (show 0 ≤ t by unfold t; positivity)
    rw [mul_comm ε]
    exact (div_le_iff₀ hε).mp (max_le_iff.mp hn).2
  let d := u*n - B
  obtain ⟨E,hE,he⟩ := hd (-h) (by rwa [abs_neg]) n hn'
  obtain ⟨F,hF,hf⟩ := hd h hh n hn'
  let G := {p | ¬ lineSite (linePath p) 0 u d B}
  have hG : lineLaw.real G ≤ q/3 :=
    (hr 0 u d B hu (le_of_lt hu') (by exact_mod_cast hB)).trans (le_of_lt hB')
  refine ⟨E ∪ (F ∪ G),(measureReal_union_le _ _).trans
    ((add_le_add hE ((measureReal_union_le _ _).trans (add_le_add hF hG))).trans_eq (by ring)),?_⟩
  intro p hp
  obtain ⟨hp₁,hp'⟩ := not_or.mp hp
  obtain ⟨hp₂,hp₃⟩ := not_or.mp hp'
  obtain ⟨z,_,hz,hs⟩ : lineSite (linePath p) 0 u d B := of_not_not hp₃
  have weaken {β : ℝ} (h : TollCut n u β p z (D*t)) : TollCut n u β p z (ε*L*t) := by
    obtain ⟨y,hy,oy,c,hc,hyc,hm⟩ := h
    exact ⟨y,hy,oy,c,hc,hyc,hm.trans hdt⟩
  refine ⟨z,weaken (he p hp₁ z hz hs),weaken (hf p hp₂ z hz hs),?_⟩
  intro x j hx ox
  apply hs (by simp; positivity) (by norm_num) (.inl ox) (hx.left.trans_le (sub_nonneg.mpr hn'))
  rw [hx.right,show d+B = u*n from sub_add_cancel _ _,Nat.cast_add,mul_add]
  exact le_add_of_nonneg_right (by positivity)

end OracleCount.GridCone
