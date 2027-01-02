module
public import GridCounts.StableTollCells
import Mathlib.Tactic

/-! # Signed prefix counts at a forced cut

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Apply the same forced site to two horizon lengths. The optimal
prefix is unique at the prescribed price, and the unit envelope
bounds the count between the cut and the shorter horizon.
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

def TollCut (n : ℕ) (u β : ℝ) (p : Path × Path) (z e : ℝ) : Prop :=
  ∃ y, Route (latticeSites 0 u) 0 (u*(n+n:ℕ)) y (lineBins (n+n) u β p) ∧
    BestPath (latticeSites 0 u) (fee (linePath p) id (linePrice u β)) y (lineBins (n+n) u β p) ∧
    ∃ c ≤ lineBins (n+n) u β p, y c = z ∧ |(c:ℝ) - lineBins n u β p| ≤ e

theorem stable_toll_cut {B : ℕ} (hB : 0 < B) (hq : 0 < q) :
    ∃ D > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ β : ℝ, |β| ≤ 1 →
      ∀ n : ℕ, (B:ℝ) ≤ u*n →
      let d := u*n - B
      let t := (1/u)^((1:ℝ)/5)
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
        ∀ z ∈ Icc d (d+B), forcesSite (linePath p) 0 u d B z → TollCut n u β p z (D*t) := by
  obtain ⟨D,hD,hd⟩ := stable_toll_cells hB hq
  obtain ⟨v,hv,hv'⟩ := lattice_prices 1
  refine ⟨D,hD,?_⟩
  filter_upwards [hd,eventually_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hv)]
    with u hd hu hv β hβ n hn d t
  change 0 < u at hu
  have hn' : 0 < n := Nat.cast_pos.mp (pos_of_mul_pos_right ((Nat.cast_pos.mpr hB).trans_le hn) hu.le)
  have hfee := hv' hu (le_of_lt hv) hβ
  have he : d+B = u*n := sub_add_cancel _ _
  obtain ⟨E,hE,hc⟩ := hd β hβ d
  let S := latticeSites 0 u
  let F := fun p => fee (linePath p) id (linePrice u β)
  let Z := {p | ¬ uniqueFirst S (F p)}
  have hz : lineLaw.real Z = 0 := by
    have hs : S.Countable := Set.countable_range _
    rw [measureReal_def,show lineLaw Z = 0 from ae_iff.mp (uniqueFirst_ae hs (linePrice u β)),
      ENNReal.toReal_zero]
  refine ⟨E ∪ Z,(measureReal_union_le _ _).trans (by rwa [hz,add_zero]),?_⟩
  intro p hp z hZ hf
  have huniq : uniqueFirst S (F p) := @of_not_not (uniqueFirst S (F p)) (not_or.mp hp).2
  obtain ⟨x,hx₀,hx₁,ox⟩ := lineBins_attained hn' hu β p
  obtain ⟨y,hy₀,hy₁,oy⟩ := lineBins_attained (Nat.add_pos_left hn' n) hu β p
  obtain ⟨i,_,hi,hxi⟩ := hf hfee.1 hfee.2 (.inl ox)
    (hx₀.trans_le (sub_nonneg.mpr hn)) (he.trans hx₁.symm).le
  obtain ⟨c,_,hc',hyc⟩ := hf hfee.1 hfee.2 (.inl oy)
    (hy₀.trans_le (sub_nonneg.mpr hn)) (by rw [he,hy₁,Nat.cast_add,mul_add]; exact le_add_of_nonneg_right (by positivity))
  have ox' : BestPath S (F p) x i := by simpa using ox.restrict (Nat.zero_le i) hi.le
  have oy' : BestPath S (F p) y c := by simpa using oy.restrict (Nat.zero_le c) hc'.le
  have hi' := (huniq.route_eq (oy'.route hy₀ hyc) (ox'.route hx₀ hxi) oy' ox').1
  refine ⟨y,oy.route hy₀ hy₁,oy,c,hc'.le,hyc,?_⟩
  have os := ox.restrict hi.le le_rfl
  have hs := hc p (fun h => hp (.inl h))
    (os.route hxi (by simp [Nat.add_sub_of_le hi.le,hx₁] : x (i+(lineBins n u β p-i)) = u*n))
    os hZ.1 he.ge
  rw [hi',abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi.le)),← Nat.cast_sub hi.le]
  exact hs

end OracleCount.GridCone
