module
public import GridCounts.MixDensity
public import GridCounts.MixComparison
public import GridCounts.LongExample
import Mathlib.Tactic

/-! # A mixed cover on the integer grid

For oracle/notes/ratio-one-general.md, §§2–3, Corollary 3. At δ = 1/2
the density 2/3 + x² admits a two-piece cover. The left half retains
one flat interval and the right half has at least one window.
-/

open MeasureTheory Set Real Filter
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

theorem quadratic_cover {ζ R : ℝ} (hz : 0 < ζ) (hz' : 12*ζ ≤ 1) (hR : 0 < R) :
    ∀ᶠ n in atTop, ∃ d : ℝ, 2*R/cubeTime n ≤ d ∧ d ≤ 2*R/cubeTime n+1/visitGrid n ∧
      ∃ k m p, 0 < k ∧ p = 1 ∧
        ∃ v : GuardedCover n k m p (cubeTime n) (visitGrid n) 0 (1/2) ζ R quadraticDensity,
          v.Tiled 2 d := by
  have h : SampleRegime cubeTime visitGrid := integer_sample_regime
  filter_upwards [sample_steep_tiles quadratic_smooth h (δ := 1/2) (by norm_num) hz hR,
    h.root,h.long_width hz,h.margin hz (flatLength (1/2))] with n hw ht hg hm
  obtain ⟨d,hl,hu,hd,hs⟩ := hw
  obtain ⟨w⟩ := hs 0 _ _ (by norm_num) le_rfl quadratic_steep
  have hg' := hg.2.1.trans hg.2.2.1
  obtain ⟨i,_⟩ := mem_iUnion.mp (w.cover (show (3:ℝ)/4 ∈ _ from ⟨by linarith,by linarith⟩))
  obtain ⟨x,hxm,_,hxp⟩ := CoverBlock.of_flat (n := n) (G := visitGrid n) (a := 0)
    (R := R) (d := d) le_rfl (by norm_num) (by norm_num) hz ht hm quadratic_flat
  obtain ⟨y,hym,hyk,hyp⟩ := CoverBlock.of_steep (by norm_num) le_rfl (by norm_num)
    hz hg' hd w
  let u := CoverBlock.append (by norm_num) (by norm_num) x y
  refine ⟨d,hl,hu,u.k,u.m,u.p,?_,?_,u.finish hR,u.tiled hR ht ?_⟩
  · change 0 < x.k + y.k
    have := i.isLt
    omega
  · change x.p + y.p = 1
    rw [hxp (by linarith),hyp]
  · change x.m + y.m = 2*2
    omega

theorem quadratic_windows {M : ℝ} (hM : 0 ≤ M) :
    ∃ K F : ℝ, 0 ≤ K ∧ 0 ≤ F ∧ ∀ {ζ : ℝ}, 0 < ζ → 12*ζ ≤ 1 →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ ζ/2 ∧ ∀ {R η : ℝ}, 0 < R → 0 < η →
        ∀ᶠ n in atTop,
          (∀ (z : Fin n → ℝ) (q : ℝ → ℝ), ∃ x j, x 0 = 0 ∧ x j = 1 ∧
            BestPath (latticeSites 0 (1/visitGrid n)) (windowFee z (cubeTime n) (visitGrid n) q 0) x j) ∧
          ∃ k m p, 0 < k ∧ p = 1 ∧
            ∃ v : GuardedCover n k m p (cubeTime n) (visitGrid n) 0 (1/2) ζ R quadraticDensity,
              v.Comparison M ρ η ((K/R + K*ζ + F*(1/2:ℝ)^((8:ℝ)/15)) *
                (cubeTime n*(visitGrid n/cubeTime n)^((1:ℝ)/5))) := by
  have h : SampleRegime cubeTime visitGrid := integer_sample_regime
  obtain ⟨F,hF,he⟩ := sample_guarded_rate quadratic_smooth quadratic_positive
    h integer_sample_small hM (fun _ => 2)
  obtain ⟨K,hK,hk⟩ := he (δ := 1/2) (by norm_num) (by norm_num)
  refine ⟨K,F,hK,hF,?_⟩
  intro ζ hz hz'
  obtain ⟨ρ,hρ,hρζ,hb⟩ := hk hz
  refine ⟨ρ,hρ,hρζ,?_⟩
  intro R η hR hη
  filter_upwards [quadratic_cover hz hz' hR,hb hη,h.size] with n hv hn hg
  obtain ⟨d,_,_,k,m,p,hkw,hp,v,ht⟩ := hv
  obtain ⟨bad,hm,hprob,herr⟩ := hn 0
  exact ⟨fun _ _ => integer_grid_fit (G := ⌊cubeTime n ^ 2⌋₊) hg _,
    k,m,p,hkw,hp,v,bad,hm,hprob,herr v ht.charge⟩

end OracleCount.GridCone
