module
public import GridCounts.StableTollGain
import Mathlib.Tactic

/-! # Prefix stability on a growing number of knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
At every site outside the exceptional set, every near-minimum prefix
to any of the next K zero-price knots is forced to visit the site.
K can grow inversely with the absolute normalized price.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r a b z e f s R σ γ v d c : ℝ} {W V : ℝ → ℝ}
    {x y : ℕ → ℝ} {i j m n : ℕ}

/-- Every prefix up to K successors ahead is tested. Index i denotes
the knot x (i+1), with predecessor x i. -/
def tollWindow (S : Set ℝ) (l v γ : ℝ) (K : ℕ) (W : ℝ → ℝ)
    (x : ℕ → ℝ) (j : ℕ) (I : Finset ℕ) : Prop :=
  ∀ i ∉ I, ∀ b : ℕ, i+2 ≤ b → b ≤ j → b ≤ i+1+K →
    ¬ visitAvoid S l (x b) (x (i+1)) v γ W

theorem Route.toll_window {K : ℕ} {I : Finset ℕ}
    (hx : Route S l r x j) (hK : 0 < K)
    (h : tollRuleTest S l v γ (tollHorizon K) W x j I) :
    ∃ J : Finset ℕ, (J.card:ℝ) ≤ I.card + (tollLarge (tollGain S l x (fee W id v)) j K γ).card ∧
      tollWindow S l v γ K W x j J := by
  let A := tollLarge (tollGain S l x (fee W id v)) j K γ
  refine ⟨I ∪ A,by exact_mod_cast card_union_le I A,?_⟩
  intro i hi b hb hj hk
  obtain ⟨hi,hi'⟩ := not_or.mp (mt mem_union.mpr hi)
  have hbk := le_min hk hj
  apply h i hi (min (i+1+K) j) (hb.trans hbk) (min_le_right ..)
    (hx.toll_horizon (hb.trans hj) hK) _ b hb hbk
  exact le_of_not_gt fun hh => hi' (mem_filter.mpr ⟨mem_range.mpr (by omega),hh⟩)

theorem stable_toll_window {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ a > (0:ℝ), ∃ g > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      ∀ K : ℕ, 0 < K → ∀ β : ℝ, ((K:ℝ)+1)*|β| ≤ a →
      let t := (1/u)^((1:ℝ)/5)
      let L := (k:ℝ)*u
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        Route (latticeSites 0 u) 0 (u*k) x j →
        BestPath (latticeSites 0 u) (fee (linePath p) id 0) x j →
        ∃ I : Finset ℕ, (I.card:ℝ) ≤ ε*L*t ∧
          tollWindow (latticeSites 0 u) 0 (linePrice u β) (g/t^6) K (linePath p) x j I := by
  obtain ⟨g,hg,h⟩ := stable_toll_rule hR (half_pos hε) (half_pos hq)
  obtain ⟨B,hB,hn⟩ := stable_negative_count hR (half_pos hq)
  refine ⟨min (1/2) (ε/2*g/B),lt_min (by norm_num) (by positivity),g,hg,?_⟩
  filter_upwards [h,hn,self_mem_nhdsWithin] with u h hn hu k hk hl hr K hK β hβ t L
  change 0 < u at hu
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨E,hE,he⟩ := h k hk hl hr (linePrice u β) (tollHorizon K)
  obtain ⟨F,hF,hf⟩ := hn k hk hr
  refine ⟨E ∪ F,(measureReal_union_le _ _).trans ((add_le_add hE hF).trans_eq (add_halves q)),?_⟩
  intro p hp x j hx ox
  obtain ⟨hp,hp'⟩ := not_or.mp hp
  obtain ⟨I,hI,hi⟩ := he p hp hx ox
  have hs := sampleSites_finite 0 0 (u*k) hu
  obtain ⟨J,hJ,hj⟩ := hx.toll_window hK hi
  obtain ⟨hb,hb'⟩ := le_min_iff.mp hβ
  have h₁ : |β| < 1 := lt_of_le_of_lt ((le_mul_of_one_le_left (abs_nonneg β)
    (show 1 ≤ (K:ℝ)+1 by simp)).trans hb) (by norm_num)
  have hz := hx.toll_gain_bound ox hu hk rfl h₁ (hf p hp')
  have hc := (hx.toll_large hs (fee (linePath p) id (linePrice u β)) K (g/t^6)).trans
    (mul_le_mul_of_nonneg_left hz (by positivity))
  have ha := (le_div_iff₀' hB).mp hb'
  have heq : t*(g/t^6) = g*u := by
    have h₅ := (jump_units hu (show t = _ from rfl)).1
    field_simp
    linear_combination -h₅
  refine ⟨J,hJ.trans ?_,hj⟩
  rw [show ε*L*t = ε/2*L*t+ε/2*L*t by ring]
  refine add_le_add hI (le_trans ?_ (show ε/2*t ≤ ε/2*L*t from
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hl) ht.le))
  apply le_of_mul_le_mul_right _ (show 0 < g/t^6 by positivity)
  rw [mul_assoc (ε/2) t,heq]
  refine hc.trans ?_
  linarith only [mul_le_mul_of_nonneg_right ha hu.le]

end OracleCount.GridCone
