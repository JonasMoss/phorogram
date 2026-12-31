module
public import GridCounts.StableTollOverlapScale
public import GridCounts.StableTollSweepProb
import Mathlib.Tactic

/-! # Small loss at every wide overlap for most sliding windows

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The assigned knot length may depend on the mesh. The price can depend on
that length, but the number of price levels is fixed in advance.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u h s t D M α ε δ η B C q c R V : ℝ} {K k : ℕ}

theorem stable_toll_overlap_many {σ : ℝ} (hσ : 0 < σ) (hR : 1 ≤ R) (hε : 0 < ε) (hα : 0 < α) (hc : 0 < c) (hq : 0 < q) :
    ∃ η > (0:ℝ), ∃ n : ℕ, 0 < n ∧ ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let t := (1/u)^((1:ℝ)/5)
      ∀ K : ℕ, 4 ≤ α*K → (K:ℝ)/t ≤ η →
      ∀ a : ℝ, 0 < a → a ≤ 1/8 → tollMany n σ fun f =>
      let h := a/2^f
      let S := latticeSites 0 u
      let v := linePrice u (2*h)
      let s := (K:ℝ)/t
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        Route S 0 (u*k) x j → BestPath S (fee (linePath p) id 0) x j →
        ∀ ⦃w : ℝ⦄, (w = -v ∨ w = v) →
          ((tollOverlapFails S (linePath p) x j K w (α*(h*s*u)) (c*s^2)).card:ℝ) ≤ ε*t := by
  have hq' : 0 < q/3 := by positivity
  obtain ⟨B,hB,hf⟩ := stable_wide_starts hR hq'
  obtain ⟨C,hC,hg⟩ := stable_ramp hR hq'
  let D := 4*B/ε
  have hD : 0 < D := by unfold D; positivity
  let M := max (max 4 (8*D^2)) (16*C*D^3/(ε*c))
  have hM : 0 < M := by unfold M; positivity
  let δ := min 1 (α*c/(16*4096^2*M))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨n,hn,hb⟩ := stable_toll_sweep_many hσ hR (by positivity : 0 < ε*δ/4) hq'
  refine ⟨min (1/D) (ε*c/(16*D^2)),by positivity,n,hn,?_⟩
  filter_upwards [hf,hg,hb,stable_large_scale.eventually_ge_atTop 1,self_mem_nhdsWithin]
    with u hf hg hb ht hu k hk hl hr t K hαK hs a ha ha'
  change 0 < u at hu
  change 1 ≤ t at ht
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have hK : 0 < K := Nat.cast_pos.mp (pos_of_mul_pos_right
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 4) hαK) hα.le)
  have hus : u ≤ (K:ℝ)/t := by
    apply (le_div_iff₀ ht').mpr
    calc
      _ ≤ u*t^5 := mul_le_mul_of_nonneg_left (le_self_pow₀ ht (by decide)) hu.le
      _ = 1 := (jump_units hu (show t = _ from rfl)).1
      _ ≤ K := by exact_mod_cast hK
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hs
  have hmany := hb k hk hr K hK a ha ha'
  refine hmany.mono ?_
  intro f hf'' h S v s
  have hh : 0 < h := by unfold h; positivity
  have hh' : h ≤ 1 := (div_le_self ha.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans
    (by linarith only [ha'])
  have hs' : 0 < s := hu.trans_le hus
  let d := (D*s)^2
  let γ := δ*(h*s*u)
  let H := √(M*γ*s^2)
  have hγ : 0 < γ := by unfold γ; positivity
  have hd : 0 < d := by unfold d; positivity
  have hscale := toll_overlap_scale (c:=c) (α:=α) hD
    ((le_max_left ..).trans (le_max_left _ _) : (4:ℝ) ≤ M)
    ((le_max_right ..).trans (le_max_left ..)) hδ (min_le_left ..) (min_le_right ..)
    hu hus h₁ hh hh'
  obtain ⟨hd',hH,h₃,h₄⟩ := hscale
  have hlen : (⌊u*k/d⌋₊:ℝ)*d ≤ u*k := (le_div_iff₀ hd).mp (Nat.floor_le (by positivity))
  obtain ⟨E,hE,he⟩ := hf k hk hl hr d hd hd'
  obtain ⟨F,hF,hf₁⟩ := hg k hk hl hr hd hd' hlen hγ hH h₃
  obtain ⟨G,hG,hg₁⟩ := hf''
  refine ⟨E ∪ (F ∪ G),(measureReal_union_le _ _).trans
    ((add_le_add hE ((measureReal_union_le _ _).trans (add_le_add hF hG))).trans_eq (by ring)),?_⟩
  intro p hp x j hx ox w hw
  obtain ⟨hpE,hp'⟩ := not_or.mp hp
  obtain ⟨hpF,hpG⟩ := not_or.mp hp'
  have hm := sampleSites_finite 0 0 (u*k) hu
  have hnear : turnNear S 0 (u*k) (1/4) (linePath p) x j :=
    ⟨hx,(hx.optimum_cost hm ox).trans_le (le_add_of_nonneg_right (by norm_num))⟩
  have hv : w ≤ α*(h*s*u)/2 := by
    have hv' : 0 < v := by unfold v linePrice; positivity
    have hvw : w ≤ v := hw.elim (fun h => h.trans_le (neg_le_self hv'.le)) Eq.le
    refine hvw.trans ?_
    apply le_of_mul_le_mul_right _ ht'
    have heq : v*t = (2*h)*u := by simpa [v,t] using linePrice_window hu (2*h) 1 1
    rw [heq,show α*(h*s*u)/2*t = α*K*(h*u)/2 by unfold s; field_simp]
    linarith only [mul_le_mul_of_nonneg_right hαK (show 0 ≤ h*u by positivity)]
  have hcount := hx.toll_overlap_count hm ox hK hd (by positivity : 0 < c*s^2)
    hγ (by positivity : 0 < α*(h*s*u)) hv h₄
  have hcard : ((rampOff S (u*k) γ H d (linePath p)).card:ℝ) ≤ C*γ*√d/H^2+1 := by
    have he := card_union_le (rampCells S (u*k) γ H d ⌊u*k/d⌋₊ (linePath p)) {⌊u*k/d⌋₊}
    rw [card_singleton] at he
    refine (Nat.cast_le.mpr he).trans ?_
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add (hf₁ p hpF) le_rfl
  refine hcount.trans ((add_le_add (add_le_add (he p hpE K hK hnear)
    (mul_le_mul_of_nonneg_right hcard (by positivity)))
    (div_le_div_of_nonneg_right (hg₁ p hpG hx ox hw) hγ.le)).trans ?_)
  exact toll_overlap_budget hD hM hc hε hδ le_rfl (le_max_right ..) hu ht' hK rfl h₂ hh

theorem stable_toll_overlap (hR : 1 ≤ R) (hε : 0 < ε) (hα : 0 < α) (hc : 0 < c) (hq : 0 < q) :
    ∃ η > (0:ℝ), ∃ n : ℕ, 0 < n ∧ ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let t := (1/u)^((1:ℝ)/5)
      ∀ K : ℕ, 4 ≤ α*K → (K:ℝ)/t ≤ η →
      ∀ a : ℝ, 0 < a → a ≤ 1/8 → ∃ f < n,
      let h := a/2^f
      let S := latticeSites 0 u
      let v := linePrice u (2*h)
      let s := (K:ℝ)/t
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E, ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄,
        Route S 0 (u*k) x j → BestPath S (fee (linePath p) id 0) x j →
        ∀ ⦃w : ℝ⦄, (w = -v ∨ w = v) →
          ((tollOverlapFails S (linePath p) x j K w (α*(h*s*u)) (c*s^2)).card:ℝ) ≤ ε*t := by
  obtain ⟨η,hη,n,hn,hh⟩ := stable_toll_overlap_many one_pos hR hε hα hc hq
  refine ⟨η,hη,n,hn,?_⟩
  filter_upwards [hh] with u hu k hk hl hr t K hK hs a ha ha'
  exact (hu k hk hl hr K hK hs a ha ha').exists_lt

end OracleCount.GridCone
