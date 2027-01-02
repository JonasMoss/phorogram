module
public import GridCounts.StableCellRunCount
public import GridCounts.StableCellScale
public import GridCounts.StableCellSlope
public import GridCounts.StableCellSize
public import GridCounts.StableDeleteRare
import Mathlib.Tactic

/-! # Locating long bins in near-optimal routes

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Choose a long-bin scale B before taking the mesh to zero. Apart from a small fraction of starting knots, each run of √B times a polynomial in log B bins contains one longer than B times the basic width.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

private theorem cell_loss {t K ε : ℝ} {J C n : ℕ}
    (ht : 0 < t) (hn : 0 < n) (h : 5*(C:ℝ)*n*K ≤ ε*2^J*√n) :
    (C:ℝ)*n*(5*K/(2^J*√(n*(1/t^2)))) ≤ ε*t := by
  rw [sqrt_mul (Nat.cast_nonneg _),sqrt_div zero_le_one,sqrt_one,sqrt_sq ht.le,
    ← mul_div_assoc,div_le_iff₀ (by positivity)]
  convert h using 1 <;> field_simp

theorem stable_long {R ε q : ℝ} (hR : 1 ≤ R) (hε : 0 < ε) (hq : 0 < q) :
    ∃ δ > (0:ℝ), ∀ᶠ d : ℕ in atTop, ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ,
      0 < k → 1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
        let t := (1/u)^((1:ℝ)/5)
        let L := (k:ℝ)*u
        ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ p ∉ E,
          ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k)
            (δ*L*u) (linePath p) x j →
            ((shortRuns (2^(2*d)/t^2) (2^d*(d+1)^4) x j).card:ℝ) ≤ ε*L*t := by
  let e := ε/20
  have he : 0 < e := by unfold e; positivity
  have hq' : 0 < q/3 := by positivity
  obtain ⟨a,ha,g,hg,hd⟩ := stable_delete hR he hq'
  obtain ⟨c,hc,g',hg',hs⟩ := stable_cell_slope hR hq'
  obtain ⟨K,hK,ha'⟩ := stable_cell_bad hR hq'
  obtain ⟨C,hC⟩ := exists_nat_gt (1/a^2)
  have hC' : 0 < (C:ℝ) := (by positivity : 0 < 1/a^2).trans hC
  let δ := min g g'
  have hδ : 0 < δ := lt_min hg hg'
  have hR' := zero_lt_one.trans_le hR
  refine ⟨δ,hδ,?_⟩
  filter_upwards [cell_size hC' hK he] with d hsize
  let J := 4*d
  let m := 3*(2*J+2)
  let B : ℕ := 2^(2*d)
  let n := m*65537*B
  have hn : 0 < n := by unfold n m B; positivity
  obtain ⟨hn',herr,hM⟩ := hsize
  obtain ⟨r,hr,z,hz,P,hP,hP',hr',hz',hp⟩ := cell_scale (J := J) hn hn'
  have hMP : 4*C*P ≤ 2^d*(d+1)^4 := by
    have hh := (mul_le_mul_of_nonneg_left hP' (by positivity : 0 ≤ 4*(C:ℝ))).trans hM
    exact_mod_cast hh
  filter_upwards [hd,hs,ha',self_mem_nhdsWithin,
    stable_large_scale.eventually_ge_atTop (1/e),stable_large_scale.eventually_ge_atTop (c*n),
    stable_large_scale.eventually_ge_atTop ((n:ℝ)*2^(2*J)),stable_large_scale.eventually_ge_atTop 1,
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds
      (by positivity : (0:ℝ) < (1/4)/(δ*R)))] with u hd hs ha' hu ht ht₁ ht₂ ht₃ hu' k hk hl hL
  change 0 < u at hu
  intro t L
  have ht' : 0 < t := by unfold t; positivity
  have hD : 0 < 1/t^2 := by positivity
  have hL' : 0 < L := zero_lt_one.trans_le hl
  have hscale : (n:ℝ)*(1/t^2)*2^(2*J) ≤ 1 := by
    have h₁ : (n:ℝ)*2^(2*J) ≤ t^2 := ht₂.trans (le_self_pow₀ ht₃ (by norm_num))
    field_simp
    linarith only [h₁]
  have hlength : (n:ℝ)*(1/t^2) = m*(65537*(2^(2*d)/t^2)) := by
    unfold n B
    push_cast
    ring
  have hsl : c*(n*(1/t^2)) ≤ √(1/t^2) := by
    rw [sqrt_div zero_le_one,sqrt_one,sqrt_sq ht'.le]
    field_simp
    exact ht₁

  obtain ⟨E,hE,h₁⟩ := hd k hk hl hL
  obtain ⟨F,hF,h₂⟩ := hs k hk hl hL
  obtain ⟨G,hG,h₃⟩ := ha' k hk hl hL hD hr (by positivity) hz hn hlength hscale
    (le_refl m) hr' hz' hp
  refine ⟨(E ∪ F) ∪ G,(measureReal_union_le _ _).trans ((add_le_add
    ((measureReal_union_le _ _).trans (add_le_add hE hF)) hG).trans_eq (by ring)),?_⟩
  intro p h x j hx
  simp only [Set.mem_union,not_or] at h
  have hle {v : ℝ} (hv : δ ≤ v) : δ*L*u ≤ v*L*u := by gcongr
  have hnear : δ*L*u ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL hδ.le) hu.le).trans ?_
    exact (le_div_iff₀' (by positivity)).mp hu'
  have hdel := h₁ p h.1.1 (hx.mono (hle (min_le_left _ _)))
  have hsl' := h₂ p h.1.2 (hx.mono (hle (min_le_right _ _)))
  have hbad := h₃ p h.2 (hx.mono hnear)
  have hw : 1/t^2 ≤ (C:ℝ)*(a^2/t^2) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((div_lt_iff₀ (by positivity)).mp hC).le (by positivity)
  have hb : 1/t^2 ≤ 2^(2*d)/t^2 :=
    div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)
  have hsum := (Nat.cast_le (α := ℝ)).mpr (hx.1.shortRuns_le (d := a/t^2)
    (r := r) hD hn (by positivity) hw hb hlength hc hsl hsl' (by positivity) hMP)
  push_cast at hsum
  have hcap := (mul_le_mul_of_nonneg_left hbad (by positivity : 0 ≤ (C:ℝ)*n)).trans
    (cell_loss ht' hn herr)
  have het : 1 ≤ e*t := (div_le_iff₀' he).mp ht
  have hel : e*t ≤ e*L*t := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right he.le hl) ht'.le
  have heq : ε*L*t = 20*(e*L*t) := by unfold e; ring
  linarith only [hdel,hsum,hcap,het,hel,heq]

end OracleCount.GridCone
