module
public import GridCounts.JumpWindowNear
import Mathlib.Tactic

/-! # A single positive chance of zero-price stability

For oracle/notes/ratio-one-general.md §1, hypothesis (J).
On a window of m blocks of k edges each, L = mku is the natural
length. The weak condition lets k depend on the mesh and only asks
for a positive chance of stability, independent of m and u.
-/

open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

/-- For each tolerance, on arbitrarily many blocks, find one long enough
window on every fine mesh with at least q chance of count stability.
The allowed excess cost per unit length is δu. -/
def StableWindow : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q > (0:ℝ), ∃ᶠ m : ℕ in atTop, ∃ δ > (0:ℝ),
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∃ k : ℕ, (m:ℝ) ≤ (k:ℝ)*u ∧
      let L := ((m*k:ℕ):ℝ)*u
      lineLaw.real (nearGap (m*k) u (δ*L*u) (ε*L*(1/u)^((1:ℝ)/5))) ≤ 1-q

/-- Under (J) the probability can be made uniformly small over *all*
sufficiently long windows on all sufficiently fine meshes. -/
theorem NoJump.near_uniform (hj : NoJump) {ε q : ℝ} (hε : 0 < ε) (hq : 0 < q) :
    ∃ L₀ > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, L₀ ≤ (k:ℝ)*u →
      let L := (k:ℝ)*u
      lineLaw.real (nearGap k u (δ*L*u) (ε*L*(1/u)^((1:ℝ)/5))) ≤ q := by
  obtain ⟨B,hB,hmean⟩ := lineBinsGap_mean
  let a := min q (ε/2)
  have ha : 0 < a := lt_min hq (half_pos hε)
  have had : a ≤ ε/2 := min_le_right _ _
  obtain ⟨h,hgap,hh⟩ := ((hj (a^2/2) (by positivity)).and (Ioo_mem_nhdsGT one_pos)).exists
  have hh0 : 0 < h := hh.1
  have hc : Tendsto (fun u : ℝ => u^3) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using ((show Tendsto (fun u : ℝ => u) (𝓝 0) (𝓝 0) from tendsto_id).pow 3).mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact pow_pos hu _
  refine ⟨B/(a^2/2),by positivity,h*ε/4,by positivity,?_⟩
  filter_upwards [hc.eventually hgap,hmean,self_mem_nhdsWithin] with u hgap hm hu k hk
  change 0 < u at hu
  have hL : 0 < (k:ℝ)*u := lt_of_lt_of_le (by positivity) hk
  have hk0 : 0 < k := Nat.cast_pos.mp (pos_of_mul_pos_left hL hu.le)
  have ht : 0 < (1/u)^((1:ℝ)/5) := by positivity
  have he := (abs_le.mp (hm h (by rw [abs_of_pos hh0]; exact hh.2.le) k hk0)).2
  have hb := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hk) ht.le
  have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgap hL.le) ht.le
  have hp := lineBinsGap_markov hk0 hu hh0 hL ha (by linarith only [he,hb,hs])
  refine (measureReal_mono ?_).trans (hp.trans (min_le_left _ _))
  intro p hmem
  have h₁ := lineBinsGap_of_nearGap hk0 hu hh0 hmem
  rw [linePrice_window hu] at h₁
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ linePrice u h by unfold linePrice; positivity)
  rw [linePrice_window hu]
  linarith only [h₁,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left had hh0.le) hL.le) hu.le]

theorem NoJump.stableWindow (hj : NoJump) : StableWindow := by
  intro ε hε
  obtain ⟨B,_,δ,hδ,hm⟩ := hj.near_uniform hε (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨1/2,by norm_num,Eventually.frequently ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop B,
    eventually_ge_atTop (1:ℕ)] with m hmB hm1
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hm,self_mem_nhdsWithin] with u hu hpos
  change 0 < u at hpos
  let k := ⌈(m:ℝ)/u⌉₊
  have hk : (m:ℝ) ≤ (k:ℝ)*u := (div_le_iff₀ hpos).mp (Nat.le_ceil _)
  have hl : B ≤ ((m*k:ℕ):ℝ)*u := by
    rw [Nat.cast_mul,mul_assoc]
    exact (hmB.trans hk).trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hm1))
  exact ⟨k,hk,(hu _ hl).trans (by norm_num)⟩

end OracleCount.GridCone
