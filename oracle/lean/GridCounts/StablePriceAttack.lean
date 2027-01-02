module
public import GridCounts.StablePriceAttackScale
import Mathlib.Tactic

/-! # Endpoint agreement at the fifth root of the mesh

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The tolerance is a fixed multiple of the mesh. At a width increase
of order 1/t, the rival must use a knot within ε/t² of the endpoint,
with at most ε√t exceptions. No surrounding returns are assumed.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc Ioo)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

def priceIsolated (S : Set ℝ) (r D γ b : ℝ) (w : Path × Path) (x : ℕ → ℝ) (j : ℕ) :=
  (range j).filter fun i => i+2 ≤ j ∧ b ≤ x (i+1)-x i ∧
    x (i+1)-x i + 3*D/4 ≤ x (i+2)-x (i+1) ∧ D ≤ x (i+2)-x (i+1) ∧
    ∃ y m, turnNear S 0 r γ (linePath w) y m ∧
      ∀ k ≤ m, y k ∉ Ioo (x (i+1)-b) (x (i+1)+b)

theorem priceIsolated.subset {S : Set ℝ} {r D γ b h L : ℝ} {w : Path × Path}
    {x : ℕ → ℝ} {j : ℕ} (hh : 3*h ≤ b) (hL : L ≤ b) :
    priceIsolated S r D γ b w x j ⊆ priceUnmatched S r D γ h L w x j := by
  intro i hi
  obtain ⟨hr,hj,h₁,h₂,h₃,y,m,hy,hc⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hr,hj,hh.trans h₁,h₂,h₃,y,m,hy,?_⟩
  intro k hk ha
  exact hc k hk ⟨(sub_le_sub_left hh _).trans_lt ha.1,ha.2.trans_le (add_le_add le_rfl hL)⟩

private theorem price_attack_depth {K ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, 3 ≤ (2:ℕ)^d ∧ 2 ≤ ε*(2:ℝ)^d ∧ 6144*K ≤ ε*2^d ∧
      1024*(100*(((9*d:ℕ):ℝ)+1))^2 ≤ (2:ℝ)^d := by
  have h := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_ge_atTop (2:ℕ),h.eventually_ge_atTop (2/ε),
    h.eventually_ge_atTop (6144*K/ε),
    (tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1:ℝ) < 2)).eventually
      (ge_mem_nhds (by norm_num : (0:ℝ) < 1/(1024*1000^2)))] with d hd h₁ h₂ h₃
  refine ⟨le_trans (by decide : 3 ≤ (2:ℕ)^2) (Nat.pow_le_pow_right (by decide) hd),
    (div_le_iff₀' hε).mp h₁,(div_le_iff₀' hε).mp h₂,?_⟩
  have hd' : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have hm := pow_le_pow_left₀ (by positivity : 0 ≤ 100*(9*(d:ℝ)+1))
    (show 100*(9*(d:ℝ)+1) ≤ 1000*d by linarith only [hd']) 2
  push_cast
  linarith only [hm,(div_le_iff₀ (by positivity)).mp h₃]

theorem stable_price_isolated {R q : ℝ} (hR : 1 ≤ R) (hq : 0 < q) :
    ∃ δ > (0:ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k : ℕ, 0 < k →
      1 ≤ (k:ℝ)*u → (k:ℝ)*u ≤ R →
      let t := (1/u)^((1:ℝ)/5)
      ∃ E : Set (Path × Path), lineLaw.real E ≤ q ∧ ∀ w ∉ E,
        ∀ ⦃x : ℕ → ℝ⦄ ⦃j : ℕ⦄, turnNear (latticeSites 0 u) 0 (u*k) (δ*u) (linePath w) x j →
          ((priceIsolated (latticeSites 0 u) (u*k) (1/t) (δ*u) (ε/t^2) w x j).card:ℝ) ≤
            ε*√t := by
  obtain ⟨K,hK,a,ha,h⟩ := stable_price_unmatched_window hR hq
  let δ := min a (1/(2*2048^2))
  have hδ : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hδ,?_⟩
  intro ε he hε
  obtain ⟨d₀,hd₀⟩ := eventually_atTop.1 (price_attack_depth (K:=K) he)
  filter_upwards [h,stable_large_scale.eventually_ge_atTop ((2^11)^d₀),
    stable_large_scale.eventually_ge_atTop (1/a),self_mem_nhdsWithin]
    with u hw ht₁ ht₂ hu k hk hl hr
  change 0 < u at hu
  intro t
  have ht : 0 < t := by unfold t; positivity
  have h₀ : (1:ℝ) ≤ t := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2^11)).trans ht₁
  obtain ⟨d,hd,hd'⟩ := exists_nat_pow_near h₀ (by norm_num : (1:ℝ) < 2^11)
  have hdd : d₀ ≤ d := by
    by_contra! hlt
    exact hd'.not_ge ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2^11) hlt).trans ht₁)
  obtain ⟨hN,h₁,h₂,hJ⟩ := hd₀ d hdd
  let X := (2:ℝ)^d
  let m := ⌈t^2⌉₊
  let g : ℝ := m*u
  let h := X^9*g
  let L := X*h
  have hx : X^11 = ((2:ℝ)^11)^d := by unfold X; rw [← pow_mul,Nat.mul_comm,pow_mul]
  have hX : 3 ≤ X := by unfold X; exact_mod_cast hN
  have hX' : t ≤ 2048*X^11 := by rw [hx]; rw [pow_succ] at hd'; linarith only [hd']
  have hs : 2*2048^2*δ ≤ 1 := by
    exact (le_div_iff₀' (by norm_num : (0:ℝ) < 2*2048^2)).mp (min_le_right _ _)
  obtain ⟨hg,hD,hL,hLe,hgap,hcost,hramp,hb⟩ := price_attack_scale (by linarith only [hX] : 2 ≤ X)
    (hx.le.trans hd) hX' (jump_units hu (show t = _ from rfl)).1 hδ hs he hε h₁ hK h₂
    (show g = _ from rfl) (show h = _ from rfl) (show L = _ from rfl)
  have hA : 1/t ≤ a := (div_le_iff₀ ht).mpr ((div_le_iff₀' ha).mp ht₂)
  have hh : h = ((2^(9*d):ℕ):ℝ)*g := by
    unfold h X; push_cast; rw [← pow_mul,Nat.mul_comm]
  have hL' : L = ((2^d:ℕ):ℝ)*h := by unfold L X; push_cast; rfl
  have hJ' : L*2^(2*(9*d)) ≤ 1 := by
    rw [show 2*(9*d) = d*18 by ring,pow_mul]; exact hcost
  have hspace : 1024*(100*(((9*d:ℕ):ℝ)+1))^2*h ≤ L :=
    mul_le_mul_of_nonneg_right hJ (by unfold h X; positivity)
  obtain ⟨E,hE,he'⟩ := hw k hk hl hr hg (mul_pos hδ hu) (n:=2^(9*d)) (by positivity)
    (m:=m) rfl hh hN hL' hspace hD hL hgap hJ' hA
    (mul_le_mul_of_nonneg_right (min_le_left _ _) hu.le) hramp
  have hh' : 3*h ≤ ε/t^2 :=
    (mul_le_mul_of_nonneg_right hX (by unfold h X; positivity : 0 ≤ h)).trans hLe
  refine ⟨E,hE,?_⟩
  intro w hw x j hx'
  refine (Nat.cast_le.mpr (card_le_card (priceIsolated.subset hh' hLe))).trans
    ((he' w hw hx').trans ?_)
  push_cast
  rw [show (2:ℝ)^(9*d) = X^9 by unfold X; rw [← pow_mul,Nat.mul_comm]]
  exact hb

end OracleCount.GridCone
