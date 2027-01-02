module
public import GridCounts.ConeFirst
public import GridCounts.ConeExistence
import Mathlib.Tactic

/-! # Uniqueness on the Gaussian lattice at a fixed price

For oracle/notes/ratio-one-general.md, §3, Lemma 1. Compare two finite
optima one step at a time. On the line bracket each site by two common
knots and apply finite uniqueness between them.
-/

open Set MeasureTheory OracleCount.Penalised.Local
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

variable {S : Set ℝ} {F : ℝ → ℝ → ℝ} {x y : ℕ → ℝ} {n m : ℕ}

private theorem uniqueFirst.subset (h : uniqueFirst S F) (hx : BestPath S F x n)
    (hy : BestPath S F y m) (h0 : x 0 = y 0) (he : x n = y m) :
    x '' Iic n ⊆ y '' Iic m := by
  have eq (i : ℕ) (hi : i ≤ n) : i ≤ m ∧ x i = y i := by
    induction i with
    | zero => exact ⟨Nat.zero_le _,h0⟩
    | succ i ih =>
      obtain ⟨him,hxy⟩ := ih (by omega)
      have him' : i < m := lt_of_le_of_ne him (by
        rintro rfl
        exact (hx.mono hi le_rfl).ne (hxy.trans he.symm))
      refine ⟨him',?_⟩
      exact h (hx.restrict (show i ≤ n by omega) le_rfl) (hy.restrict him le_rfl)
        (by omega) (by omega) hxy (by
          simpa only [Nat.add_sub_of_le him, Nat.add_sub_of_le (show i ≤ n by omega)] using he)
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨i,(eq i hi).1,(eq i hi).2.symm⟩

theorem uniqueFirst.knots (h : uniqueFirst S F) (hx : BestPath S F x n)
    (hy : BestPath S F y m) (h0 : x 0 = y 0) (he : x n = y m) :
    x '' Iic n = y '' Iic m :=
  Subset.antisymm (h.subset hx hy h0 he) (h.subset hy hx h0.symm he.symm)

variable {Y : ℝ → ℝ} {a u price : ℝ}

theorem manySites.unique (h : manySites Y a u)
    (hf : uniqueFirst (latticeSites a u) (fee Y id price))
    (hl : -(u/10^13) ≤ price) (hp : price ≤ 1/10^26) {K J : Set ℝ}
    (hk : optimalLine (latticeSites a u) (fee Y id price) K)
    (hj : optimalLine (latticeSites a u) (fee Y id price) J) : K = J := by
  ext z
  obtain ⟨m,hm⟩ := exists_nat_gt |z|
  obtain ⟨d,hd,⟨r,_,hr,hR⟩,l,_,hl',hL⟩ := h m
  have hpos : 0 < d := by linarith
  have hzl : l < z := by linarith [hl'.2,(abs_lt.mp hm).1]
  have hzr : z < r := (abs_lt.mp hm).2.trans_le hr.1
  obtain ⟨x,n,hx0,hxn,hx,ex⟩ := hk.2.2 l (hL.mem_line hpos hl hp hk)
    r (hR.mem_line hpos hl hp hk) (hzl.trans hzr)
  obtain ⟨y,k,hy0,hyk,hy,ey⟩ := hj.2.2 l (hL.mem_line hpos hl hp hj)
    r (hR.mem_line hpos hl hp hj) (hzl.trans hzr)
  have he := ex.trans ((hf.knots hx hy (hx0.trans hy0.symm) (hxn.trans hyk.symm)).trans ey.symm)
  have hz : z ∈ Icc l r := ⟨hzl.le,hzr.le⟩
  simpa only [mem_inter_iff,hz,and_true] using Set.ext_iff.mp he z

/-- Fix the price before taking the full-measure event for uniqueness.
The mesh threshold works for every tilt in the bounded range. -/
theorem wiener_line_unique (β₀ : ℝ) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ ∀ a u β : ℝ, 0 < u → u ≤ u₀ → |β| ≤ β₀ →
      ∀ᵐ p ∂lineLaw, ∃! K, optimalLine (latticeSites a u)
        (fee (linePath p) id (β * (u^3) ^ ((2:ℝ)/5))) K := by
  obtain ⟨C,c,u₀,_,hc,hu₀,h⟩ := wiener_line_rate
  obtain ⟨v,hv,hp⟩ := lattice_prices β₀
  refine ⟨min u₀ v,lt_min hu₀ hv,?_⟩
  intro a u β hu hf hβ
  obtain ⟨hf,hv'⟩ := le_min_iff.mp hf
  obtain ⟨hl,hp'⟩ := hp hu hv' hβ
  have hm := manySites_ae (Y := linePath) (a := a) (u := u) hc
    (fun L d => h a u L d hu hf)
  have hs : (latticeSites a u).Countable := countable_range _
  filter_upwards [hm,uniqueFirst_ae hs (β * (u^3) ^ ((2:ℝ)/5))] with p hsites hfirst
  obtain ⟨K,hK⟩ := hsites.exists_optimal hu hl hp'
  exact ⟨K,hK,fun _ hJ => hsites.unique hfirst hl hp' hJ hK⟩

end OracleCount.GridCone
