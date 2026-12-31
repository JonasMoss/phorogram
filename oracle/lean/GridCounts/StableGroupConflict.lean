module
public import GridCounts.StableGroup
import Mathlib.Tactic

/-! # A pair of endpoints in the slide cell

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The first knot picks the test cell. The last is still in the extended
strip, and its outgoing width and slope determine the cost of the move.
-/

open Finset
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u r D h L γ η : ℝ} {v : ℕ → (ℝ → ℝ) → ℤ} {w : Path × Path}
  {x z : ℕ → ℝ} {j m i k : ℕ}

theorem group_position {S : Set ℝ} (hz : Route S 0 r z m) (hh : 0 < h)
    (hD : L ≤ D) (hik : i ≤ k) (hk : k+2 ≤ m) (hp : 3*h ≤ z (i+1)-z i)
    (hlong : D ≤ z (k+2)-z (k+1)) :
    let n := slideIndex h (z (i+1))
    n+2 = ⌊z (i+1)/h⌋₊ ∧ n*h+2*h ≤ z (i+1) ∧ z (i+1) < n*h+3*h ∧
      n ∈ slideInterior r h L := by
  intro n
  have h₀ : 2*h ≤ z (i+1) := by
    linarith only [hp,hh,(hz.site (show i ≤ m by omega)).2.1]
  have he : n+2 = ⌊z (i+1)/h⌋₊ := by
    refine Nat.sub_add_cancel ((Nat.le_floor ?_) : 2 ≤ ⌊z (i+1)/h⌋₊)
    exact (le_div_iff₀ hh).mpr (by simpa using h₀)
  have hl := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg
    (hz.site (show i+1 ≤ m by omega)).2.1 hh.le))
  have hr := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (z (i+1)/h))
  rw [← he] at hl hr
  push_cast at hl hr
  have hm := hz.mono.monotoneOn (show i+1 ≤ m by omega) (show k+1 ≤ m by omega)
    (show i+1 ≤ k+1 by omega)
  refine ⟨he,by linarith only [hl],by linarith only [hr],
    mem_filter.mpr ⟨mem_range.mpr ?_,?_⟩⟩
  · exact Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hh).mpr
      (by linarith only [hl,hh,(hz.site (show i+1 ≤ m by omega)).2.2])))
  · linarith only [hl,hh,hm,hD,hlong,(hz.site hk).2.2]

theorem group_conflict (hu : 0 < u)
    (hx : turnNear (latticeSites 0 u) 0 r γ (linePath w) x j)
    (hz : turnNear (latticeSites 0 u) 0 r η (linePath w) z m)
    (hh : 0 < h) (hL : 0 < L) (hD : L ≤ D) (hik : i ≤ k) (hk : k+2 ≤ m)
    (hp : 3*h ≤ z (i+1)-z i) (hq : z (k+1)-z (i+1) ≤ L/4)
    (hgap : z (i+1)-z i + 3*D/4 ≤ z (k+2)-z (k+1)) (hlong : D ≤ z (k+2)-z (k+1))
    (ha : groupAim D h L v w z i k) (hc : slideClear h L (z (i+1)) x j)
    (hγ : η+(z (k+1)-z (i+1))^3/12 ≤ γ) :
    let n := slideIndex h (z (i+1))
    pairConflict (latticeSites 0 u) r D γ (n*h) (n*h+L)
      (slideSites hu (n*h+2*h) (n*h+3*h+L/4)) (v n) w := by
  intro n
  obtain ⟨_,hl,hr,_⟩ := group_position hz.1 hh hD hik hk hp hlong
  have hm := hz.1.mono.monotoneOn (show i+1 ≤ m by omega) (show k+1 ≤ m by omega)
    (show i+1 ≤ k+1 by omega)
  refine pairConflict.of_routes (i := i) (k := k+1) (sampleSites_finite _ _ _ hu)
    (hL.trans_le hD) hz hx ⟨hx.1.left,hx.1.right,?_,hx.1.inc⟩ (by omega) hk
    ?_ ?_ ?_ hgap hlong ha.2 hγ
  · intro a h₁
    refine ⟨hx.1.mem a h₁,fun h₂ => hc a h₁ ?_⟩
    constructor <;> linarith only [hl,hr,hh,h₂.1,h₂.2]
  · exact mem_slideSites.mpr ⟨hz.1.mem _ (by omega),hl,by linarith only [hr,hL]⟩
  · exact mem_slideSites.mpr ⟨hz.1.mem _ (by omega),hl.trans hm,by linarith only [hr,hq]⟩
  · intro a h₁ h₂ h₃
    rcases h₂ with h₂|h₂
    · have ht := hz.1.mono.monotoneOn h₁ (show i ≤ m by omega) h₂
      linarith only [ht,hp,hr,h₃.1]
    · have ht := hz.1.mono.monotoneOn hk h₁ (show k+2 ≤ a by omega)
      linarith only [hl,hm,hD,hlong,ht,h₃.2,hh]

end OracleCount.GridCone
