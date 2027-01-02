module
public import GridCounts.StableRampPiece
public import GridCounts.StableReturnCount
public import GridCounts.StableReturnSplice
import Mathlib.Tactic

/-! # Anchoring the height difference at a return

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
A good starting knot controls every sufficiently short span containing it. Apply the ramp bound to the optimum and a path obtained by joining the rival at two returns.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local


variable {S : Set ℝ} {r γ H A Z D b s η : ℝ} {W : ℝ → ℝ}
  {x y z : ℕ → ℝ} {j m l o c f i M : ℕ}

theorem rampFit_at (hs : (S ∩ Icc 0 r).Finite)
    (hx : turnNear S 0 r γ W x j) (hy : Route S 0 r y m) (hz : turnNear S 0 r γ W z l)
    (hci : c ≤ i) (hi : i < f) (hf : f ≤ m) (hM : f-c ≤ M) (ho : o+(f-c) ≤ l)
    (he : ∀ n ≤ f-c, z (o+n) = y (c+n))
    (hb : 0 < b) (hD : 4*b ≤ D) (hH : 8*(A+4096*H) ≤ b*D) (hγ : 32*γ < b*D^2)
    (hZ : 0 < Z) (hw : i ∉ wideStarts Z M y m)
    (hg : i ∉ rampStarts (rampOff S r γ H Z W) Z y m)
    (ha : |W (y c) - rampHeight W x j (y c)| ≤ A) :
    rampFit W (A+4096*H) D b x j y m c f := by
  have him := hi.trans_le hf
  have hcf := hci.trans hi.le
  have hle : y f - y c ≤ Z := le_of_not_gt fun h => hw (mem_filter.mpr
    ⟨mem_range.mpr him,c,f,hcf,by omega,hi.le,hf,hM,h⟩)
  have h₁ := hy.mono.monotoneOn (hcf.trans hf) him.le hci
  have h₂ := hy.mono.monotoneOn him.le hf hi.le
  have h₃ := (hy.site (hcf.trans hf)).2
  have h₄ := (hy.site hf).2
  have h₅ := (hy.site him.le).2
  have ha' : |rampHeight W x j (y c) - rampHeight W z l (y c)| ≤ A := by
    have h : z o = y c := he 0 (by omega)
    rw [← h,hz.1.rampHeight_knot W (by omega : o ≤ l),h,abs_sub_comm]
    exact ha
  have hgood : ∀ a ∈ rampOff S r γ H Z W, y i < a*Z-Z ∨ ((a:ℝ)+2)*Z < y i := by
    intro a ha
    by_contra! h
    exact hg (mem_filter.mpr ⟨mem_range.mpr him,a,ha,h⟩)
  refine rampFit_of_piece hs hx hy hz hcf hf ho he hb hD hH hγ fun p hp => ?_
  have hp' : p ∈ Icc 0 r := ⟨h₃.1.trans hp.1,hp.2.trans h₄.2⟩
  have hpz : |p-y i| ≤ Z := abs_le.mpr (by constructor <;> linarith only [hp.1,hp.2,h₁,h₂,hle])
  have hcz : |y c-y i| ≤ Z := abs_le.mpr (by constructor <;> linarith only [hZ,h₁,h₂,hle])
  have hh := hx.ramp_adjacent hz hZ h₅.1 h₅.2 hgood hp' h₃ hpz hcz
  rw [add_comm A]
  have he' := abs_sub_le (rampHeight W x j p - rampHeight W z l p)
    (rampHeight W x j (y c) - rampHeight W z l (y c)) 0
  rw [sub_zero,sub_zero] at he'
  exact he'.trans (add_le_add hh ha')

theorem returnPair.rampFit {a v : ℕ} (hp : returnPair W A s x j y m a v c f)
    (hs : (S ∩ Icc 0 r).Finite) (hx : Route S 0 r x j)
    (ht : BestPath S (fee W id 0) x j) (hy : Route S 0 r y m)
    (hci : c ≤ i) (hi : i < f) (hM : f-c ≤ M)
    (hb : 0 < b) (hD : 4*b ≤ D) (hH : 8*(A+4096*H) ≤ b*D) (hγ : 32*γ < b*D^2)
    (hZ : 0 < Z) (hw : i ∉ wideStarts Z M y m)
    (hg : i ∉ rampStarts (rampOff S r γ H Z W) Z y m)
    (hs' : 0 < s) (hγ' : 0 ≤ γ) (hη : η+4*A^2/s ≤ γ)
    (he : (∑ t ∈ Ico c f, edgeExcess S 0 (fee W id 0) (y t) (y (t+1))) ≤ η) :
    rampFit W (A+4096*H) D b x j y m c f := by
  obtain ⟨hav,hv,hcf,hf,hl,hr⟩ := hp
  obtain ⟨z,hz,he',_,_⟩ := splice_returns hs hx ht hy hav hv hcf hf hs' hl hr he
  refine rampFit_at hs (hx.turnNear_of_best hs ht hγ') hy (hz.mono hη) hci hi hf hM
    (by omega : a+1+(f-c) ≤ _) he' hb hD hH hγ hZ hw hg ?_
  rw [hx.rampHeight_chord W (hav.trans_lt hv) (sub_nonneg.mp (hs'.le.trans hl.1))
    (sub_nonneg.mp (hs'.le.trans hl.2.1))]
  exact hl.2.2

end OracleCount.GridCone
