module
public import GridCounts.StableCellPack
public import GridCounts.StableCellDense
public import GridCounts.StableCellNoise
import Mathlib.Tactic

/-! # Knots in one time interval with few visits

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Compare each occupied subinterval to the first occupied one. Their left endpoints must be close in height, so the visit count controls the number of subintervals.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {u a D r H s l b : ℝ} {W : ℝ → ℝ} {j n P C : ℕ}

theorem cellDense_count (h : ¬ cellDense a D H n P W) (V : Finset ℕ)
    (hn : ∀ i ∈ V, i < n) (hv : ∀ i ∈ V, ∀ k ∈ V, |W (a+i*D)-W (a+k*D)| ≤ H) :
    V.card ≤ P := by
  obtain hV|hV := V.eq_empty_or_nonempty
  · simp [hV]
  let m := V.min' hV
  have hm : m ∈ V := V.min'_mem hV
  have hmin (i) (hi : i ∈ V) : m ≤ i := V.min'_le i hi
  have hp : cellVisits (a+m*D) D H W (Finset.Icc 1 (n-1-m)) < P :=
    lt_of_not_ge fun e => h ⟨m,hn m hm,e⟩
  have hc : (V.erase m).card ≤ cellVisits (a+m*D) D H W (Finset.Icc 1 (n-1-m)) := by
    unfold cellVisits
    refine card_le_card_of_injOn (fun i => i-m) ?_ ?_
    · intro i hi
      obtain ⟨hd,hi'⟩ := mem_erase.mp hi
      have he := hmin i hi'
      have hlt := hn i hi'
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by dsimp; omega,by dsimp; omega⟩,?_⟩
      rw [Nat.cast_sub he,show a+m*D+((i:ℝ)-m)*D = a+i*D by ring]
      exact hv i hi' m hm
    intro i hi k hk he
    have h₁ := hmin i (mem_erase.mp hi).2
    have h₂ := hmin k (mem_erase.mp hk).2
    change i-m = k-m at he
    omega
  rw [card_erase_of_mem hm] at hc
  omega

theorem Route.cell_spread {x : ℕ → ℝ} (hx : Route (latticeSites 0 u) l b x j)
    (hD : 0 < D) (hs : 0 < s) (hC : D ≤ C*s)
    (ho : ¬ cellNoise u a D r n W) (hd : ¬ cellDense a D ((2*r+1)*√D) n P W)
    (I : Finset ℕ) (hi : ∀ i ∈ I, i < j ∧ s ≤ x (i+1)-x i ∧
      a ≤ x (i+1) ∧ x (i+1) < a+n*D)
    (hv : ∀ i ∈ I, ∀ k ∈ I, |W (x (i+1))-W (x (k+1))| ≤ √D) :
    I.card ≤ C*P := by
  let f (i : ℕ) := ⌊(x (i+1)-a)/D⌋₊
  have h (i) (hmem : i ∈ I) : i < j ∧ s ≤ x (i+1)-x i ∧
      a+f i*D ≤ x (i+1) ∧ x (i+1) < a+f i*D+D :=
    ⟨(hi i hmem).1,(hi i hmem).2.1,cell_floor hD (hi i hmem).2.2.1⟩
  have hn (i) (hmem : i ∈ I) : f i < n := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    apply lt_of_mul_lt_mul_right _ hD.le
    linarith only [(h i hmem).2.2.1,(hi i hmem).2.2.2]
  have hh (i) (hmem : i ∈ I) : |W (x (i+1))-W (a+f i*D)| < r*√D :=
    lt_of_not_ge fun e => ho ⟨f i,hn i hmem,x (i+1),⟨hx.mem _ (h i hmem).1,
      (h i hmem).2.2.1,(h i hmem).2.2.2.le⟩,e⟩
  refine (hx.pack_cells hs hC I f (fun k => a+k*D) h).trans
    (Nat.mul_le_mul_left _ (cellDense_count hd _ ?_ ?_))
  · intro i ht
    obtain ⟨v,hv',rfl⟩ := mem_image.mp ht
    exact hn v hv'
  intro i hi' k hk'
  obtain ⟨v,hv',rfl⟩ := mem_image.mp hi'
  obtain ⟨w,hw',rfl⟩ := mem_image.mp hk'
  have h₁ := abs_lt.mp (hh v hv')
  have h₂ := abs_lt.mp (hh w hw')
  have h₃ := abs_le.mp (hv v hv' w hw')
  apply abs_le.mpr
  constructor <;> linarith only [h₁,h₂,h₃]

end OracleCount.GridCone
