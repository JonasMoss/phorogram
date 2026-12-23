module

public import SampleMenu.Upper
public import SampleMenu.Block

/-! # The least loss of one menu for one sample

The blocks in A are good. `sample_upper` and `sample_lower` compare n times the least loss with the
sum of the numbers V over A. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.SampleMenu
open GeneralPilot SharpRisk GridGeneral
variable {f g : ℝ → ℝ} {n G N B : ℕ} {X : Fin n → ℝ} {p : ℕ → ℝ} {w ε : ℝ} {A : Finset ℕ}
  {m : ℕ → ℕ} {d V Φ χ χ' : ℕ → ℝ}

/-- What is known about the block J if it is good. -/
structure GoodBlock (f : ℝ → ℝ) (X : Fin n → ℝ) (p : ℕ → ℝ) (G N : ℕ) (ε : ℝ) (m : ℕ → ℕ)
    (d V Φ : ℕ → ℝ) (J : ℕ) : Prop where
  pos : 0 < m J
  le : firstAt p G ((J:ℝ)/N) + m J ≤ G
  left : (J:ℝ)/N ≤ p (firstAt p G ((J:ℝ)/N))
  right_le : p (firstAt p G ((J:ℝ)/N) + m J) ≤ (J:ℝ)/N + (m J+2) * d J
  le_right : (J:ℝ)/N + (m J-1) * d J ≤ p (firstAt p G ((J:ℝ)/N) + m J)
  upper : opt (meshCost f X (shiftMesh p (firstAt p G ((J:ℝ)/N)))) (m J) ≤ (1+3*ε) * V J + Φ J
  lower : V J + (1+3*ε) * winErr f X (shiftMesh p (firstAt p G ((J:ℝ)/N))) (m J) ≤
    (1+3*ε) * opt (meshCost f X (shiftMesh p (firstAt p G ((J:ℝ)/N)))) (m J) + Φ J

/-- The lengths of the window of a good block. -/
structure FitBlock (N : ℕ) (w : ℝ) (m : ℕ → ℕ) (d : ℕ → ℝ) (J : ℕ) : Prop where
  up : (m J+2) * d J ≤ 1/N - 2*w
  down : 1/N - 7*w ≤ (m J-1) * d J

/-- The total bound for the bins of the blocks outside A. -/
def crudeSum (g : ℝ → ℝ) (n N B : ℕ) (w : ℝ) (χ : ℕ → ℝ) (A : Finset ℕ) : ℝ :=
  ∑ J ∈ Finset.range N \ A, ∑ t ∈ Finset.range B,
    (χ (J*B+t) + winBias g n w (((J*B+t:ℕ):ℝ)/((N*B:ℕ):ℝ)))

theorem index_pt (hN : 0 < N) (hB : 0 < B) (J t : ℕ) :
    ((J*B+t:ℕ):ℝ)/((N*B:ℕ):ℝ) = (J:ℝ)/N + t*(1/((N*B:ℕ):ℝ)) := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hB' : (0:ℝ) < B := by exact_mod_cast hB
  push_cast; field_simp

section
variable (hf : Continuous f) (hp : Mesh p G) (hN : 0 < N) (hA : A ⊆ Finset.range N)
include hf hp hN hA

/-- **The upper bound for one sample.** -/
theorem sample_upper (hg : ∀ i < G, p (i+1) - p i ≤ w) (hw : 0 < w) (hB : 0 < B)
    (hv : 2*w ≤ 1/((N*B:ℕ):ℝ)) (hv' : 1/((N*B:ℕ):ℝ) ≤ 4*w)
    (hχ : ∀ i < N*B, BinBd f g n w ((i:ℝ)/((N*B:ℕ):ℝ)) (χ i) X)
    (hχ' : ∀ J ∈ A, BinBd f g n w (((J:ℝ)+1)/N - 7*w) (χ' J) X)
    (hgood : ∀ J ∈ A, GoodBlock f X p G N ε m d V Φ J) (hfit : ∀ J ∈ A, FitBlock N w m d J) :
    n * knotLoss f X (meshSet p G) ≤ (1+3*ε) * ∑ J ∈ A, V J + ∑ J ∈ A, Φ J +
      ∑ J ∈ A, (χ' J + winBias g n w (((J:ℝ)+1)/N - 7*w)) + crudeSum g n N B w χ A := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have hB' : (0:ℝ) < B := by exact_mod_cast hB
  refine (parts_le hf hp hN).trans ?_
  rw [← Finset.sum_sdiff hA, add_comm]
  refine add_le_add ?_ (Finset.sum_le_sum fun J hJ => ?_)
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun J hJ => ?_
    have hJN := Finset.mem_range.1 (hA hJ)
    have h1 := hgood J hJ
    have h2 := hfit J hJ
    have e : ((J:ℝ)+1)/N = (J:ℝ)/N + 1/N := add_div _ _ _
    have h3 : (J:ℝ)/N + 1/N ≤ 1 := by
      rw [← e]; exact (div_le_one hN').2 (by exact_mod_cast hJN)
    have h4 := fine_block (f := f) (g := g) (X := X) (m := m J) (χ := χ' J) hp hg hw
      (show 0 ≤ (J:ℝ)/N by positivity) (show 0 ≤ 1/(N:ℝ) by positivity) h3 h1.le
      (by linarith [h1.le_right, h2.down]) (by linarith [h1.right_le, h2.up])
      (by rw [← e]; exact hχ' J hJ)
    rw [e]
    linarith [h1.upper]
  · have hJN := Finset.mem_range.1 (Finset.mem_sdiff.1 hJ).1
    have e : ((J:ℝ)+1)/N = (J:ℝ)/N + 1/N := add_div _ _ _
    have h3 : (J:ℝ)/N + 1/N ≤ 1 := by
      rw [← e]; exact (div_le_one hN').2 (by exact_mod_cast hJN)
    have h4 := crude_block (f := f) (g := g) (X := X) (B := B) (χ := fun t => χ (J*B+t)) hp hg hw
      (show 0 ≤ (J:ℝ)/N by positivity) hv hv' (h := 1/N) (by push_cast; field_simp) h3
      (fun t ht => by
        rw [← index_pt hN hB]
        refine hχ _ ?_
        calc J*B+t < J*B+B := by omega
          _ = (J+1)*B := by ring
          _ ≤ N*B := Nat.mul_le_mul_right B hJN)
    rw [e]
    refine h4.trans_eq (Finset.sum_congr rfl fun t _ => ?_)
    rw [index_pt hN hB]

/-- **The lower bound for one sample.** -/
theorem sample_lower (hw : 0 < w) (hε : 0 ≤ ε)
    (hgood : ∀ J ∈ A, GoodBlock f X p G N ε m d V Φ J) (hfit : ∀ J ∈ A, FitBlock N w m d J) :
    ∑ J ∈ A, V J ≤ (1+3*ε) * (n * knotLoss f X (meshSet p G)) + ∑ J ∈ A, Φ J := by
  have key (P : Bins) (hP : PartitionOn (· ∈ meshSet p G) P) :
      ∑ J ∈ A, V J ≤ (1+3*ε) * (n * histLoss f X P) + ∑ J ∈ A, Φ J := by
    have h1 := windows_lower (X := X) hf hp hP hN hA
      (k := fun J => firstAt p G ((J:ℝ)/N)) (M := m) fun J hJ => by
        have h1 := hgood J hJ
        have h2 := hfit J hJ
        have e : ((J:ℝ)+1)/N = (J:ℝ)/N + 1/N := add_div _ _ _
        exact ⟨h1.pos, h1.le, h1.left, by rw [e]; linarith [h1.right_le, h2.up]⟩
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1+3*ε)
    have h3 := Finset.sum_le_sum fun J hJ => (hgood J hJ).lower
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h3
    linarith
  have h0 : 0 < 1+3*ε := by positivity
  have h1 := le_knotLoss hp X (c := (∑ J ∈ A, V J - ∑ J ∈ A, Φ J)/(1+3*ε)) fun P hP => by
    rw [div_le_iff₀ h0]; linarith [key P hP]
  rw [div_le_iff₀ h0] at h1
  linarith

end

end OracleCount.SampleMenu
