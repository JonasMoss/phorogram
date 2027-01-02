module

public import GridH1.SwingTrials
public import GridH1.RunSwing

/-! On a flat run, a successful trial at a probe of the outer chord
forces a swing of the fitted residual. -/
open Set Real MeasureTheory
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridMiddle

variable {n G Q i l r : ℕ} {X : Fin n → ℝ} {P : Bins} {f g : ℝ → ℝ}
  {τ F : ℕ → ℝ} {a w H A B : ℝ} {O : Set ℝ}

def lineResidual (τ F : ℕ → ℝ) (Y : Batch) (i : ℕ) : ℝ :=
  (countIn (Ico (τ 0) (τ i)) Y:ℝ) - F i

def Tracks (τ F : ℕ → ℝ) (n Q : ℕ) (H : ℝ) (i : ℕ) : Prop :=
  |F (i+Q)-F i - n*(τ (i+Q)-τ i)| ≤ 4*H

theorem swing_path {Y : Batch} (ht : Monotone τ) (hh : 0 < H)
    (hit : Y ∈ clockProbe τ (2*H) F i)
    (swing : Y ∈ clockSwing τ n Q H i)
    (first : Tracks τ F n Q H i) (second : Tracks τ F n Q H (i+Q))
    (err : ∀ j, i ≤ j → j ≤ i+Q+Q →
      |lineResidual τ F Y j - drift X P ((j:ℝ)/G)| ≤ H)
    (endpt : i+Q+Q ≤ G) (hw : 2*(Q:ℝ)/G ≤ w) (depth : n*(|a| *w^2/32) ≤ H) :
    RunSwing X P G a w ((i:ℝ)/G) := by
  have inc (j : ℕ) : lineResidual τ F Y (j+Q) - lineResidual τ F Y j =
      (countIn (Ico (τ j) (τ (j+Q))) Y:ℝ) - (F (j+Q)-F j) := by
    unfold lineResidual
    rw [ico_split (ht (Nat.zero_le j)) (ht (Nat.le_add_right j Q)),Nat.cast_add]
    ring
  have h0 : |lineResidual τ F Y i| ≤ 2*H := by
    simpa only [clockProbe,mem_ofPred_eq,dirCell,ite_true,zero_add,lineResidual] using hit
  obtain ⟨⟨ha,hb⟩,⟨_,hd⟩⟩ := swing
  have p := abs_le.mp first
  have q := abs_le.mp second
  have t := abs_le.mp h0
  have e := abs_le.mp (err (i+Q) (by omega) (by omega))
  have e' := abs_le.mp (err (i+Q+Q) (by omega) le_rfl)
  have w0 : 0 ≤ w := le_trans (by positivity) hw
  refine ⟨i+Q,i+Q+Q,by omega,endpt,?_,?_,?_,?_⟩
  · exact (sub_le_self _ w0).trans (grid_le G (by omega))
  · push_cast
    rw [add_div,add_div]
    rw [two_mul,add_div] at hw
    linarith only [hw]
  · linarith only [t.1,ha,inc i,p.2,e.2,depth,hh]
  · linarith only [t.2,hb,hd,inc i,inc (i+Q),p.1,q.1,e'.1,depth,hh]

end OracleCount.GridH1
