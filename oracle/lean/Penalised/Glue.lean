module
public import Penalised.GlueExtract
public import Penalised.GlueReplace
import Mathlib.Tactic

/-! Simultaneous substitution of disjoint blocks, with a single score deficit. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Local

variable {n k J : ℕ} {D : Bins} {w p d : ℝ} {x : Fin k → ℝ} {Z : Finset ℝ}
  {X : Fin n → ℝ}

structure CutFamily (w : ℝ) (J : ℕ) (x : Fin k → ℝ) (Z : Finset ℝ) : Prop where
  left : ∀ i, 0 ≤ x i
  right : ∀ i, x i+w*J ≤ 1
  endpoints : ∀ i, x i ∈ Z ∧ x i+w*J ∈ Z
  disj : ∀ i j, i ≠ j → x i+w*J ≤ x j ∨ x j+w*J ≤ x i
  clean : ∀ i, ∀ z ∈ Z, z ≤ x i ∨ x i+w*J ≤ z

def sectionBins (D : Bins) (s w : ℝ) (J : ℕ) :=
  D.filter (fun e => s ≤ e.1 ∧ e.2 ≤ s+w*J)

def Restricts (D : Bins) (x : Fin k → ℝ) (w : ℝ) (J : ℕ) (l : Fin k → List Bin) :=
  ∀ i, Tiles 0 J (l i) ∧ ∀ F : Bin → ℝ,
    total (fun e => F (x i+w*e.1,x i+w*e.2)) (l i) =
      ∑ e ∈ sectionBins D (x i) w J, F e

theorem CutFamily.restrict (h : CutFamily w J x Z) (hw : 0<w) (hd : Valid w D)
    (hz : HasCuts Z D) : ∃ l, Restricts D x w J l := by
  choose l hl using fun i => extract_tiles hw hd (h.left i) (h.right i)
    (hz _ (h.endpoints i).1) (hz _ (h.endpoints i).2)
  exact ⟨l,hl⟩

theorem glue_blocks (h : CutFamily w J x Z) (hw : 0<w) (hd : Valid w D)
    (hz : HasCuts Z D) {l m : Fin k → List Bin} (hl : Restricts D x w J l)
    (hm : ∀ i, Tiles 0 J (m i)) (S : Finset (Fin k)) :
    ∃ A, Valid w A ∧ HasCuts Z A ∧
      (∀ j ∉ S, sectionBins A (x j) w J = sectionBins D (x j) w J) ∧
      ∀ F : Bin → ℝ, (∑ e ∈ A, F e) = (∑ e ∈ D, F e) +
        ∑ i ∈ S, (total (fun e => F (x i+w*e.1,x i+w*e.2)) (m i) -
          total (fun e => F (x i+w*e.1,x i+w*e.2)) (l i)) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨D,hd,hz,fun _ _ => rfl,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨C,hc,hzc,hu,hs⟩ := ih
    have hcut : HasCuts {x i,x i+w*J} C := by
      intro z hz'
      apply hzc
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz'
      rcases hz' with rfl|rfl
      · exact (h.endpoints i).1
      · exact (h.endpoints i).2
    obtain ⟨A,ha,hza,he,hf⟩ := replace_block hc hw (h.left i) (h.right i) hcut (hm i)
    refine ⟨A,ha,hza Z hzc (h.clean i),?_,?_⟩
    · intro j hj
      rw [Finset.mem_insert,not_or] at hj
      exact (he _ _ (h.disj j i hj.1)).trans (hu j hj.2)
    · intro F
      have eq := (hl i).2 F
      rw [← hu i hi] at eq
      unfold sectionBins at eq
      rw [hf F,hs F,Finset.sum_insert hi,← eq]
      ring

def physicalScore (X : Fin n → ℝ) (p : ℝ) (e : Bin) :=
  n*(e.2-e.1)*sampleHeight X e.1 e.2^2 -
    p*sampleHeight X e.1 e.2*(1-sampleMass X e.1 e.2)

theorem lsScore_sum (X : Fin n → ℝ) (p : ℝ) (A : Bins) :
    lsScore X p A = ∑ e ∈ A, physicalScore X p e := by
  unfold lsScore Penalised.energy weight physicalScore
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem restrict_nearMax (h : CutFamily w J x Z) (hw : 0<w)
    (hd : NearMax w d (lsScore X p) D) (hz : HasCuts Z D)
    {l : Fin k → List Bin} (hl : Restricts D x w J l) :
    BlockMax X x w p J d l := by
  refine ⟨fun i => (hl i).1,fun m hm => ?_⟩
  obtain ⟨A,ha,_,_,hs⟩ := glue_blocks h hw hd.valid hz hl hm Finset.univ
  have hle := hd.bound A ha
  rw [lsScore_sum,lsScore_sum,hs,Finset.sum_sub_distrib] at hle
  change _ + (blockScore X x w p m - blockScore X x w p l) ≤ _ at hle
  exact sub_le_iff_le_add'.mp (le_of_add_le_add_left hle)

end OracleCount.Penalised.Local
