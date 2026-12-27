module
public import Penalised.FastCombTheorem
import Mathlib.Tactic

/-! A measurable choice of coarse cells from the pilot winner alone. See oracle/notes/response-tubes.md, Predicting the phase from coarse observations. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.CombPilot
open Real Set Filter Topology PressureGrid PressureGaussian RigidityRates RigidityLabels CombTheorem CombTent
open scoped Classical

variable {m N : ℕ} {G : Grid m} {p t A l : ℝ} {x y : Fin (segments p) → ℝ}

def segment (N : ℕ) (A x y b w : ℝ) :=
  Finset.univ.filter fun i : Fin N => ∃ u ∈ Icc x y,
    u ∈ Icc ((i.val:ℝ)*A) (i.val*A+A) ∧ Near (12*b) u w

theorem segment_bound {a c b : ℝ} (hA : 0 < A) (hf : A ≤ b) (hb : b ≤ 1/8)
    (hl : 16 ≤ c-a) (N : ℕ) (w : ℝ) :
    ((segment N A a c b w).card:ℝ)*A ≤ 144*(c-a)*b := by
  have h : CombShape.Setup 1 A (a-2*A) (c+2*A) (4*b) :=
    ⟨by decide,hA,by simp [CombMesh.step]; linarith,by linarith,by linarith⟩
  refine (CombEnergy.packing h w _ ?_).trans ?_
  case refine_2 => linarith only [mul_le_mul_of_nonneg_right (show 4*A ≤ c-a by linarith) (hA.le.trans hf)]
  intro i hi
  obtain ⟨u,⟨hu,hv⟩,⟨hl',hr'⟩,j,hj⟩ := (Finset.mem_filter.mp hi).2
  refine ⟨⟨by linarith,by linarith⟩,(CombTent.shift w u _).trans ?_⟩
  have hv' : |(i.val:ℝ)*A-u| ≤ A := abs_le.mpr ⟨by linarith,by linarith⟩
  linarith [(near w u j).trans hj]

def pick (D : Bins) (a c b : ℝ) (hb : 0 < b) : Fin (RigidityLabels.size b) :=
  if h : ∃ i : Fin (RigidityLabels.size b), Fits D a c b (label i) then h.choose
  else index 0 b hb

def selected (N : ℕ) (A l : ℝ) (x y : Fin (segments p) → ℝ) (hb : 0 < band p) (D : Bins) :=
  Finset.univ.biUnion fun j => segment N A (x j-l) (y j-l) (band p)
    (label (pick D (x j) (y j) (band p) hb)-l)

theorem selected_count (hs : Segments G p x y) (hp : 1 ≤ p) (hb : 0 < band p)
    (hA : 0 < A) (hf : A ≤ band p) (hsb : band p ≤ 1/8)
    (hl : 16 ≤ RigidityRates.span p) (N : ℕ) (D : Bins) :
    ((selected N A l x y hb D).card:ℝ)*A ≤ 144*(RigidityScale.length p:ℝ)*band p := by
  have hj : 0 < (segments p:ℝ) := by linarith [segments_ge hp]
  unfold selected
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr Finset.card_biUnion_le) hA.le).trans ?_
  rw [Nat.cast_sum,Finset.sum_mul]
  refine (Finset.sum_le_card_nsmul _ _ (144*RigidityRates.span p*band p) ?_).trans_eq ?_
  · intro j _
    have he : (y j-l)-(x j-l) = RigidityRates.span p := by linarith [hs.span j]
    rw [← he]
    exact segment_bound hA hf hsb (by rw [he]; exact hl) N _
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,RigidityRates.span]
  field_simp

theorem fraction (hs : Segments G p x y) (hp : 1 ≤ p) (hb : 0 < band p)
    (hA : 0 < A) (hf : A ≤ band p) (hsb : band p ≤ 1/8)
    (hl : 16 ≤ RigidityRates.span p) (hN : (RigidityScale.length p:ℝ) ≤ N*A) (D : Bins) :
    ((selected N A l x y hb D).card:ℝ) ≤ (12*√(band p))^2 * Fintype.card (Fin N) := by
  rw [Fintype.card_fin,mul_pow,sq_sqrt hb.le]
  apply le_of_mul_le_mul_right _ hA
  refine (selected_count (l := l) hs hp hb hA hf hsb hl N D).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hN hb.le]

theorem measurable_cell (G : Grid m) (A t l : ℝ) (x y : Fin (segments p) → ℝ)
    (hb : 0 < band p) (i : Fin N) :
    MeasurableSet {z : Vec m | i ∈ selected N A l x y hb (select G (t • z))} := by
  have h := (winner G).obs (fun _ D => if i ∈ selected N A l x y hb D then (1:ℝ) else 0)
    (fun _ => measurable_const)
  have ht : Measurable fun z : Vec m => t • z := by fun_prop
  simpa [Function.comp_def] using
    measurableSet_eq_fun (h.comp ht) (measurable_const (a := (1:ℝ)))

/-- Both closed cells are retained when a cut falls on a boundary. -/
theorem covers {z z' : Vec m} (hs : Segments G p x y) (h : Agrees G p t x y z z')
    (hb : 0 < band p) (j : Fin (segments p)) (i : Fin N) (u : ℝ)
    (hu : u ∈ Icc (x j) (y j)) (hk : IsKnot (select G (t • z')) u)
    (hi : u ∈ Icc (l+(i.val:ℝ)*A) (l+i.val*A+A)) :
    i ∈ selected N A l x y hb (select G (t • z)) := by
  obtain ⟨v,hv,hv'⟩ := h.1.cut _ _ (hs.lo j) (hs.hi j) (hs.span j)
  have he : ∃ a : Label p, Fits (select G (t • z)) (x j) (y j) (band p) (label a) :=
    ⟨_,h.1.phase _ _ (hs.lo j) (hs.hi j) (hs.span j).le v (Ioo_subset_Icc_self hv) hv'⟩
  have hp : Fits (select G (t • z)) (x j) (y j) (band p)
      (label (pick (select G (t • z)) (x j) (y j) (band p) hb)) := by
    rw [pick,dite_eq_left he]
    exact he.choose_spec
  have ha := h.2.1.phase _ _ (hs.lo j) (hs.hi j) (hs.span j).le u hu hk
  obtain ⟨a,ha'⟩ := (ha u hu hk).add (h.2.2 j _ _ hp ha)
  refine Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,u-l,⟨by linarith [hu.1],by linarith [hu.2]⟩,
      ⟨by linarith [hi.1],by linarith [hi.2]⟩,a,?_⟩⟩
  rw [sub_sub_sub_cancel_right]
  linarith

end OracleCount.Penalised.Extreme.Fast.CombPilot
