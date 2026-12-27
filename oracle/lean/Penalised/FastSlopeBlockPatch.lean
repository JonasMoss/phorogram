module
public import Penalised.FastSlopeBlockLoss
import Mathlib.Tactic

/-! Physical and normalized coordinates for arbitrary comparison patches. See oracle/notes/response-profile.md, Empirical slope blocks. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.SlopeBlockPatch
open Real Set MeasureTheory ProbabilityTheory Filter Topology OracleCount.Penalised.Local ScanPower WienerCost SlopeBlockModel SlopeBlockTaylor SlopeBlockScore SlopeBlockLoss ShapeReplace
open scoped Classical

variable {n : ℕ} {X : Fin n → ℝ} {f : ℝ → ℝ} {W : Path} {e : Bin}
  {α γ p v b u r y h L M δ : ℝ}
variable {D : Bins} {a t w : ℝ}

def cells (y h r : ℝ) (D : Bins) := WienerMap.image (coord y h r) D

theorem inject (hh : 0 < h) (hr : 0 < r) (y : ℝ) : Function.Injective (physical y h r) := by
  have hi : StrictMono (coord y h r) :=
    fun _ _ h' => add_lt_add_right (mul_lt_mul_of_pos_left h' (mul_pos hh hr)) _
  exact fun _ _ he => Prod.ext (hi.injective (congrArg Prod.fst he))
    (hi.injective (congrArg Prod.snd he))

theorem sum_cells (hh : 0 < h) (hr : 0 < r) (y : ℝ) (D : Bins) (G : Bin → ℝ) :
    ∑ e ∈ cells y h r D, G e = ∑ e ∈ D, G (physical y h r e) :=
  Finset.sum_image (inject hh hr y).injOn

theorem piece (hD : Piece a t D) (hh : 0 < h) (hr : 0 < r) (y : ℝ) :
    Piece (coord y h r a) (coord y h r t) (cells y h r D) := by
  have hi : StrictMono (coord y h r) :=
    fun _ _ h' => add_lt_add_right (mul_lt_mul_of_pos_left h' (mul_pos hh hr)) _
  refine ⟨?_,fun _ _ => ⟨trivial,trivial⟩,?_,?_⟩
  · intro _ he
    obtain ⟨e,h,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hl,hw,ht⟩ := hD.proper _ h
    exact ⟨hi.monotone hl,hi hw,hi.monotone ht⟩
  · intro _ he _ hf
    obtain ⟨e,h,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨f,g,rfl⟩ := Finset.mem_image.mp hf
    exact (hD.sep e h f g).imp (congrArg _) (Or.imp (fun ht => hi.monotone ht) (fun ht => hi.monotone ht))
  intro x hx
  have he : coord y h r ((x-y)/(h*r)) = x := by
    unfold coord
    rw [mul_div_cancel₀ _ (by positivity : h*r ≠ 0)]
    ring
  rw [← he] at hx ⊢
  obtain ⟨e,hm,h₁,h₂⟩ := hD.covers _ ⟨hi.le_iff_le.mp hx.1,hi.lt_iff_lt.mp hx.2⟩
  exact ⟨_,Finset.mem_image_of_mem _ hm,hi.monotone h₁,hi h₂⟩

def Regular (a t : ℝ) (D : Bins) := Piece a t D ∧ ∀ e ∈ D, e.2-e.1 ∈ Icc (1/4:ℝ) 4

theorem feasible (s : Scale b u r h L) (hD : Regular a t D) (hw : w ≤ h*r/4) (y : ℝ) :
    Feasible w (coord y h r a) (coord y h r t) (cells y h r D) := by
  refine ⟨piece hD.1 s.width s.length y,?_⟩
  intro _ he
  obtain ⟨e,hm,rfl⟩ := Finset.mem_image.mp he
  change w ≤ coord y h r e.2 - coord y h r e.1
  rw [length_eq]
  exact hw.trans (le_trans (le_of_eq (by ring))
    (mul_le_mul_of_nonneg_left (hD.2 _ hm).1 (mul_pos s.width s.length).le))

theorem all_long (s : Scale b u r h L) (hD : Regular a t D) (hw : h/L^6 < h*r/4) (y : ℝ) :
    longs (cells y h r D) (h/L^6) = cells y h r D := by
  exact Finset.filter_true_of_mem fun e he =>
    (hw.trans_le ((feasible s hD le_rfl y).2 e he)).not_ge

theorem stretch {d : ℝ} (hD : Fits 0 t D) (a : ℝ) (hd : d ∈ Icc (1/2:ℝ) 2) :
    Regular a (a+t*d) (WienerAffine.stretch a (√d) D) := by
  have hp : 0 < d := by linarith [hd.1]
  have eq : WienerAffine.atTime a (√d) = coord a 1 d := by
    ext
    rw [WienerAffine.atTime,coord,sq_sqrt hp.le,one_mul]
  rw [WienerAffine.stretch,eq]
  constructor
  · simpa only [coord,mul_zero,add_zero,one_mul,mul_comm d t,cells] using
      piece hD.1 zero_lt_one hp a
  intro _ he
  obtain ⟨e,hm,rfl⟩ := Finset.mem_image.mp he
  change coord a 1 d e.2 - coord a 1 d e.1 ∈ _
  rw [length_eq,one_mul]
  obtain ⟨hl,hr⟩ := hD.2 e hm
  constructor
  · exact le_trans (le_of_eq (by norm_num)) (mul_le_mul hd.1 hl (by norm_num) hp.le)
  exact (mul_le_mul hd.2 hr (by linarith) (by norm_num)).trans_eq (by norm_num)

end OracleCount.Penalised.Extreme.Fast.SlopeBlockPatch
