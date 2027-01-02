module
public import Penalised.FastRigidityStein
public import Penalised.FastRigidityLipschitz
import Mathlib.Tactic

/-! A polynomial concentration estimate for a phase class in any affine family of Gaussian bridge coordinates with fixed anchors. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RigidityConcentration
open Real MeasureTheory Set Filter Topology ProbabilityTheory PressureGrid PressureGaussian SurvivalMenu RigidityLipschitz RigidityClass RigidityStein RefreshNormal
open scoped Classical

variable {n m : ℕ} {G : Grid m} {x y b w A l r t M L : ℝ}
  {Y : Vec n → ℝ → ℝ} {T : Vec n → Vec m}

def AffinePath (Y : Vec n → ℝ → ℝ) :=
  ∃ V : ℝ → Vec n, ∀ u z z', Y z u - Y z' u = ∑ i, V u i*(z i-z' i)

theorem AffinePath.continuous (h : AffinePath Y) : Continuous Y := by
  obtain ⟨V,hv⟩ := h
  apply continuous_pi
  intro u
  have he : (fun z => Y z u) = fun z => (∑ i, V u i*(z i-(0:Vec n) i)) + Y 0 u :=
    funext fun z => sub_eq_iff_eq_add.mp (hv u z 0)
  rw [he]
  fun_prop

theorem AffinePath.slope (h : AffinePath Y) (c : Candidate G x y b w) :
    ∃ a : Vec n, ∀ z z', objective (Y z) c - objective (Y z') c = ∑ i, a i*(z i-z' i) := by
  obtain ⟨V,hv⟩ := h
  refine ⟨fun i => ∑ e ∈ c.bins, 2*c.heights e*(V e.2 i-V e.1 i),fun z z' => ?_⟩
  unfold objective RigidityHeight.score
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hh : ∑ i, 2*c.heights e*(V e.2 i-V e.1 i)*(z i-z' i) =
      2*c.heights e*((Y z e.2-Y z' e.2)-(Y z e.1-Y z' e.1)) := by
    rw [hv,hv,← Finset.sum_sub_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hh]
  ring

theorem support (hf : Full G) (hm : (menu G x y b w).Nonempty)
    (h : AffinePath Y) (hl : ∀ z z', |value hm (Y z') - value hm (Y z)| ≤
      L * √(PressureGaussian.energy (z-z'))) :
    Supported (fun z => value hm (Y z)) L := by
  intro z
  obtain ⟨c,hc⟩ := (attained hf hm (Y z)).2
  obtain ⟨a,ha⟩ := h.slope c
  have h' (z') : value hm (Y z) - value hm (Y z') ≤ ∑ i, a i*(z i-z' i) := by
    rw [← ha,← hc]
    exact sub_le_sub_left ((attained hf hm (Y z')).1 c) _
  refine ⟨a,?_,h'⟩
  have he := h' (z+a)
  simp only [Pi.add_apply,sub_add_cancel_left,mul_neg,← sq,Finset.sum_neg_distrib] at he
  have hb := (abs_le.mp (hl z (z+a))).2
  rw [show z-(z+a) = -a by abel] at hb
  simp only [PressureGaussian.energy,Pi.neg_apply,neg_sq] at hb
  let E := ∑ i, a i ^ 2
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hh : E ≤ L*√E := by linarith only [he,hb]
  have h₂ := pow_le_pow_left₀ hE hh 2
  rw [mul_pow,sq_sqrt hE] at h₂
  change E ≤ L^2
  by_contra! hbad
  nlinarith [sq_nonneg L]


def scale (l r A t : ℝ) := 8*|t| * √(2*(r-l+8)*A)
def paths (G : Grid m) (T : Vec n → Vec m) (t : ℝ) (z : Vec n) := path G (t • T z)

structure Frame (G : Grid m) (T : Vec n → Vec m) (l r A t : ℝ) : Prop where
  affine : AffinePath (paths G T t)
  block : ∀ z z', Block G (T z) (T z') l r A
  cost : ∀ z z', PressureGaussian.energy (T z-T z') ≤ PressureGaussian.energy (z-z')

theorem Frame.supported (hf : Full G) (hm : (menu G x y b w).Nonempty)
    (h : Frame G T l r A t) :
    Supported (fun z => value hm (paths G T t z)) (scale l r A t) := by
  apply support hf hm h.affine
  intro z z'
  have hb := h.block z z'
  refine (estimate hf hm hb t).trans ?_
  have ha := hb.coarse.1
  have hr : 0 ≤ 2*(r-l+8) := by linarith [hb.order]
  unfold scale RigidityLipschitz.bound
  rw [mul_assoc (8*|t|),← sqrt_mul (mul_nonneg hr ha),mul_assoc (2*(r-l+8)) A]
  exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.cost z z') ha) hr)) (by positivity)

theorem deviation (hf : Full G) (hm : (menu G x y b w).Nonempty)
    (h : Frame G T l r A t) (hM : 0 ≤ M) {D : ℝ} (hd : 0 < D) :
    (joint (Fin n)).real {z | D ≤ |value hm (paths G T t z) -
      RigidityStein.center M (fun v => value hm (paths G T t v))|} ≤
      n*(2*exp (-(M^2)/2)) + (2*M)^2 * (scale l r A t)^2 / D^2 :=
  RigidityStein.tail hM ((continuous_value hm).comp h.affine.continuous)
    (h.supported hf hm) hd

theorem integrable (hm : (menu G x y b w).Nonempty) (h : AffinePath Y) (hM : 0 ≤ M) :
    Integrable (capped M (fun z => value hm (Y z))) (joint (Fin n)) := by
  have h' := (continuous_value hm).comp h.continuous
  obtain ⟨C,hC⟩ := RigidityStein.bounded h' hM
  exact Integrable.of_bound (continuous_cap h' M).aestronglyMeasurable C
    (ae_of_all _ fun z => by simpa [Function.comp_def] using hC z)

end OracleCount.Penalised.Extreme.Fast.RigidityConcentration
