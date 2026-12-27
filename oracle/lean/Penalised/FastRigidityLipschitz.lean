module
public import Penalised.FastRigidityBridge
import Mathlib.Tactic

/-! Euclidean Lipschitz bound for every constrained score under perturbations of the bridge coordinates on one block. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.RigidityLipschitz
open Real MeasureTheory Set Filter Topology ProbabilityTheory PressureGrid PressureGaussian SurvivalMenu RigidityBridge RigidityShift RigidityHeight RigidityClass
open scoped Classical

variable {m : ℕ} {G : Grid m} {D B : Bins} {l r A t x y b w : ℝ} {z z' : Vec m}

structure Block (G : Grid m) (z z' : Vec m) (l r A : ℝ) : Prop where
  lo : 0 ≤ l
  hi : r ≤ m*G.step
  order : l ≤ r
  coarse : A ∈ Icc (0:ℝ) (1/2)
  anchors : Anchors G z z' A
  outside : ∀ u ∉ Ioo l r, diff G z z' u = 0

def active (G : Grid m) (D : Bins) (l r : ℝ) :=
  insideBins D (max 0 (l-2)) (min (m*G.step) (r+2))

theorem size (hd : legal G D) (h : Block G z z' l r A) :
    ((active G D l r).card:ℝ) ≤ 2*(r-l+8) := by
  let u := max 0 (l-2)
  let v := min (m*G.step) (r+2)
  have hu : u ≤ l := max_le h.lo (by linarith)
  have hv : r ≤ v := le_min h.hi (by linarith)
  have ha := RigidityTrim.trimmed hd (show 0 ≤ u from le_max_left ..)
    (hu.trans (h.order.trans hv)) (show v ≤ m*G.step from min_le_left ..)
  have hf : (∑ _e ∈ insideBins D u v, (1/2:ℝ)) ≤
      ∑ e ∈ insideBins D u v, (e.2-e.1) :=
    Finset.sum_le_sum fun _ he => (hd.2 _ (Finset.mem_filter.mp he).1).1
  rw [Finset.sum_const,nsmul_eq_mul] at hf
  change ((insideBins D u v).card:ℝ) ≤ _
  linarith only [(abs_le.mp ha).1,hf,show l-2 ≤ u from le_max_right ..,
    show v ≤ r+2 from min_le_right ..]

theorem zero (hd : legal G D) (h : Block G z z' l r A) {e} (he : e ∈ D)
    (h' : e ∉ active G D l r) : diff G z z' e.1 = 0 ∧ diff G z z' e.2 = 0 := by
  obtain ⟨ha,hb,hc⟩ := hd.1.proper _ he
  have hw := (hd.2 _ he).2
  constructor <;> apply h.outside <;> rintro ⟨h₁,h₂⟩ <;> apply h'
    <;> exact Finset.mem_filter.mpr ⟨he,max_le ha (by linarith),le_min hc (by linarith)⟩

def bound (l r A : ℝ) (z z' : Vec m) :=
  √(2*(r-l+8) * (A * PressureGaussian.energy (z-z')))

theorem side (hd : legal G D) (h : Block G z z' l r A) (f : ℝ × ℝ → ℝ)
    (hv : ∀ e ∈ D, SurvivalConfidence.vertex G (f e))
    (hsep : ∀ e ∈ D, ∀ g ∈ D, e.2 ≤ g.1 → f e + A ≤ f g) :
    (∑ e ∈ active G D l r, |diff G z z' (f e)|) ≤ bound l r A z z' := by
  have hs : active G D l r ⊆ D := Finset.filter_subset ..
  have hh := sum_sq hd hs h.anchors h.coarse.1 hv hsep
  have he : (∑ e ∈ active G D l r, |diff G z z' (f e)|)^2 ≤
      (active G D l r).card * ∑ e ∈ active G D l r, diff G z z' (f e)^2 := by
    simpa using (active G D l r).sum_mul_sq_le_sq_mul_sq (fun _ => (1:ℝ))
      (fun e => |diff G z z' (f e)|)
  exact Real.le_sqrt_of_sq_le (he.trans (mul_le_mul (size hd h) hh
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by linarith [h.order])))


theorem candidate (hf : Full G) (h : Block G z z' l r A) (t : ℝ)
    (c : Candidate G x y b w) :
    |objective (path G (t • z')) c - objective (path G (t • z)) c| ≤
      8*|t| * bound l r A z z' := by
  obtain ⟨hd,hn,_⟩ := data hf c
  let U := fun u => t*diff G z z' u
  have h₀ : U 0 = 0 := by simp [U,h.outside 0 fun h' => h.lo.not_gt h'.1]
  have hH : U (m*G.step) = 0 := by
    simp [U,h.outside (m*G.step) fun h' => h.hi.not_gt h'.2]
  have hh (u) : path G (t • z) u - path G (t • z') u = U u := by
    rw [RefreshPrune.path_eq,RefreshPrune.path_eq]
    unfold U diff
    ring
  have hl := side hd h Prod.fst (fun e he => (hd.1.knots e he).1)
    (fun e he g _ hg => by linarith [h.coarse.2,(hd.2 _ he).1])
  have hr := side hd h Prod.snd (fun e he => (hd.1.knots e he).2)
    (fun e _ g hg h' => by linarith [h.coarse.2,(hd.2 _ hg).1])
  have hz (e) (he : e ∈ c.bins) (he' : e ∉ active G c.bins l r) :
      changeAt c.heights U e = 0 := by
    obtain ⟨h₁,h₂⟩ := zero hd h he he'
    simp [changeAt,U,h₁,h₂]
  unfold objective
  rw [RigidityShift.identity hd h₀ hH hh,
    ← Finset.sum_subset (show active G c.bins l r ⊆ c.bins from Finset.filter_subset ..) hz]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hb (e) (he : e ∈ active G c.bins l r) : |changeAt c.heights U e| ≤
      4*|t| * (|diff G z z' e.1| + |diff G z z' e.2|) := by
    obtain ⟨h₁,h₂⟩ := coefficients hn c.allowed (Finset.mem_filter.mp he).1
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul (right c.heights e),abs_of_pos (by linarith [h₁.1] :
        0 < left c.heights e),abs_of_pos (by linarith [h₂.1] : 0 < right c.heights e)]
    simp only [U,abs_mul]
    linarith only [mul_le_mul_of_nonneg_right h₁.2
      (show 0 ≤ |t| * |diff G z z' e.1| by positivity),mul_le_mul_of_nonneg_right h₂.2
      (show 0 ≤ |t| * |diff G z z' e.2| by positivity)]
  apply (Finset.sum_le_sum hb).trans
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hl hr) (abs_nonneg t)]

theorem estimate (hf : Full G) (hm : (menu G x y b w).Nonempty)
    (h : Block G z z' l r A) (t : ℝ) :
    |value hm (path G (t • z')) - value hm (path G (t • z))| ≤
      8*|t| * bound l r A z z' := by
  refine abs_le.mpr ⟨RigidityShift.compare hf hm (fun c =>
    (abs_le.mp (candidate hf h t c)).1),?_⟩
  obtain ⟨c,hc⟩ := (attained hf hm (path G (t • z'))).2
  linarith only [hc,(attained hf hm (path G (t • z))).1 c,(abs_le.mp (candidate hf h t c)).2]

end OracleCount.Penalised.Extreme.Fast.RigidityLipschitz
