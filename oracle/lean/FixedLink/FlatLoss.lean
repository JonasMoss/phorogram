import FixedLink.Flat
import Mathlib.Tactic

/-! # Flat directions of the two losses

`square_flat` and `log_flat`: at best cuts of a density that is not constant, the directions in
which the second derivative of the loss is zero are the multiples of one vector. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.FactorFour.FixedLink
open GeneralPilot
variable {k : ℕ} {f φ φ' : ℝ → ℝ} {t v : Fin (k+1) → ℝ}

/-- f is differentiable at every inner cut. -/
def SmoothAt (f : ℝ → ℝ) (t : Fin (k+1) → ℝ) : Prop :=
  ∀ j : Fin (k+1), j ≠ 0 → j ≠ Fin.last k → DifferentiableAt ℝ f (t j)

theorem SmoothAt.ext (hf : SmoothAt f t) (hT : t ∈ Cuts k 0)
    (hw : ∀ i : Fin k, t i.castSucc < t i.succ) (j : Fin (k+1)) (h0 : j ≠ 0)
    (h1 : j ≠ Fin.last k) : DifferentiableAt ℝ (ext f) (t j) := by
  have hs : StrictMono t := Fin.strictMono_iff_lt_succ.2 hw
  have a : 0 < t j := by rw [← hT.1]; exact hs (Fin.pos_iff_ne_zero.2 h0)
  have b : t j < 1 := by rw [← hT.2.1]; exact hs (Fin.lt_last_iff_ne_last.2 h1)
  refine (hf j h0 h1).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds a b] with x hx
  exact ext_eq (Ioo_subset_Icc_self hx)

/-- The general form. D is the loss, that is a constant C minus the gain. -/
theorem flat_general (h : H1Density f) (hT : Target φ f t)
    (hw : ∀ i : Fin k, t i.castSucc < t i.succ) {q : Fin k → ℝ} {D : (Fin (k+1) → ℝ) → ℝ} {C : ℝ}
    (hD : ∀ u ∈ Cuts k 0, D u = C - gain φ f u)
    (h1 : ∀ i, ∀ᶠ x in 𝓝 (height f t i), HasDerivAt φ (φ' x) x)
    (h2 : ∀ i, HasDerivAt φ' (q i) (height f t i)) (hq : ∀ i, 0 < q i)
    (hn : ∀ i i' : Fin k, i'.castSucc = i.succ →
      f (t i.succ) ≠ height f t i ∧ f (t i.succ) ≠ height f t i')
    (hf : SmoothAt f t) :
    ∃ z : Fin (k+1) → ℝ, ∀ v : Fin (k+1) → ℝ, v 0 = 0 → v (Fin.last k) = 0 →
      iteratedDeriv 2 (fun r : ℝ => D (t + r • v)) 0 = 0 → ∃ x : ℝ, v = x • z := by
  have hs := hf.ext hT.mem hw
  have hc {v : Fin (k+1) → ℝ} (hv : Moves v) : ∀ᶠ y in 𝓝 (0:ℝ), t + y • v ∈ Cuts k 0 := by
    obtain ⟨ρ, hρ, hn⟩ := near_cuts hT.mem.1 hT.mem.2.1 fun i => sub_pos.2 (hw i)
    have hz : Tendsto (fun r : ℝ => ‖r • v‖) (𝓝 0) (𝓝 0) := by
      have : Continuous fun r : ℝ => ‖r • v‖ := by fun_prop
      simpa using this.tendsto 0
    filter_upwards [hz.eventually_lt_const hρ] with y hy
    exact hn _ ⟨by simp [hv.1], by simp [hv.2]⟩ hy
  have hneg (v : Fin (k+1) → ℝ) (hv : Moves v) : second f φ' q t v ≤ 0 := by
    obtain ⟨g, g1, g2⟩ := second_gain h hT.mem hw h1 h2 hs hv
    refine second_nonpos ?_ g1 g2
    filter_upwards [hc hv] with y hy
    simpa using hT.best _ hy
  have hx (j : Fin (k+1)) : ext f (t j) = f (t j) := ext_eq (mem01 le_rfl hT.mem j)
  obtain ⟨z, hz⟩ := flat_line hneg (fun i => (div_pos (hq i) (sub_pos.2 (hw i))).ne')
    fun i i' hi => by
      obtain ⟨a, b⟩ := hn i i' hi
      rw [hi, hx]
      exact ⟨sub_ne_zero.2 a, sub_ne_zero.2 b⟩
  refine ⟨z, fun v h0 h3 hv => hz v ⟨h0, h3⟩ ?_⟩
  obtain ⟨g, g1, g2⟩ := second_gain h hT.mem hw h1 h2 hs ⟨h0, h3⟩
  have e1 : (fun r : ℝ => D (t + r • v)) =ᶠ[𝓝 0] fun r => C - gain φ f (t + r • v) :=
    (hc ⟨h0, h3⟩).mono fun y hy => hD _ hy
  have e2 : deriv (fun r : ℝ => D (t + r • v)) =ᶠ[𝓝 0] fun r => - g r :=
    e1.deriv.trans (g1.mono fun y hy => (hy.const_sub C).deriv)
  rw [iteratedDeriv_succ, iteratedDeriv_one, e2.deriv_eq, g2.fun_neg.deriv, neg_eq_zero] at hv
  exact hv

/-- **Squared error.** Let f be a density in H¹[0,1] that is not constant, t a best choice of cuts,
and f differentiable at the inner cuts. Let D be the loss as a function of the cuts. There is a
vector z such that every displacement v of the inner cuts, along which the second derivative of D
at t is zero, is a multiple of z. -/
theorem square_flat (h : H1Density f) (hne : ∃ x ∈ Icc (0:ℝ) 1, ∃ y ∈ Icc (0:ℝ) 1, f x ≠ f y)
    (ht : SquareBest f t) (hf : SmoothAt f t) :
    ∃ z : Fin (k+1) → ℝ, ∀ v : Fin (k+1) → ℝ, v 0 = 0 → v (Fin.last k) = 0 →
      iteratedDeriv 2 (fun r : ℝ => loss f (average f (t + r • v))) 0 = 0 → ∃ x : ℝ, v = x • z := by
  obtain ⟨hw, hc⟩ := square_cuts h hne ht
  refine flat_general (φ' := fun x => 2*x) (q := fun _ => 2) (D := fun u => loss f (average f u))
    h ((square_target h).1 ht) hw (fun u hu => average_loss' h hu)
    (fun i => Eventually.of_forall fun x => by simpa using hasDerivAt_pow 2 x)
    (fun i => by simpa using (hasDerivAt_id (height f t i)).const_mul 2) (fun _ => two_pos)
    (fun i i' hi => ?_) hf
  obtain ⟨a, b⟩ := hc i i' hi
  exact ⟨fun e => a (by linarith), fun e => a (by linarith)⟩

/-- **Likelihood.** The same for the Kullback-Leibler loss and at least two bins. -/
theorem log_flat (h : H1Density f) (hk : 2 ≤ k)
    (hne : ∃ x ∈ Icc (0:ℝ) 1, ∃ y ∈ Icc (0:ℝ) 1, f x ≠ f y)
    (ht : LogBest f t) (hf : SmoothAt f t) :
    ∃ z : Fin (k+1) → ℝ, ∀ v : Fin (k+1) → ℝ, v 0 = 0 → v (Fin.last k) = 0 →
      iteratedDeriv 2 (fun r : ℝ => kl f (average f (t + r • v))) 0 = 0 → ∃ x : ℝ, v = x • z := by
  obtain ⟨hw, hc⟩ := log_cuts h hne ht
  have hp (i : Fin k) : 0 < height f t i := by
    by_cases hi : (i:ℕ) + 1 < k
    · exact (hc i ⟨i+1, hi⟩ (Fin.ext rfl)).1
    · exact (hc ⟨i-1, by omega⟩ i (Fin.ext (by simp; omega))).2.1
  refine flat_general (φ' := fun x => Real.log x + 1) (q := fun i => (height f t i)⁻¹)
    (D := fun u => kl f (average f u)) h ((log_target h).1 ht) hw (fun u hu => average_kl h hu)
    (fun i => (eventually_gt_nhds (hp i)).mono fun x hx => Real.hasDerivAt_mul_log hx.ne')
    (fun i => (Real.hasDerivAt_log (hp i).ne').add_const 1) (fun i => inv_pos.2 (hp i))
    (fun i i' hi => ?_) hf
  obtain ⟨a, b, l, e⟩ := hc i i' hi
  rw [eq_div_iff (sub_ne_zero.2 l)] at e
  have hd : height f t i ≠ height f t i' := fun e => l (by rw [e])
  have strict {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
      x * (Real.log x - Real.log y) ≠ x - y := fun he => by
    have h1 := Real.log_lt_sub_one_of_pos (div_pos hy hx) fun h => hxy ((div_eq_one_iff_eq hx.ne').1 h).symm
    rw [Real.log_div hy.ne' hx.ne'] at h1
    have h2 := mul_lt_mul_of_pos_left h1 hx
    have h3 : x*(y/x-1) = y - x := by field_simp
    rw [h3] at h2
    linarith
  constructor
  · intro h1
    rw [h1] at e
    exact strict a b hd e
  · intro h1
    rw [h1] at e
    exact strict b a hd.symm (by linarith)

end OracleCount.FactorFour.FixedLink
