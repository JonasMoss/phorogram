import FixedLink.CutPlace
import FactorFour.Local
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Tactic

/-! # The second derivative of the loss at a target vanishes in at most one direction

Let f be a density in H¹[0,1], not constant, with best cuts t, and let f be differentiable at the
inner cuts. Along a line t + r v the second derivative of the loss exists at r = 0
(`second_gain`). The directions v in which it is zero are the multiples of one vector
(`square_flat`, `log_flat`). The reason is that only neighbouring cuts interact, and that they do
interact since f at a cut differs from the heights next to it. -/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OracleCount.FactorFour.FixedLink
open GeneralPilot
variable {k : ℕ} {f φ φ' : ℝ → ℝ} {t u v : Fin (k+1) → ℝ}

/-! ### Quadratic forms in which only neighbours interact -/

/-- A quadratic form with one term per bin. -/
def form (α β γ d e : Fin k → ℝ) (v : Fin (k+1) → ℝ) : ℝ :=
  ∑ i, (α i*(β i * v i.succ - γ i * v i.castSucc)^2 + (d i * v i.succ^2 - e i * v i.castSucc^2))

/-- Its bilinear form. -/
def pairing (α β γ d e : Fin k → ℝ) (u v : Fin (k+1) → ℝ) : ℝ :=
  ∑ i, (α i*((β i * u i.succ - γ i * u i.castSucc)*(β i * v i.succ - γ i * v i.castSucc)) +
    (d i * (u i.succ * v i.succ) - e i * (u i.castSucc * v i.castSucc)))

variable {α β γ d e : Fin k → ℝ}

theorem form_add (x y : ℝ) : form α β γ d e (x • u + y • v) =
    x^2 * form α β γ d e u + 2*x*y * pairing α β γ d e u v + y^2 * form α β γ d e v := by
  simp only [form, pairing, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem moves_add (hu : Moves u) (hv : Moves v) (x y : ℝ) : Moves (x • u + y • v) :=
  ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩

/-- Where a form without positive values is zero, the pairing with every direction is zero. -/
theorem pairing_zero (hneg : ∀ v, Moves v → form α β γ d e v ≤ 0) (hu : Moves u)
    (h0 : form α β γ d e u = 0) (hv : Moves v) : pairing α β γ d e u v = 0 := by
  have h (y : ℝ) : 2*y * pairing α β γ d e u v + y^2 * form α β γ d e v ≤ 0 := by
    have := hneg _ (moves_add hu hv 1 y)
    rw [form_add, h0] at this
    linarith
  have hv' := hneg v hv
  generalize pairing α β γ d e u v = p at h ⊢
  generalize form α β γ d e v = q at h hv'
  by_contra hp
  have hp2 := sq_pos_of_ne_zero hp
  have h1 := h (p/(1-q))
  have hq : 0 < 1 - q := by linarith
  have e1 : 2*(p/(1-q))*p + (p/(1-q))^2*q = p^2*(2-q)/(1-q)^2 := by field_simp; ring
  rw [e1] at h1
  have : 0 < p^2*(2-q)/(1-q)^2 := by
    have : 0 < 2 - q := by linarith
    positivity
  linarith

/-- A zero of the form that does not move the first inner cut is zero. -/
theorem flat_zero (hneg : ∀ v, Moves v → form α β γ d e v ≤ 0) (hα : ∀ i, α i ≠ 0)
    (hn : ∀ i i' : Fin k, i'.castSucc = i.succ → β i ≠ 0 ∧ γ i' ≠ 0) (hv : Moves v)
    (h0 : form α β γ d e v = 0) (h1 : ∀ j : Fin (k+1), (j:ℕ) = 1 → v j = 0) : v = 0 := by
  have key : ∀ m : ℕ, ∀ j : Fin (k+1), (j:ℕ) = m ∨ (j:ℕ) = m+1 → v j = 0 := by
    intro m
    induction m with
    | zero =>
      rintro j (h | h)
      · rw [show j = 0 from Fin.ext h]; exact hv.1
      · exact h1 j h
    | succ m ih =>
      rintro j (h | h)
      · exact ih j (Or.inr h)
      by_cases hj : j = Fin.last k
      · rw [hj]; exact hv.2
      have hjk : (j:ℕ) < k := Fin.val_lt_last hj
      -- the cut before j, with the bins i on its left and i' on its right
      let i : Fin k := ⟨m, by omega⟩
      let i' : Fin k := ⟨m+1, by omega⟩
      let l : Fin k := ⟨m+2, by omega⟩
      have hi : i'.castSucc = i.succ := Fin.ext rfl
      have hij : i'.succ = j := Fin.ext h.symm
      have hlj : l.castSucc = i'.succ := Fin.ext rfl
      have v1 : v i.castSucc = 0 := ih _ (Or.inl rfl)
      have v2 : v i.succ = 0 := ih _ (Or.inr rfl)
      let w : Fin (k+1) → ℝ := Pi.single i.succ 1
      have hw : Moves w := ⟨Pi.single_eq_of_ne (Fin.succ_ne_zero i).symm _,
        Pi.single_eq_of_ne (by rw [← hi]; exact (Fin.castSucc_lt_last i').ne') _⟩
      have hp := pairing_zero hneg hv h0 hw
      have ws : w i.succ = 1 := Pi.single_eq_same _ _
      have wz {j : Fin (k+1)} (h : j ≠ i.succ) : w j = 0 := Pi.single_eq_of_ne h _
      rw [pairing, Finset.sum_eq_single_of_mem i' (Finset.mem_univ _)] at hp
      · rw [hi, v2, ws, wz (by rw [← hi]; exact (Fin.castSucc_lt_succ (i := i')).ne'), hij] at hp
        have h2 : α i' * (β i' * γ i') * v j = 0 := by linear_combination -hp
        have hb := (hn i' l hlj).1
        have hc := (hn i i' hi).2
        exact (mul_eq_zero.1 h2).resolve_left (mul_ne_zero (hα i') (mul_ne_zero hb hc))
      · intro q _ hq
        have q1 : w q.castSucc = 0 := wz fun h => hq (Fin.castSucc_injective _ (h.trans hi.symm))
        by_cases hqi : q = i
        · rw [hqi, v1, v2]; ring
        · rw [q1, wz fun h => hqi (Fin.succ_injective _ h)]; ring
  funext j
  exact key j j (Or.inl rfl)

/-- The zeros of the form are the multiples of one vector. -/
theorem flat_line (hneg : ∀ v, Moves v → form α β γ d e v ≤ 0) (hα : ∀ i, α i ≠ 0)
    (hn : ∀ i i' : Fin k, i'.castSucc = i.succ → β i ≠ 0 ∧ γ i' ≠ 0) :
    ∃ z : Fin (k+1) → ℝ, ∀ v, Moves v → form α β γ d e v = 0 → ∃ x : ℝ, v = x • z := by
  by_cases h : ∃ z, Moves z ∧ form α β γ d e z = 0 ∧ z ≠ 0
  · obtain ⟨z, hz, hz0, hne⟩ := h
    refine ⟨z, fun v hv hv0 => ?_⟩
    have hj : ∃ j : Fin (k+1), (j:ℕ) = 1 ∧ z j ≠ 0 := by
      by_contra! hc
      exact hne (flat_zero hneg hα hn hz hz0 hc)
    obtain ⟨j, hj1, hj⟩ := hj
    refine ⟨v j / z j, ?_⟩
    have h1 := flat_zero hneg hα hn (moves_add hv hz 1 (-(v j / z j)))
      (by rw [form_add, hv0, hz0, pairing_zero hneg hv hv0 hz]; ring) (fun j' hj' => by
        rw [show j' = j from Fin.ext (hj'.trans hj1.symm)]
        simp [hj])
    rw [one_smul, neg_smul, ← sub_eq_add_neg] at h1
    exact sub_eq_zero.1 h1
  · push Not at h
    exact ⟨0, fun v hv hv0 => ⟨0, by rw [h v hv hv0, smul_zero]⟩⟩

/-! ### The second derivative of the gain -/

theorem line_comp {F : ℝ → ℝ} {D c m y : ℝ} (hF : HasDerivAt F D (c+y*m)) :
    HasDerivAt (fun y => F (c+y*m)) (D*m) y := by
  have lin : HasDerivAt (fun y => c+y*m) m y := by
    simpa using ((hasDerivAt_id y).mul_const m).const_add c
  exact hF.comp y lin

/-- The part of one bin along a line. -/
theorem cell_line (h : H1Density f) {l r a b q A B : ℝ} (hlr : l < r)
    (h1 : ∀ᶠ x in 𝓝 (avg f l r), HasDerivAt φ (φ' x) x) (h2 : HasDerivAt φ' q (avg f l r))
    (hA : HasDerivAt (fun y => ext f (l+y*a) * a) A 0)
    (hB : HasDerivAt (fun y => ext f (r+y*b) * b) B 0) :
    ∃ g : ℝ → ℝ, (∀ᶠ y in 𝓝 (0:ℝ), HasDerivAt (fun y => cell φ f (l+y*a) (r+y*b)) (g y) y) ∧
      HasDerivAt g (q/(r-l)*((ext f r - avg f l r)*b - (ext f l - avg f l r)*a)^2 +
        (φ' (avg f l r)*B - φ' (avg f l r)*A)) 0 := by
  let P := fun y => avg f (l+y*a) (r+y*b)
  let N := fun y => ext f (r+y*b) * b - ext f (l+y*a) * a
  have lin (c m y : ℝ) : HasDerivAt (fun y => c+y*m) m y := by
    simpa using ((hasDerivAt_id y).mul_const m).const_add c
  have hw (y : ℝ) : HasDerivAt (fun y => (r+y*b)-(l+y*a)) (b-a) y := (lin r b y).sub (lin l a y)
  have hm (y : ℝ) : HasDerivAt (fun y => prim (ext f) (r+y*b) - prim (ext f) (l+y*a)) (N y) y :=
    (line_comp (prim_deriv h.dens.cont (r+y*b))).sub (line_comp (prim_deriv h.dens.cont (l+y*a)))
  have hP {y : ℝ} (hy : 0 < (r+y*b)-(l+y*a)) :
      HasDerivAt P ((N y - P y*(b-a))/((r+y*b)-(l+y*a))) y := by
    refine ((hm y).div (hw y) hy.ne').congr_deriv ?_
    have := hy.ne'
    change _ = (N y - (prim (ext f) (r+y*b) - prim (ext f) (l+y*a))/((r+y*b)-(l+y*a))*(b-a))/_
    generalize (r+y*b)-(l+y*a) = w at this ⊢
    field_simp
  have hw0 : 0 < (r+0*b)-(l+0*a) := by simpa using hlr
  have P0 : P 0 = avg f l r := by simp [P]
  have N0 : N 0 = ext f r*b - ext f l*a := by simp [N]
  refine ⟨fun y => (b-a)*φ (P y) + φ' (P y)*(N y - P y*(b-a)), ?_, ?_⟩
  · have hc : Tendsto P (𝓝 0) (𝓝 (avg f l r)) := by rw [← P0]; exact (hP hw0).continuousAt
    filter_upwards [hc.eventually h1, (hw 0).continuousAt.eventually_const_lt hw0] with y h3 h4
    refine ((hw y).mul (h3.comp y (hP h4))).congr_deriv ?_
    have := h4.ne'
    change (b-a)*φ (P y) + ((r+y*b)-(l+y*a))*(φ' (P y)*((N y - P y*(b-a))/((r+y*b)-(l+y*a)))) = _
    generalize (r+y*b)-(l+y*a) = w at this ⊢
    field_simp
  · have p1 := hP hw0
    have f1 : HasDerivAt φ (φ' (P 0)) (P 0) := by rw [P0]; exact h1.self_of_nhds
    have f2 : HasDerivAt φ' q (P 0) := by rw [P0]; exact h2
    have n1 : HasDerivAt N (B-A) 0 := hB.sub hA
    refine (((f1.comp 0 p1).const_mul (b-a)).add
      ((f2.comp 0 p1).mul (n1.sub (p1.mul_const (b-a))))).congr_deriv ?_
    have := (sub_pos.2 hlr).ne'
    simp only [Function.comp_apply, Pi.sub_apply, P0, N0, zero_mul, add_zero]
    field_simp
    ring

/-- The coefficients of the second derivative of the gain at t. -/
def second (f φ' : ℝ → ℝ) (q : Fin k → ℝ) (t v : Fin (k+1) → ℝ) : ℝ :=
  form (fun i => q i/(t i.succ - t i.castSucc)) (fun i => ext f (t i.succ) - height f t i)
    (fun i => ext f (t i.castSucc) - height f t i)
    (fun i => φ' (height f t i) * deriv (ext f) (t i.succ))
    (fun i => φ' (height f t i) * deriv (ext f) (t i.castSucc)) v

/-- **The second derivative of the gain along a line through t.** -/
theorem second_gain (h : H1Density f) (hT : t ∈ Cuts k 0)
    (hw : ∀ i : Fin k, t i.castSucc < t i.succ) {q : Fin k → ℝ}
    (h1 : ∀ i, ∀ᶠ x in 𝓝 (height f t i), HasDerivAt φ (φ' x) x)
    (h2 : ∀ i, HasDerivAt φ' (q i) (height f t i))
    (hf : ∀ j : Fin (k+1), j ≠ 0 → j ≠ Fin.last k → DifferentiableAt ℝ (ext f) (t j))
    (hv : Moves v) :
    ∃ g : ℝ → ℝ, (∀ᶠ y in 𝓝 (0:ℝ), HasDerivAt (fun y => gain φ f (t + y • v)) (g y) y) ∧
      HasDerivAt g (second f φ' q t v) 0 := by
  have ha (i : Fin k) : height f t i = avg f (t i.castSucc) (t i.succ) := by
    rw [height, mass_prim h hT]; rfl
  have hA (j : Fin (k+1)) : HasDerivAt (fun y => ext f (t j + y*v j) * v j)
      (deriv (ext f) (t j) * v j^2) 0 := by
    by_cases hz : v j = 0
    · simpa [hz] using hasDerivAt_const (0:ℝ) (0:ℝ)
    have hd := (hf j (fun e => hz (by rw [e]; exact hv.1)) fun e => hz (by rw [e]; exact hv.2)).hasDerivAt
    have hd' : HasDerivAt (ext f) (deriv (ext f) (t j)) (t j + 0*v j) := by
      rw [zero_mul, add_zero]; exact hd
    exact ((line_comp hd').mul_const (v j)).congr_deriv (by ring)
  choose g hg1 hg2 using fun i : Fin k => cell_line (φ := φ) (φ' := φ') h (hw i)
    (by rw [← ha]; exact h1 i) (by rw [← ha]; exact h2 i) (hA i.castSucc) (hA i.succ)
  refine ⟨fun y => ∑ i, g i y, ?_, ?_⟩
  · obtain ⟨ρ, hρ, hn⟩ := near_cuts hT.1 hT.2.1 fun i => sub_pos.2 (hw i)
    have hz : Tendsto (fun r : ℝ => ‖r • v‖) (𝓝 0) (𝓝 0) := by
      have : Continuous fun r : ℝ => ‖r • v‖ := by fun_prop
      simpa using this.tendsto 0
    have hc : ∀ᶠ y in 𝓝 (0:ℝ), t + y • v ∈ Cuts k 0 := by
      filter_upwards [hz.eventually_lt_const hρ] with y hy
      exact hn _ ⟨by simp [hv.1], by simp [hv.2]⟩ hy
    filter_upwards [hc.eventually_nhds, eventually_all.2 hg1] with y h3 h4
    refine (HasDerivAt.fun_sum fun i _ => h4 i).congr_of_eventuallyEq (h3.mono fun x hx => ?_)
    exact gain_cell h hx
  · refine (HasDerivAt.fun_sum fun i _ => hg2 i).congr_deriv ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ha]; ring

/-- At a local maximum the second derivative is not positive. -/
theorem second_nonpos {G g : ℝ → ℝ} {c : ℝ} (hm : IsLocalMax G 0)
    (h1 : ∀ᶠ y in 𝓝 (0:ℝ), HasDerivAt G (g y) y) (h2 : HasDerivAt g c 0) : c ≤ 0 := by
  by_contra! hc
  have e1 : deriv G =ᶠ[𝓝 0] g := h1.mono fun y hy => hy.deriv
  have e2 : deriv (deriv G) 0 = c := by rw [e1.deriv_eq, h2.deriv]
  have hmin := isLocalMin_of_deriv_deriv_pos (by rw [e2]; exact hc) hm.deriv_eq_zero
    h1.self_of_nhds.continuousAt
  have h3 : G =ᶠ[𝓝 0] fun _ => G 0 := by
    filter_upwards [hm, hmin] with y h4 h5
    exact le_antisymm h4 h5
  have h4 : deriv G =ᶠ[𝓝 0] fun _ => 0 := h3.deriv.trans (by simp)
  rw [h4.deriv_eq, deriv_const] at e2
  exact hc.ne e2

end OracleCount.FactorFour.FixedLink
