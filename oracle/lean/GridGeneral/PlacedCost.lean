module

public import GridGeneral.PlacedMesh
public import GridGeneral.EndErr

/-! # Mean costs on a mesh with cells of any width

* `meshOpt_integrable`, `meshOpt_mean_le`: the mean cost of a window is at most that of one bin.
* `winErr_mean`: the end errors of a window have mean at most K √m, if no cell is shorter than 1/n.
* `charge_diff`: the count error of a bin changes little if its ends move little. -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridGeneral
open GeneralPilot SharpRisk
variable {f g : ℝ → ℝ} {n m G k : ℕ} {q : ℕ → ℝ}

/-- An upper bound for a density with energy ∫ g². -/
def supBd (g : ℝ → ℝ) : ℝ := 2 + ∫ x in (0:ℝ)..1, g x ^ 2

theorem supBd_pos (g : ℝ → ℝ) : 0 < supBd g := by
  have := intervalIntegral.integral_nonneg_of_forall (μ := volume) (zero_le_one (α := ℝ))
    fun x => sq_nonneg (g x)
  unfold supBd; linarith

/-! ### One window -/

theorem meshCost_nonneg (f : ℝ → ℝ) (X : Fin n → ℝ) (hq : Win q m) {i j : ℕ} (h : i < j)
    (hj : j ≤ m) : 0 ≤ meshCost f X q i j :=
  mul_nonneg (Nat.cast_nonneg n) (SharpRisk.binLossOf_nonneg (hq.lt i j h hj).le)

theorem optOf_nonneg {c : ℕ → ℕ → ℝ} (h : ∀ i j, i < j → j ≤ m → 0 ≤ c i j) : 0 ≤ opt c m := by
  have h1 := opt_nonneg (c := fun i j => if j ≤ m then c i j else 0) (fun i j hij => by
    split_ifs with h2
    · exact h i j hij h2
    · exact le_rfl) m
  rwa [opt_congr (c' := c) fun i j _ hj => ite_eq_left hj] at h1

theorem meshOpt_nonneg (f : ℝ → ℝ) (X : Fin n → ℝ) (hq : Win q m) :
    0 ≤ opt (meshCost f X q) m := optOf_nonneg fun _ _ => meshCost_nonneg f X hq

theorem meshCost_split (hf : Continuous f) (X : Fin n → ℝ) {i j : ℕ} (h : q i < q j) :
    meshCost f X q i j = n * SharpRisk.bias f (q i) (q j) +
      n * massErr f X (q i) (q j) ^ 2 / (q j - q i) := by
  rw [meshCost, binLossOf_bias hf X h]; ring

theorem meshOpt_measurable (hf : Continuous f) (n : ℕ) (hq : Win q m) :
    Measurable fun X : Fin n → ℝ => opt (meshCost f X q) m :=
  measurable_opt_of fun i j h hj => by
    simp only [meshCost_split hf _ (hq.lt i j h hj)]
    exact (((((measurable_massErr_left f n _ _).pow_const 2).const_mul _).div_const _).const_add _)

theorem meshOpt_integrable (hD : Dens f g) (hn : 0 < n) (hq : Win q m) :
    Integrable (fun X => opt (meshCost f X q) m) (iidLaw (densLaw f) n) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [opt_zero]; exact integrable_zero _ _ _
  refine ((integrable_binLossOf hD hn hq.nonneg (hq.lt 0 m hm le_rfl) hq.le_one).const_mul
    (n:ℝ)).mono' (meshOpt_measurable hD.cont n hq).aestronglyMeasurable (ae_of_all _ fun X => ?_)
  rw [Real.norm_of_nonneg (meshOpt_nonneg f X hq)]
  exact opt_le_one _ hm

/-- The mean count error of one bin is at most the mean of f there. -/
theorem charge_mean (hD : Dens f g) (hn : 0 < n) {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r)
    (hr : r ≤ 1) : Integrable (fun X => n * massErr f X l r ^ 2 / (r-l)) (iidLaw (densLaw f) n) ∧
    ∫ X, n * massErr f X l r ^ 2 / (r-l) ∂iidLaw (densLaw f) n ≤ supBd g := by
  have hw := sub_pos.2 hlr
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨hi, he⟩ := hD.mass_var hn hl hlr.le hr
  refine ⟨(hi.const_mul _).div_const _, ?_⟩
  rw [integral_div, integral_const_mul, div_le_iff₀ hw]
  have h1 := mul_le_mul_of_nonneg_left he hn'.le
  rw [mul_div_cancel₀ _ hn'.ne'] at h1
  exact h1.trans (dens_mass_le hD hl hlr.le hr)

/-- The mean cost of a window is at most the mean cost of one bin. -/
theorem meshOpt_mean_le (hD : Dens f g) (hn : 0 < n) (hq : Win q m) :
    ∫ X, opt (meshCost f X q) m ∂iidLaw (densLaw f) n ≤
      n * (q m - q 0)^2 * (∫ x in q 0..q m, g x ^ 2) + supBd g := by
  have := hD.prob
  have hlr := hq.le (Nat.zero_le m) le_rfl
  have hI : 0 ≤ ∫ x in q 0..q m, g x ^ 2 := intervalIntegral.integral_nonneg_of_forall hlr
    fun _ => sq_nonneg _
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [opt_zero, integral_zero]
    have := supBd_pos g; positivity
  have hlt := hq.lt 0 m hm le_rfl
  obtain ⟨i1, h2⟩ := charge_mean hD hn hq.nonneg hlt hq.le_one
  refine (integral_mono (meshOpt_integrable hD hn hq) ((integrable_const
    (n * (q m - q 0)^2 * ∫ x in q 0..q m, g x ^ 2)).add i1) fun X => ?_).trans ?_
  · refine (opt_le_one _ hm).trans ?_
    refine (mul_le_mul_of_nonneg_left (hD.loss_le (X := X) hlt) (Nat.cast_nonneg n)).trans_eq ?_
    simp only [Pi.add_apply]; ring
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) i1, integral_const, probReal_univ, one_smul]
    linarith

/-! ### End errors -/

/-- Lemma A4 for a window without very short cells. -/
theorem winErr_mean (hD : Dens f g) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (n m : ℕ) (q : ℕ → ℝ), 0 < m → 0 < n →
    Win q m → (∀ i < m, 1 ≤ n * (q (i+1) - q i)) →
    Integrable (fun X : Fin n → ℝ => winErr f X q m) (iidLaw (densLaw f) n) ∧
    ∫ X, winErr f X q m ∂iidLaw (densLaw f) n ≤ K * √m := by
  obtain ⟨M, hM, h⟩ := charge_sq
  let A := M * (3 + ∫ x in (0:ℝ)..1, g x ^ 2)^2
  have hA : 0 ≤ A := by positivity
  refine ⟨2 * (1 + A), by positivity, fun n m q hm hn hq hcell => ?_⟩
  have := hD.prob
  have key (i j : ℕ) (hij : i < j) (hj : j ≤ m) := h f g hD n (q i) (q j) hn
    (hq.mem (by omega)).1 (hq.lt i j hij hj) (hq.mem hj).2 (by
      refine (hcell i (by omega)).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
      linarith [hq.le (Nat.succ_le_of_lt hij) hj])
  have hmeas (l r c : ℝ) : Measurable fun X : Fin n → ℝ => n * massErr f X l r ^ 2 / c :=
    (((measurable_massErr_left f n l r).pow_const 2).const_mul _).div_const _
  obtain ⟨i1, e1⟩ := iSup_mean (P := iidLaw (densLaw f) n) hm (A := A)
    (Y := fun (j : Fin m) X => n * massErr f X (q 0) (q (j+1)) ^ 2 / (q (j+1) - q 0))
    (fun j X => div_nonneg (by positivity) (sub_nonneg.2 (hq.le (Nat.zero_le _) j.isLt)))
    (fun j => hmeas _ _ _) (fun j => (key 0 (j+1) (Nat.succ_pos _) j.isLt).1)
    (fun j => (key 0 (j+1) (Nat.succ_pos _) j.isLt).2)
  obtain ⟨i2, e2⟩ := iSup_mean (P := iidLaw (densLaw f) n) hm (A := A)
    (Y := fun (i : Fin m) X => n * massErr f X (q i) (q m) ^ 2 / (q m - q i))
    (fun i X => div_nonneg (by positivity) (sub_nonneg.2 (hq.le i.isLt.le le_rfl)))
    (fun i => hmeas _ _ _) (fun i => (key i m i.isLt le_rfl).1)
    (fun i => (key i m i.isLt le_rfl).2)
  unfold winErr
  refine ⟨i1.add i2, ?_⟩
  rw [integral_add i1 i2]
  linarith

/-! ### Moving the ends of a bin -/

/-- Empirical minus true distribution function. -/
def cdfErr (f : ℝ → ℝ) (X : Fin n → ℝ) (t : ℝ) : ℝ := leftCDF X t - prim f t

theorem massErr_cdf (f : ℝ → ℝ) (X : Fin n → ℝ) {l r : ℝ} (h : l ≤ r) :
    massErr f X l r = cdfErr f X r - cdfErr f X l := by
  rw [massErr, sampleMass_eq X h, cdfErr, cdfErr]; ring

theorem cdfErr_mean (hD : Dens f g) (hn : 0 < n) {u v : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) :
    Integrable (fun X => n * (cdfErr f X u - cdfErr f X v)^2) (iidLaw (densLaw f) n) ∧
    ∫ X, n * (cdfErr f X u - cdfErr f X v)^2 ∂iidLaw (densLaw f) n ≤ supBd g * |u - v| := by
  wlog h : v ≤ u generalizing u v
  · have := this hv hu (le_of_not_ge h)
    simpa only [sub_sq_comm (cdfErr f _ v), abs_sub_comm v] using this
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨hi, he⟩ := hD.mass_var hn hv.1 h hu.2
  simp only [← massErr_cdf f _ h]
  refine ⟨hi.const_mul _, ?_⟩
  rw [integral_const_mul, abs_of_nonneg (sub_nonneg.2 h)]
  have h1 := mul_le_mul_of_nonneg_left he hn'.le
  rw [mul_div_cancel₀ _ hn'.ne'] at h1
  exact h1.trans (dens_mass_le hD hv.1 h hu.2)

/-- The scaled squared count errors of the bins [l,r) and [l',r'). -/
theorem charge_diff (hD : Dens f g) (hn : 0 < n) {l r l' r' e η : ℝ} (hη : 0 < η) (hlr : l < r)
    (hlr' : l' < r') (hl : 0 ≤ l) (hr : r ≤ 1) (hl' : 0 ≤ l') (hr' : r' ≤ 1) (h1 : |l' - l| ≤ e)
    (h2 : |r' - r| ≤ e) :
    ∫ X, |n * massErr f X l' r' ^ 2 / (r'-l') - n * massErr f X l r ^ 2 / (r-l)|
      ∂iidLaw (densLaw f) n ≤
      supBd g * ((1+1/η) * (4*e) + η * (r-l) + |(r-l) - (r'-l')|) / (r'-l') := by
  have hw := sub_pos.2 hlr
  have hw' := sub_pos.2 hlr'
  have hS := supBd_pos g
  obtain ⟨i1, b1⟩ := cdfErr_mean hD hn (u := l') (v := l) ⟨hl', by linarith⟩ ⟨hl, by linarith⟩
  obtain ⟨i2, b2⟩ := cdfErr_mean hD hn (u := r') (v := r) ⟨by linarith, hr'⟩ ⟨by linarith, hr⟩
  obtain ⟨i3, b3⟩ := cdfErr_mean hD hn (u := r) (v := l) ⟨by linarith, hr⟩ ⟨hl, by linarith⟩
  rw [abs_of_pos hw] at b3
  set P := iidLaw (densLaw f) n
  have hn' : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hp (X : Fin n → ℝ) :
      |n * massErr f X l' r' ^ 2 / (r'-l') - n * massErr f X l r ^ 2 / (r-l)| ≤
      ((1+1/η)*2/(r'-l')) * (n * (cdfErr f X l' - cdfErr f X l)^2) +
        ((1+1/η)*2/(r'-l')) * (n * (cdfErr f X r' - cdfErr f X r)^2) +
        ((η + |(r-l) - (r'-l')|/(r-l))/(r'-l')) * (n * (cdfErr f X r - cdfErr f X l)^2) := by
    rw [massErr_cdf f X hlr.le, massErr_cdf f X hlr'.le]
    set A := cdfErr f X r - cdfErr f X l
    set A' := cdfErr f X r' - cdfErr f X l'
    set s := cdfErr f X l' - cdfErr f X l
    set t := cdfErr f X r' - cdfErr f X r
    have e1 : A' = A + (t - s) := by simp only [A, A', s, t]; ring
    have h3 : |A'^2 - A^2| ≤ (1+1/η) * (2*(s^2+t^2)) + η*A^2 := by
      have h4 : (t-s)^2 ≤ 2*(s^2+t^2) := by nlinarith [sq_nonneg (t+s)]
      have h5 : |2*A*(t-s)| ≤ η*A^2 + 1/η*(t-s)^2 := by
        have h6 : η*A^2 + 1/η*(t-s)^2 - 2*A*(t-s) = 1/η*(η*A-(t-s))^2 := by field_simp; ring
        have h7 : η*A^2 + 1/η*(t-s)^2 + 2*A*(t-s) = 1/η*(η*A+(t-s))^2 := by field_simp; ring
        have h8 : 0 ≤ 1/η*(η*A-(t-s))^2 := by positivity
        have h9 : 0 ≤ 1/η*(η*A+(t-s))^2 := by positivity
        rw [abs_le]; constructor <;> linarith
      have h6 : (1+1/η) * (t-s)^2 ≤ (1+1/η) * (2*(s^2+t^2)) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      rw [e1, show (A+(t-s))^2 - A^2 = 2*A*(t-s) + (t-s)^2 by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (sq_nonneg (t-s))]
      linarith
    have h4 : n * A'^2/(r'-l') - n * A^2/(r-l) =
        n * (A'^2 - A^2)/(r'-l') + n * A^2 * (((r-l) - (r'-l'))/((r-l)*(r'-l'))) := by
      field_simp; ring
    rw [h4]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_mul, abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos hw, abs_of_pos hw',
      abs_of_nonneg hn', abs_of_nonneg (sq_nonneg A)]
    have h5 : (n:ℝ) * |A'^2 - A^2|/(r'-l') ≤
        n * ((1+1/η) * (2*(s^2+t^2)) + η*A^2)/(r'-l') := by gcongr
    refine (add_le_add h5 le_rfl).trans_eq ?_
    field_simp; ring
  have j1 := (i1.const_mul ((1+1/η)*2/(r'-l'))).add (i2.const_mul ((1+1/η)*2/(r'-l')))
  have j2 := i3.const_mul ((η + |(r-l) - (r'-l')|/(r-l))/(r'-l'))
  refine (integral_mono_of_nonneg (ae_of_all _ fun X => abs_nonneg _) (j1.add j2)
    (ae_of_all _ hp)).trans ?_
  rw [integral_add' j1 j2, integral_add' (i1.const_mul _) (i2.const_mul _),
    integral_const_mul ((1+1/η)*2/(r'-l')), integral_const_mul ((1+1/η)*2/(r'-l')),
    integral_const_mul ((η + |(r-l) - (r'-l')|/(r-l))/(r'-l'))]
  have c1 := mul_le_mul_of_nonneg_left (b1.trans (mul_le_mul_of_nonneg_left h1 hS.le))
    (by positivity : 0 ≤ (1+1/η)*2/(r'-l'))
  have c2 := mul_le_mul_of_nonneg_left (b2.trans (mul_le_mul_of_nonneg_left h2 hS.le))
    (by positivity : 0 ≤ (1+1/η)*2/(r'-l'))
  have c3 := mul_le_mul_of_nonneg_left b3
    (by positivity : 0 ≤ (η + |(r-l) - (r'-l')|/(r-l))/(r'-l'))
  refine (add_le_add (add_le_add c1 c2) c3).trans_eq ?_
  field_simp; ring

end OracleCount.GridGeneral
