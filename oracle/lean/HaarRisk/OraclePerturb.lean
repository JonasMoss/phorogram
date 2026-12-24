module
public import HaarRisk.WidthBand
public import HaarRisk.TreePerturb
public import HaarRisk.EmpiricalFold
public import HaarRisk.DictOracle
import Mathlib.Tactic

/-! Pathwise transport for the unrestricted dictionary optimum.
The two trees optimizing the two objectives need not agree. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.HaarRisk
open Information GeneralPilot

def oracleValue (D : ℝ → ℝ → Finset ℝ) (f B : ℝ → ℝ) (m : ℝ) :=
  ⨅ T : {T : Tree // T.Valid 0 0 1 ∧ T.Allowed D 0 1}, objective f B m T.val

variable {D : ℝ → ℝ → Finset ℝ} {f g B C : ℝ → ℝ} {η d ε : ℝ}

theorem Tree.Valid.zero_balance {T : Tree} {l r : ℝ} (hv : T.Valid η l r) :
    T.Valid 0 l r := by
  induction T generalizing l r with
  | leaf => exact hv.lt
  | split t L R ih jh =>
    rw [Tree.Valid] at hv ⊢
    obtain ⟨hl,hr,_,_,hL,hR⟩ := hv
    exact ⟨hl,hr,by linarith,by linarith,ih hL,jh hR⟩

theorem objective_nonneg (f B : ℝ → ℝ) (m : ℝ) {T : Tree} (hv : T.Valid η 0 1) :
    0 ≤ objective f B m T :=
  (div_nonneg (sq_nonneg _) (sub_nonneg.mpr hv.lt.le)).trans (increment_le_fold B hv)

theorem oracle_le (f B : ℝ → ℝ) (m : ℝ) {T : Tree}
    (hv : T.Valid η 0 1) (ha : T.Allowed D 0 1) :
    oracleValue D f B m ≤ objective f B m T := by
  unfold oracleValue
  refine ciInf_le (f := fun U : {U : Tree // U.Valid 0 0 1 ∧ U.Allowed D 0 1} => objective f B m U.val) ?_ ⟨T,hv.zero_balance,ha⟩
  exact ⟨0,forall_mem_range.mpr fun U => objective_nonneg f B m U.property.1⟩

theorem oracle_finite_approx (hD : SobolevSignal f g) (B : ℝ → ℝ) (m : ℝ)
    (hη : 0 < η) (hd : 0 < d) (hw : η*d ≤ 1)
    (hs : ∀ T : Tree, T.Allowed D 0 1 → T.Valid η 0 1) :
    ∃ U ∈ floorTrees D η (η*d) 0 1,
      objective f B m U ≤ oracleValue D f B m + treeEnergy g m d 0 1 := by
  obtain ⟨U,hu,ho⟩ := floor_min D η (mul_pos hη hd) hw (objective f B m)
  have : Nonempty {T : Tree // T.Valid 0 0 1 ∧ T.Allowed D 0 1} :=
    ⟨⟨.leaf,zero_lt_one,trivial⟩⟩
  refine ⟨U,hu,sub_le_iff_le_add.mp (le_ciInf ?_)⟩
  exact fun T => sub_le_iff_le_add.mpr
    (floor_competes hD B m hη hw ho (hs T.val T.property.2) T.property.2)

theorem root_add_le (x y : ℝ) : √(x+y) ≤ √x + √y := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have aux (t : ℝ) : t ≤ (√t)^2 := by
    rcases le_total 0 t with h|h
    · exact (Real.sq_sqrt h).symm.le
    · exact h.trans (sq_nonneg _)
  nlinarith [aux x,aux y,
    mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

theorem oracle_perturb (hD : SobolevSignal f g) (m : ℝ)
    (hη : 0 < η) (hd : 0 < d) (hw : η*d ≤ 1)
    (hs : ∀ T : Tree, T.Allowed D 0 1 → T.Valid η 0 1)
    (he : ∀ x ∈ Icc (0:ℝ) 1, |B x-C x| ≤ ε) :
    |√(oracleValue D f B m) - √(oracleValue D f C m)| ≤
      2*ε/(η*d) + √(treeEnergy g m d 0 1) := by
  have one (P Q : ℝ → ℝ) (h : ∀ x ∈ Icc (0:ℝ) 1, |P x-Q x| ≤ ε) :
      √(oracleValue D f P m) - √(oracleValue D f Q m) ≤
        2*ε/(η*d) + √(treeEnergy g m d 0 1) := by
    obtain ⟨U,⟨hv,ha,hf⟩,hu⟩ := oracle_finite_approx hD Q m hη hd hw hs
    have hp : √(objective f P m U) - √(objective f Q m U) ≤ 2*ε/(η*d) :=
      (abs_le.mp (tree_perturb f m hv (mul_pos hη hd) hf h)).2
    have h1 := Real.sqrt_le_sqrt (oracle_le f P m hv ha)
    have h2 := (Real.sqrt_le_sqrt hu).trans (root_add_le _ _)
    linarith
  exact abs_sub_le_iff.mpr ⟨one B C he,one C B fun x hx => by rw [abs_sub_comm]; exact he x hx⟩

theorem empirical_oracle {n : ℕ} (hf : H1Density f) (X : Fin n → ℝ)
    (D : ℝ → ℝ → Finset ℝ) :
    oracleValue D (ext f) (fun x => widthScale n * (leftCDF X x - prim (ext f) x))
      (widthScale n) = dictLoss f X D 0 := by
  unfold oracleValue dictLoss
  exact iInf_congr fun T => empirical_fold X _ hf T.property.1

/-- A single dictionary constant suffices for every sample size and every
comparison primitive. B includes the scale factor on the centered CDF. -/
theorem empirical_transport (S : Finset ℝ) (hs : ∀ p ∈ S, p ∈ Ioo (0:ℝ) 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ {f : ℝ → ℝ}, H1Density f → ∀ {n : ℕ}, 0 < n →
      ∀ (X : Fin n → ℝ) (B : ℝ → ℝ) (ρ ε : ℝ), 0 < ρ → η*ρ ≤ widthScale n →
      (∀ x ∈ Icc (0:ℝ) 1, |widthScale n * (leftCDF X x - prim (ext f) x) - B x| ≤ ε) →
      |√(dictLoss f X (fractionCuts S) 0) -
        √(oracleValue (fractionCuts S) (ext f) B (widthScale n))| ≤
        2*ε*widthScale n/(η*ρ) +
        ρ * √(∫ x in (0:ℝ)..1, ((Ioc (0:ℝ) 1).indicator (deriv f) x)^2) := by
  obtain ⟨η,hη,hbal⟩ := fraction_balance S hs
  refine ⟨η,hη,?_⟩
  intro f hf n hn X B ρ ε hρ hw he
  have hm : 0 < widthScale n := (mul_pos hη hρ).trans_le hw
  rw [← empirical_oracle hf]
  have hw' : η*(ρ/widthScale n) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ hm,one_mul]
    exact hw
  have h := oracle_perturb hf.dens.toSignal (widthScale n) hη (div_pos hρ hm) hw'
    (fun T => hbal T 0 1 zero_lt_one) he
  rw [treeEnergy,div_pow,← mul_div_assoc,mul_comm (widthScale n ^ 2),
    div_mul_cancel₀ _ (pow_ne_zero 2 hm.ne'),Real.sqrt_mul (sq_nonneg ρ),
    Real.sqrt_sq hρ.le,div_div_eq_mul_div] at h
  exact h

end OracleCount.HaarRisk
