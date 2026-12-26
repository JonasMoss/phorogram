module
public import GridH1.CappedLift

/-! Three width choices for the rational bands. The first row is just
wide enough for the height test unless capped. The middle row is the
smaller of the first width and the largest width allowed by the final
lifting inequality. -/
open Real
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

private theorem width_radius {e K ν H w v : ℝ} (kp : 0 < K) (np : 0 < ν) (wp : 0 < w)
    (step : w ≤ e/(64*K)*H*v) :
    let R := √(1/(K*ν*w))
    0 < R ∧ K*ν*R^2*w ≤ 1 ∧ 64 ≤ e*v*ν*R^2*H := by
  intro R
  have eq : R^2 = 1/(K*ν*w) := Real.sq_sqrt (by positivity)
  refine ⟨by unfold R; positivity,?_,?_⟩
  · rw [eq]
    exact le_of_eq (by field_simp)
  rw [eq]
  calc
    _ ≤ 64*(e/(64*K)*H*v)/w := (le_div_iff₀ wp).mpr
      (mul_le_mul_of_nonneg_left step (by norm_num))
    _ = _ := by field_simp

/-- The threshold depends only on the fixed band parameters. All three
rows obey the same cap and spacing inequalities. The last disjunction
distinguishes the ordinary height test from the small-denominator case. -/
theorem width_choice {e M K b : ℝ} (ep : 0 < e) (hm : 0 ≤ M) (hk : 1 ≤ K) (bp : 0 < b) :
    ∃ H₀ : ℝ, 1 ≤ H₀ ∧ ∀ ν H Q T h : ℝ, 0 < ν → 0 < H → 0 < Q → 0 < T → 0 < h →
      H₀ ≤ H → H^2 = ν*Q → H = h*Q →
      ∃ w₁ w₂ w₃ R₁ R₂ R₃ : ℝ,
        0 < w₁ ∧ 0 < w₂ ∧ 0 < w₃ ∧ 0 < R₁ ∧ 0 < R₂ ∧ 0 < R₃ ∧
        w₃ = min (1/(16*K)/Q) (b/T) ∧ w₃ ≤ w₁ ∧ w₃ ≤ w₂ ∧
        T*w₁ ≤ b ∧ T*w₂ ≤ b ∧ T*w₃ ≤ b ∧
        K*ν*R₁^2*w₁ ≤ 1 ∧ K*ν*R₂^2*w₂ ≤ 1 ∧ K*ν*R₃^2*w₃ ≤ 1 ∧
        4/h ≤ R₃ ∧ 64 ≤ e*w₂*ν*R₁^2*H ∧ 64 ≤ e*w₃*ν*R₂^2*H ∧
        (256*(M+1)^2*ν ≤ e*w₁*H ∨ (w₁ = b/T ∧ b/T ≤ 256*(M+1)^2/e*ν/H)) := by
  have kp : 0 < K := zero_lt_one.trans_le hk
  let u := 1/(16*K)
  let z := 256*(M+1)^2/e
  let d := e/(64*K)
  have up : 0 < u := by unfold u; positivity
  have zp : 0 < z := by unfold z; positivity
  have dp : 0 < d := by unfold d; positivity
  let H₀ := max 1 (max (u/z) (max (1/d) (z/(u*d^2))))
  refine ⟨H₀,le_max_left _ _,?_⟩
  intro ν H Q T h np hp qp tp hpos large sq eq
  obtain ⟨_,low,one,high⟩ := (show 1 ≤ H ∧ u/z ≤ H ∧ 1/d ≤ H ∧ z/(u*d^2) ≤ H by
    simpa only [H₀,max_le_iff] using large)
  have ulo := (div_le_iff₀ zp).mp low
  have zhi := (div_le_iff₀ (by positivity : 0 < u*d^2)).mp high
  have dh : 1 ≤ d*H := ((div_le_iff₀ dp).mp one).trans_eq (mul_comm _ _)
  let w₁ := min (z*ν/H) (b/T)
  let w₃ := min (u/Q) (b/T)
  let w₂ := min w₁ (d*H*w₃)
  have wp : 0 < w₁ := by unfold w₁; positivity
  have vp : 0 < w₃ := by unfold w₃; positivity
  have mp : 0 < w₂ := by unfold w₂; positivity
  have first : z*ν/H = z*H/Q := by
    rw [div_eq_div_iff hp.ne' qp.ne']
    linear_combination -z * sq
  have w31 : w₃ ≤ w₁ := by
    unfold w₃ w₁
    rw [first]
    exact min_le_min (div_le_div_of_nonneg_right (ulo.trans_eq (mul_comm _ _)) qp.le) le_rfl
  have w32 : w₃ ≤ w₂ := le_min w31 (le_mul_of_one_le_left vp.le dh)
  have w21 : w₂ ≤ w₁ := min_le_left _ _
  have cap : T*w₁ ≤ b := (le_div_iff₀' tp).mp (min_le_right _ _)
  have ratio : w₁ ≤ (d*H)^2*w₃ := by
    unfold w₃
    rw [mul_min_of_nonneg _ _ (sq_nonneg _)]
    refine le_min ?_ ((min_le_right _ _).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ dh)))
    refine (min_le_left _ _).trans ?_
    rw [first]
    calc
      _ ≤ (H*(u*d^2))*H/Q := by gcongr
      _ = _ := by ring
  have middle : w₁ ≤ d*H*w₂ := by
    unfold w₂
    rw [mul_min_of_nonneg _ _ (by positivity)]
    exact le_min (le_mul_of_one_le_left wp.le dh)
      (by rw [← mul_assoc,← pow_two]; exact ratio)
  obtain ⟨p₁,s₁,t₁⟩ := width_radius kp np wp middle
  obtain ⟨p₂,s₂,t₂⟩ := width_radius (e := e) (H := H) (v := w₃) kp np mp
    (show w₂ ≤ d*H*w₃ from min_le_right _ _)
  refine ⟨w₁,w₂,w₃,√(1/(K*ν*w₁)),√(1/(K*ν*w₂)),4/h,
    wp,mp,vp,p₁,p₂,by positivity,rfl,w31,w32,cap,
    (mul_le_mul_of_nonneg_left w21 tp.le).trans cap,
    (mul_le_mul_of_nonneg_left w31 tp.le).trans cap,
    s₁,s₂,?_,le_rfl,t₁,t₂,?_⟩
  · have rate : ν = h^2*Q := by
      apply mul_right_cancel₀ qp.ne'
      rw [← sq,eq]
      ring
    calc
      _ ≤ K*ν*(4/h)^2*(u/Q) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
      _ = _ := by rw [rate]; unfold u; field_simp; norm_num
  rcases le_total (z*ν/H) (b/T) with fit|capped
  · left
    unfold w₁
    rw [min_eq_left fit]
    unfold z
    exact le_of_eq (by field_simp)
  exact Or.inr ⟨min_eq_right capped,capped⟩

end OracleCount.GridH1
