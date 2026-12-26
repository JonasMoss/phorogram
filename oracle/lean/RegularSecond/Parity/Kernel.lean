module
public import RegularSecond.Parity.KernelDrop
public import RegularSecond.Parity.KernelDistance

/-! # Diagonal separation at half-integers

At a point very close to a knot, the diagonal defect of the spline kernel
tracks the average distance of its bin from the knot. An even integer
inverse width puts the knot on a bin edge. An odd one halves the mean
distance by putting the knot in the center. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Parity
open LineSpline

variable {Ω U : Set ℝ} {k : ℝ → ℝ → ℝ} {h δ x y z : ℝ} {j : ℤ}

private theorem local_drop (P : Pair Ω U) (H : SplineKernel Ω δ k)
    (hd : 0 < δ) (hz : z = j*δ) (hp : 4*δ < z) (hs : h ≤ δ/1000)
    (hx : |x-z| ≤ h/1000) (hy : |y-z| ≤ δ) :
    2 * |y-z| - 21*(h/1000) ≤ δ^2 * (cut U k x x - cut U k y x) ∧
    δ^2 * (cut U k x x - cut U k y x) ≤ 12/5 * |y-z| + 21*(h/1000) := by
  have hK := ker_cut P hd H
  have hX := positive P (show 0 < x by linarith [(abs_le.mp hx).1])
  have hY := positive P (show 0 < y by linarith [(abs_le.mp hy).1])
  have hZ := positive P (show 0 < z by linarith)
  have lip (u : ℝ) : |δ^2 * (cut U k x u - cut U k z u)| ≤ 7 * (h/1000) := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
    calc _ ≤ δ^2 * (7/δ^2 * (h/1000)) := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          exact (hK.lip P.dom hd hX hZ u).trans (mul_le_mul_of_nonneg_left hx (by positivity))
         _ = _ := by field_simp
  have h1 := lip x
  have h2 := lip z
  have h3 := lip y
  rw [hK.symm x z] at h2
  rw [hK.symm x y,hK.symm z y] at h3
  obtain ⟨a,b⟩ := drop_bound P H hd hz hp hy
  rw [← cut_in (k := k) hZ hZ,← cut_in (k := k) hY hZ] at a b
  constructor <;> linarith only [a,b,abs_le.mp h1,abs_le.mp h2,abs_le.mp h3]

theorem integrated (P : Pair Ω U) (H : SplineKernel Ω δ k)
    (hd : 0 < δ) (hz : z = j*δ) (hp : 4*δ < z) (hh : 0 < h) (hs : h ≤ δ/1000)
    (hx : |x-z| ≤ h/1000) :
    2 * (∫ y in cell h 0 (bin h 0 x), |y-z|) - 21*(h/1000)*h ≤
      δ^2 * dq (cut U k) h x x * h ∧
    δ^2 * dq (cut U k) h x x * h ≤
      12/5 * (∫ y in cell h 0 (bin h 0 x), |y-z|) + 21*(h/1000)*h := by
  let S := cell h 0 (bin h 0 x)
  let F := fun y => δ^2 * (cut U k x x - cut U k y x)
  have hf := H1.sq ((ker_cut P hd H).spl x)
  have hi : IntegrableOn F S :=
    ((integrableOn_const (volume_cell_ne_top _)).sub (memLp_cell hf h (bin h 0 x))).const_mul _
  have hi1 : IntegrableOn (fun y => |y-z|) S :=
    (by fun_prop : Continuous fun y : ℝ => |y-z|).integrableOn_Ioc
  have hi2 : IntegrableOn (fun _ => 21*(h/1000)) S := integrableOn_const (volume_cell_ne_top _)
  have hc (y) (hy : y ∈ S) : |y-z| ≤ δ := by
    have hxy := mem_bin hh x
    obtain ⟨h1,h2⟩ := abs_le.mp hx
    rw [abs_le]
    constructor <;> linarith [hy.1,hy.2,hxy.1,hxy.2]
  have ha (y) (hy : y ∈ S) := local_drop P H hd hz hp hs hx (hc y hy)
  have h1 : (∫ y in S, 2 * |y-z| - 21*(h/1000)) ≤ ∫ y in S, F y :=
    setIntegral_mono_on ((hi1.const_mul 2).sub hi2) hi (measurableSet_cell _ _ _)
      fun y hy => (ha y hy).1
  have h2 : (∫ y in S, F y) ≤ ∫ y in S, 12/5 * |y-z| + 21*(h/1000) :=
    setIntegral_mono_on hi ((hi1.const_mul _).add hi2) (measurableSet_cell _ _ _)
      fun y hy => (ha y hy).2
  have e : δ^2 * dq (cut U k) h x x * h = ∫ y in S, F y := by
    rw [dq,dev_eq hh hf]
    unfold F S
    rw [integral_const_mul,mul_assoc,div_mul_cancel₀ _ hh.ne']
  rw [integral_sub (hi1.const_mul 2) hi2,integral_const_mul,setIntegral_const_cell hh] at h1
  rw [integral_add (hi1.const_mul _) hi2,integral_const_mul (12/5:ℝ),setIntegral_const_cell hh] at h2
  rw [e,mul_comm (21*(h/1000))]
  exact ⟨h1,h2⟩

/-- Proposition 3, the pointwise diagonal contribution on the support
of each bump, for any reproducing kernel on either domain. -/
theorem diagonal {K i m : ℕ} (P : Pair Ω U) (H : SplineKernel Ω δ k)
    (hK : 4 ≤ K) (hd : δ = 1/(2*(K:ℝ))) (hi : 1 ≤ i) (hm : 0 < m)
    (hh : h = 1/(m:ℝ)) (hs : h ≤ δ/1000) (hx : |x - ((i:ℝ)+1/2)| ≤ h/1000) :
    (Even m → 9/10*h/δ^2 ≤ dq (cut U k) h x x) ∧
    (Odd m → dq (cut U k) h x x ≤ 7/10*h/δ^2) := by
  have hK' : (4:ℝ) ≤ K := by exact_mod_cast hK
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  have hk : (0:ℝ) < K := by linarith
  have h0 : 0 < h := by rw [hh]; positivity
  have hd0 : 0 < δ := by rw [hd];positivity
  let j := (((2*i+1)*K:ℕ):ℤ)
  have hz : (i:ℝ)+1/2 = j*δ := by
    rw [hd];unfold j;push_cast;field_simp
  have hp : 4*δ < (i:ℝ)+1/2 := by
    have he : δ ≤ 1/8 := by rw [hd,div_le_iff₀ (by positivity)];linarith
    linarith
  obtain ⟨e,o⟩ := integrated P H hd0 hz hp h0 hs hx
  constructor
  · intro hm'
    rw [edge hm hh rfl hx hm'] at e
    rw [div_le_iff₀ (sq_pos_of_pos hd0),← mul_le_mul_iff_of_pos_right h0]
    linarith only [e,sq_nonneg h]
  · intro hm'
    rw [center hm hh rfl hx hm'] at o
    rw [le_div_iff₀ (sq_pos_of_pos hd0),← mul_le_mul_iff_of_pos_right h0]
    linarith only [o,sq_nonneg h]

end OracleCount.RegularSecond.Parity
