module
public import Penalised.FastScanControl
import Mathlib.Tactic

/-! Sufficient numerical conditions for a simultaneous tile comparison.
The multipliers of the errors depend only on the fixed tile length,
density floor, slope bound and count fluctuation bound. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.ScanNumerical
open Real Set ScanBlocks ScanUniform ScanTransfer

variable {h τ b M K z ε L a V N f₀ ξ : ℝ}

def tolerance (τ b M h z : ℝ) := 2*z + 4*M*h*(τ+1)/b
def ceiling (τ : ℝ) := 2+4*(τ+1)

theorem tolerance_bounds (hτ : 0 < τ) (hb : 0 < b) (hM : 0 ≤ M)
    (hh : 0 ≤ h) (hs : h*M ≤ b) (hz : z ∈ Icc (0:ℝ) 1) :
    let ε := tolerance τ b M h z
    0 ≤ ε ∧ ε ≤ ceiling τ ∧
    z+(1+z)*(M*(h*τ)/b) ≤ ε ∧ (1+ε)*(h*M)/(2*b) ≤ ε := by
  intro ε
  have hp := hz.1
  have hu := hz.2
  have he : 0 ≤ ε := by unfold ε tolerance; positivity
  have hx := mul_nonneg hh hM
  have ht := mul_nonneg hx hτ.le
  refine ⟨he,?_,?_,?_⟩
  · unfold ε tolerance ceiling
    have hmul := mul_le_mul_of_nonneg_right hs (show 0 ≤ τ+1 by positivity)
    rw [add_div_eq_mul_add_div _ _ hb.ne',div_le_iff₀ hb]
    linarith only [hmul,mul_le_mul_of_nonneg_right hu hb.le]
  · unfold ε tolerance
    rw [add_div_eq_mul_add_div _ _ hb.ne',← mul_div_assoc,
      add_div_eq_mul_add_div _ _ hb.ne',div_le_div_iff_of_pos_right hb]
    linarith only [hx,ht,mul_nonneg hp hb.le,mul_le_mul_of_nonneg_right hu ht]
  rw [div_le_iff₀ (by positivity)]
  have hm : h*M ≤ ε*b := by
    unfold ε tolerance
    rw [add_mul,div_mul_cancel₀ _ hb.ne']
    linarith only [hx,ht,mul_nonneg hp hb.le]
  linarith only [hm,mul_le_mul_of_nonneg_left hs he]

theorem cap_le_sqrt (hl : 1 ≤ L) : ScanUniform.cap L ≤ 5*√L := by
  have h := zero_lt_one.trans_le hl
  rw [ScanUniform.cap,sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,sq_sqrt h.le]
  linarith [log_le_sub_one_of_pos h]

def H (τ : ℝ) := √48*√τ

def bridgeCost (τ K : ℝ) :=
  2*ceiling τ*H τ + (1/τ+1)*(K+(1+ceiling τ*(1+τ))*H τ)

theorem cost_bound (hτ : 0 < τ) (hb : 0 < b) (hs : h*M ≤ b)
    (hε : 0 ≤ ε) (hu : ε ≤ ceiling τ)
    (hξ : |ξ| ≤ K*√(log L)) :
    ScanFreeze.cost τ ε (H τ * √(log L)) (1/τ+M*h/b) ξ ≤ bridgeCost τ K * √(log L) := by
  have hH : 0 ≤ H τ := by unfold H; positivity
  have hc := hε.trans hu
  have hm : M*h/b ≤ 1 := by rw [mul_comm M,div_le_iff₀ hb,one_mul]; exact hs
  unfold ScanFreeze.cost bridgeCost
  calc
    _ ≤ 2*ceiling τ*(H τ * √(log L)) +
      (1/τ+1)*(K*√(log L)+(1+ceiling τ*(1+τ))*(H τ * √(log L))) := by gcongr
    _ = _ := by ring

private theorem collect {A B u v : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    A*u + B*v ≤ (A+B)*(u+v) := by
  linarith only [mul_nonneg ha hv,mul_nonneg hb hu]

private theorem collect_three {A B C u v w : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    A*u + B*v + C*w ≤ (A+B+C)*(u+v+w) :=
  (add_le_add_left (collect ha hb hu hv) _).trans
    (collect (add_nonneg ha hb) hc (add_nonneg hu hv) hw)

private theorem root_bound (hl : 1 ≤ L) (hb : 0 < b) (hf : b ≤ f₀) :
    √(L/f₀) ≤ √L/√b := by
  rw [sqrt_div (zero_le_one.trans hl)]
  exact div_le_div_of_nonneg_left (sqrt_nonneg _) (sqrt_pos.mpr hb) (sqrt_le_sqrt hf)

def longConst (τ b M K : ℝ) :=
  τ^2/(2*√b) + (2*(1+τ)*H τ + M*τ*(K+H τ)/b) + 4*√72

def shortConst (τ b M K : ℝ) :=
  (M*τ/√b + bridgeCost τ K) + 5 + 2*√72

/-- E is the bound on the count envelope and N the frozen count
per unit of local length. -/
def longBound (τ b M K E N L a V ε h : ℝ) :=
  E/√N + longConst τ b M K * (√L*V + (ε+h)*√(log L) + √(a*log L))

def shortBound (τ b M K E N L a ε : ℝ) :=
  2*E/√(N*width L) + shortConst τ b M K * ((a+ε)*√L + √(a*log L))

theorem long_bound (hτ : 0 < τ) (hb : 0 < b) (hf : b ≤ f₀) (hM : 0 ≤ M)
    (hV : 0 ≤ V) (hh : 0 ≤ h) (hk : 0 ≤ K) (hε : 0 ≤ ε) (hL : 1 ≤ L)
    (hξ : |ξ| ≤ K*√(log L)) (a E N : ℝ) :
    E/√N + √(L/f₀)*V*τ^2/2 +
      (2*ε*(1+τ)*(H τ * √(log L)) + M*h/b*τ*(|ξ|+H τ * √(log L))) +
      4*(√72*√(a*log L)) ≤ longBound τ b M K E N L a V ε h := by
  have hH : 0 ≤ H τ := by unfold H; positivity
  have h₁ : √(L/f₀)*V*τ^2/2 ≤ τ^2/(2*√b)*(√L*V) := by
    calc
      _ ≤ √L/√b*V*τ^2/2 := by gcongr; exact root_bound hL hb hf
      _ = _ := by ring
  have h₂ :
      2*ε*(1+τ)*(H τ * √(log L)) + M*h/b*τ*(|ξ|+H τ * √(log L)) ≤
        (2*(1+τ)*H τ + M*τ*(K+H τ)/b) * ((ε+h)*√(log L)) := by
    calc
      _ ≤ 2*ε*(1+τ)*(H τ * √(log L)) + M*h/b*τ*(K*√(log L)+H τ * √(log L)) := by gcongr
      _ = (2*(1+τ)*H τ)*(ε*√(log L)) + (M*τ*(K+H τ)/b)*(h*√(log L)) := by ring
      _ ≤ _ := by rw [add_mul ε]; apply collect <;> positivity
  unfold longBound longConst
  rw [add_assoc (E/√N),add_assoc (E/√N),← mul_assoc (4:ℝ)]
  refine add_le_add_right ?_ _
  exact (add_le_add_left (add_le_add h₁ h₂) _).trans
    (collect_three (by positivity) (by positivity) (by positivity)
      (by positivity) (by positivity) (by positivity))

theorem short_bound (hτ : 0 < τ) (hb : 0 < b) (hf : b ≤ f₀) (hM : 0 ≤ M)
    (hs : h*M ≤ b) (hk : 0 ≤ K) (hε : 0 ≤ ε) (hu : ε ≤ ceiling τ)
    (hL : 1 ≤ L) (ha : 0 ≤ a) (hN : 0 ≤ N) (hξ : |ξ| ≤ K*√(log L)) (E : ℝ) :
    2*(E/√N)/√(width L) + √(L/f₀)*M*τ*a +
      (ε*ScanUniform.cap L + a*ScanFreeze.cost τ ε (H τ * √(log L)) (1/τ+M*h/b) ξ) +
      2*(√72*√(a*log L)) ≤ shortBound τ b M K E N L a ε := by
  have hc : 0 ≤ bridgeCost τ K := by unfold bridgeCost ceiling H; positivity
  have h₁ : √(L/f₀)*M*τ*a + a*ScanFreeze.cost τ ε (H τ * √(log L)) (1/τ+M*h/b) ξ ≤
      (M*τ/√b + bridgeCost τ K)*(a*√L) := by
    have hlog : √(log L) ≤ √L :=
      sqrt_le_sqrt ((log_le_sub_one_of_pos (zero_lt_one.trans_le hL)).trans
        (sub_le_self _ zero_le_one))
    have hcost := (cost_bound hτ hb hs hε hu hξ).trans (mul_le_mul_of_nonneg_left hlog hc)
    calc
      _ ≤ √L/√b*M*τ*a + a*(bridgeCost τ K*√L) := by
        gcongr
        exact root_bound hL hb hf
      _ = _ := by ring
  have h₂ : ε*ScanUniform.cap L ≤ 5*(ε*√L) :=
    (mul_le_mul_of_nonneg_left (cap_le_sqrt hL) hε).trans_eq (by ring)
  have hm := (add_le_add h₁ h₂).trans
    (collect (by positivity) (by norm_num) (by positivity) (by positivity))
  rw [← add_mul a ε] at hm
  have he : 2*(E/√N)/√(width L) = 2*E/√(N*width L) := by rw [sqrt_mul hN]; ring
  unfold shortBound shortConst
  rw [he,add_assoc (2*E/_),add_assoc (2*E/_),← mul_assoc (2:ℝ),add_comm (ε*_),
    ← add_assoc (√(L/f₀)*M*τ*a)]
  refine add_le_add_right ?_ _
  exact (add_le_add_left hm _).trans (collect (by positivity) (by positivity)
    (by positivity) (by positivity))

theorem height_eq (τ L : ℝ) : ScanControl.height τ L = H τ * √(log L) := by
  rw [ScanControl.height,H,sqrt_mul (by norm_num : 0 ≤ (48:ℝ))]
  ring

variable {n m : ℕ} {p σ C x e δ Z : ℝ}

/-- Concrete sufficient bounds. The count envelope is C log m + x.
Only the two count inequalities concern the actual count m. -/
theorem accuracy (hτ : 0 < τ) (hb : 0 < b) (hf : b ≤ f₀) (hM : 0 ≤ M)
    (hV : 0 ≤ V) (hh : 0 ≤ h) (hs : h*M ≤ b) (hk : 0 ≤ K)
    (hL : 1 ≤ L) (hscale : L = n*h^3) (ha : a = 1/L^3)
    (hz : z ≤ 1) (hcount : |(m:ℝ)/(n*p)-1| ≤ z)
    (hξ : |fluct m σ (n*h*f₀) (n*p)| ≤ K*√(log L))
    (he : longBound τ b M K (C*log m+x) (n*h*f₀) L a V (tolerance τ b M h z) h ≤ e)
    (hd : shortBound τ b M K (C*log m+x) (n*h*f₀) L a (tolerance τ b M h z) ≤ δ)
    (hcap : ScanUniform.cap L + δ ≤ Z) :
    ScanControl.Accuracy n m h τ f₀ p σ C x b M V z (tolerance τ b M h z) e δ L Z a := by
  obtain ⟨hp,hu,hc,hw⟩ := tolerance_bounds hτ hb hM hh hs
    (show z ∈ Icc (0:ℝ) 1 from ⟨(abs_nonneg _).trans hcount,hz⟩)
  have ha' : 0 ≤ a := by rw [ha]; have := zero_lt_one.trans_le hL; positivity
  have hn : 0 ≤ (n:ℝ)*h*f₀ := mul_nonneg (by positivity) (hb.le.trans hf)
  refine ⟨hscale,ha,hb,hM,hcount,hc,hw,hcap,?_,?_⟩
  · dsimp only [ScanControl.modBound]
    rw [height_eq,← hscale]
    exact (long_bound hτ hb hf hM hV hh hk hp hL hξ a _ _).trans he
  dsimp only [ScanControl.modBound]
  rw [height_eq,← hscale]
  exact (short_bound hτ hb hf hM hs hk hp hu hL ha' hn hξ _).trans hd

/-- A simple scan envelope once the short increment error is small. -/
theorem cap_sufficient (hL : 1 ≤ L) (hd : δ ≤ 1) (hZ : 6*√L ≤ Z) :
    ScanUniform.cap L + δ ≤ Z := by
  have hl : 1 ≤ √L := by simpa using sqrt_le_sqrt hL
  linarith only [cap_le_sqrt hL,hd,hZ,hl]

/-- The relative tile-count bound can itself be obtained from the
absolute fluctuation bound. N = n h f₀, with f₀ ≤ A on this tile. -/
def relative (τ b A K L N : ℝ) := K*√(log L)/√N * (A/(τ*b))

theorem relative_count {A : ℝ} (hn : 0 < n) (hh : 0 < h) (hτ : 0 < τ) (hb : 0 < b)
    (hf : 0 < f₀) (hf' : f₀ ≤ A) (hp : h*τ*b ≤ p) (hσ : |σ| = 1)
    (hξ : |fluct m σ (n*h*f₀) (n*p)| ≤ K*√(log L)) :
    |(m:ℝ)/(n*p)-1| ≤ relative τ b A K L (n*h*f₀) := by
  let N : ℝ := n*h*f₀
  let P : ℝ := n*p
  have hN : 0 < N := by unfold N; positivity
  have hp' : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hP : 0 < P := by unfold P; positivity
  have hs := sqrt_pos.mpr hN
  have he : |(m:ℝ)/P-1| = |fluct m σ N P| / √N * (N/P) := by
    rw [show (m:ℝ)/P-1 = (m-P)/P by field_simp,fluct,abs_div,abs_div,
      abs_of_pos hP,abs_of_pos hs,abs_mul,hσ,one_mul,div_div,← sq,sq_sqrt hN.le]
    field_simp
  have hratio : N/P ≤ A/(τ*b) := by
    rw [div_le_div_iff₀ hP (by positivity)]
    have hi := mul_le_mul hf' hp (by positivity) (hf.le.trans hf')
    unfold N P
    linarith only [mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg n)]
  exact he.trans_le (mul_le_mul (div_le_div_of_nonneg_right hξ hs.le) hratio
    (div_nonneg hN.le hP.le) (div_nonneg ((abs_nonneg _).trans hξ) hs.le))

theorem tile_count {A y : ℝ} {f F : ℝ → ℝ} (Htile : ScanDensityClock.Tile f F y h τ)
    (hn : 0 < n) (hb : 0 < b) (hf : ∀ t ∈ Icc y (y+h*τ), b ≤ f t)
    (hA : f y ≤ A) (hσ : |σ| = 1)
    (hξ : |fluct m σ (n*h*f y) (n*ScanDensityClock.mass f y h τ)| ≤ K*√(log L)) :
    |(m:ℝ)/(n*ScanDensityClock.mass f y h τ)-1| ≤
      relative τ b A K L (n*h*f y) := by
  refine relative_count hn Htile.scale Htile.length hb Htile.start hA ?_ hσ hξ
  obtain ⟨u,hu,he⟩ := Htile.mean
  rw [he]
  exact mul_le_mul_of_nonneg_left (hf _ hu) (mul_nonneg Htile.scale.le Htile.length.le)

end OracleCount.Penalised.Extreme.Fast.ScanNumerical
