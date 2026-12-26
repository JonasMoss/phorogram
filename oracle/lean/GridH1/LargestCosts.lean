module
public import GridH1.LargestScale
public import GridH1.TubeRuns

/-! Compare the finite tree and interior budgets to the critical site supply. -/
open Set MeasureTheory Filter Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridFine GridMiddle

variable {ε δ lam K P C u B A : ℝ}

theorem tree_cut (c : ℕ) (he : 0 < ε) (hu : 0 < u) (ha : 0 ≤ A) (hb : 0 < B) :
    ∃ (r : ℕ) (τ ρ : ℝ), 0 < τ ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      2*r*((2*(c:ℝ)+1)*(2*ρ)) ≤ u ∧
      ∀ᶠ x : ℝ in atTop, ∀ n N : ℕ, 1/x^150 ≤ width N → 1+log n ≤ τ*x^115 →
      B*(1+log n) + 2*(2*(c:ℝ)+1)*(A*√(x^80)*(3*√((2:ℝ)^(N+1-r)))) ≤ u*x^115*ε := by
  let F := 2*(2*(c:ℝ)+1)*A*3
  let b := u*ε/(2*(F+1))
  have fp : 0 ≤ F := by unfold F; positivity
  have bp : 0 < b := by unfold b; positivity
  have bnd : F*b ≤ u*ε/2 := by
    unfold b
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith [mul_pos hu he]
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt (2/b^2) (by norm_num : (1:ℝ)<2)
  let τ := u*ε/(2*B)
  let d := 2*(r:ℝ)*(2*c+1)*2
  have dp : 0 ≤ d := by unfold d; positivity
  refine ⟨r,τ,min 1 (u/(d+1)),by unfold τ; positivity,by positivity,min_le_left _ _,?_,?_⟩
  · have h := (le_div_iff₀ (by positivity : 0 < d+1)).mp (min_le_right 1 (u/(d+1)))
    have pos : 0 < min 1 (u/(d+1)) := by positivity
    unfold d at h pos
    linarith
  filter_upwards [grow ((2:ℝ)^r) (by decide : 0 < 150),eventually_gt_atTop 0]
    with x big xp n N w l
  have z := width_mul N
  push_cast at z
  have m : (2:ℝ)^N ≤ x^150 := by
    have h := (mul_le_mul_of_nonneg_left w (by positivity : 0 ≤ (2:ℝ)^N)).trans_eq z
    field_simp at h
    exact h
  have a1 : (2:ℝ)^(N+1-r)*2^r ≤ 2*x^150 := by
    rcases le_total r (N+1) with h|h
    · rw [← pow_add,Nat.sub_add_cancel h,pow_succ]
      linarith
    rw [Nat.sub_eq_zero_of_le h,pow_zero,one_mul]
    linarith [show 0 < x^150 by positivity]
  have sq : √((2:ℝ)^(N+1-r)) ≤ b*x^75 := by
    rw [sqrt_le_left (by positivity),mul_pow,← pow_mul,show (75:ℕ)*2 = 150 by decide]
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<2^r by positivity)
    exact a1.trans (by linarith only [mul_le_mul_of_nonneg_right ((div_lt_iff₀ (by positivity : 0 < b^2)).mp hr).le (show 0 ≤ x^150 by positivity)])
  have rt : √(x^80) = x^40 := by rw [show x^80 = (x^40)^2 by ring,sqrt_sq (by positivity)]
  rw [rt]
  have h1 : B*τ = u*ε/2 := by unfold τ; field_simp
  have h2 := mul_le_mul_of_nonneg_left l hb.le
  rw [← mul_assoc,h1] at h2
  calc
    _ ≤ u*ε/2*x^115 + 2*(2*(c:ℝ)+1)*(A*x^40*(3*(b*x^75))) := by gcongr
    _ = u*ε/2*x^115 + F*b*x^115 := by unfold F; ring
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right bnd (by positivity : 0 ≤ x^115)]

set_option maxHeartbeats 1200000 in
theorem site_cost (hd : 0 < δ) (hl : 0 < lam) (hk : 0 < K) (hp : 0 < P)
    (hc : 0 < C) (hu : 0 < u) (budget : 2*u*C*(6*K) ≤ δ*lam/K/2) :
    ∀ᶠ x : ℝ in atTop, ∀ (n G Q : ℕ) (R v H : ℝ), LargestScale n G Q x K R v H →
    ∀ (N r c : ℕ) (ρ : ℝ), width N ≤ 2*(1/x^150) → ρ ≤ 1 →
    2*r*((2*(c:ℝ)+1)*(2*ρ)) ≤ u →
    ∀ (Z D m k S : ℝ), 0 ≤ D → 0 ≤ m → 0 ≤ k → Z ≤ u*x^115 → D ≤ P*x^80 →
    m ≤ ρ*x^115 → k ≤ x^2 →
    S*(lam/G) ≤ (Z + 2*r*((2*(c:ℝ)+1)*(2*m))) * (C*tubeScale n (3*H) (width N)) +
      D*width N + (D+n/H)*(lam/G) + 2*Q*(m*k+D)*(lam/G) → S ≤ δ*x^272 := by
  let E := 2*P+(P+1)*lam+2*(1+P)*lam
  filter_upwards [eventually_gt_atTop 1,grow (E/(δ*lam/K/2)) (by decide : 0 < 9)]
    with x hx slack n G Q R v H s N r c ρ w small cut Z D m k S dp mp kp z d count trials sites
  have xp : 0 < x := by linarith
  have gp := (show 0 < x^319 by positivity).trans_le s.grid
  have hh := (show 0 < x^31 by positivity).trans_le s.radius
  have t : tubeScale n (3*H) (width N) ≤ 6*K/x^163 := by
    have sw : √(width N) ≤ 2/x^75 := by
      rw [sqrt_le_left (by positivity)]
      refine w.trans ?_
      field_simp; norm_num
    unfold tubeScale
    rw [s.size,show x^240 = (x^120)^2 by ring,sqrt_sq (by positivity)]
    calc
      _ ≤ 3*(K*x^32)/x^120*(2/x^75) := by gcongr; exact s.height
      _ = _ := by field_simp; ring
  have a : Z + 2*r*((2*(c:ℝ)+1)*(2*m)) ≤ 2*u*x^115 := by
    linarith only [z,mul_le_mul_of_nonneg_right cut (by positivity : 0 ≤ x^115),
      mul_le_mul_of_nonneg_left count (by positivity : 0 ≤ 2*(r:ℝ)*(2*c+1)*2)]
  have A1 : (Z+2*r*((2*(c:ℝ)+1)*(2*m))) * (C*tubeScale n (3*H) (width N)) ≤
      δ*lam/K/2/x^48 := by
    have nonneg : 0 ≤ tubeScale n (3*H) (width N) := by unfold tubeScale; positivity
    calc
      _ ≤ 2*u*x^115*(C*(6*K/x^163)) := by gcongr
      _ = 2*u*C*(6*K)/x^48 := by field_simp
      _ ≤ _ := by gcongr
  have g : lam/G ≤ lam/x^319 := by gcongr; exact s.grid
  have D1 : D ≤ P*x^209 := d.trans (by gcongr <;> first | exact hx.le | norm_num)
  have D2 : D ≤ P*x^117 := d.trans (by gcongr <;> first | exact hx.le | norm_num)
  have A2 : D*width N ≤ 2*P/x^57 := by
    have := width_pos N
    calc
      _ ≤ P*x^80*(2*(1/x^150)) := by gcongr
      _ = 2*P/x^70 := by field_simp
      _ ≤ _ := by gcongr <;> first | exact hx.le | norm_num
  have A3 : (D+n/H)*(lam/G) ≤ (P+1)*lam/x^57 := by
    have b : (n:ℝ)/H ≤ x^209 := by
      rw [s.size,div_le_iff₀ hh]
      exact le_trans (by ring_nf; exact le_rfl : x^240 ≤ x^209*x^31) (by gcongr; exact s.radius)
    calc
      _ ≤ (P*x^209+x^209)*(lam/x^319) := by gcongr
      _ = (P+1)*lam/x^110 := by field_simp
      _ ≤ _ := by gcongr <;> first | exact hx.le | norm_num
  have A4 : 2*Q*(m*k+D)*(lam/G) ≤ 2*(1+P)*lam/x^57 := by
    have m' := count.trans (mul_le_of_le_one_left (by positivity) small)
    have mk : m*k ≤ x^117 := (mul_le_mul m' trials kp (by positivity)).trans_eq (by ring)
    calc
      _ ≤ 2*x^145*(x^117+P*x^117)*(lam/x^319) := by gcongr; exact s.trials
      _ = _ := by field_simp
  have low : δ*lam/K/x^48 ≤ δ*x^272*(lam/G) := by
    calc
      _ = δ*x^272*(lam/(K*x^320)) := by field_simp
      _ ≤ _ := by gcongr; exact s.upper
  have tail : E/x^57 ≤ δ*lam/K/2/x^48 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right
      ((div_lt_iff₀ (by positivity : 0 < δ*lam/K/2)).mp slack).le (by positivity : 0 ≤ x^48)]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < lam/G)
  refine sites.trans (le_trans ?_ low)
  unfold E at tail
  simp only [add_div] at tail
  refine (add_le_add (add_le_add (add_le_add A1 A2) A3) A4).trans ?_
  rw [add_assoc,add_assoc,← add_assoc (2*P/x^57)]
  exact (add_le_add le_rfl tail).trans_eq (by ring)

end OracleCount.GridH1
