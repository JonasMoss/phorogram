module
public import GridH1.BandHoles

/-! Fix the error before choosing the ratios. No rate for the holes is needed. -/
open Set MeasureTheory Filter Real OracleCount.Dyadic
open scoped Classical Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridH1

structure BandRatios (a e J F Y Γ δ : ℝ) where
  L : ℝ
  μ : ℝ
  D : ℝ
  b : ℝ
  cap : ℝ
  large : 1 ≤ L
  share : 0 < μ
  energy : 0 < D
  fine : 0 < b
  small : 2*b^2 ≤ 1
  cap_pos : 0 < cap
  rank : 2*(|a| *(2*L^2+(2*L^2+1)/8)) ≤ cap*e
  dilute : Γ*(2*L^2) ≤ μ/2*D
  total : 2*(J/L) + cap*(F*(μ^(1/8:ℝ)+μ^(1/8:ℝ)) + 96*D*b/e^2*Y) ≤ δ

theorem band_ratios {a e J F Y Γ δ : ℝ} (he : 0 < e) (hd : 0 < δ) :
    Nonempty (BandRatios a e J F Y Γ δ) := by
  let L := max 1 (6*J/δ)
  have hl : 1 ≤ L := le_max_left _ _
  have lp : 0 < L := by linarith
  have one : 2*(J/L) ≤ δ/3 := by
    rw [← mul_div_assoc,div_le_iff₀ lp]
    linarith [(div_le_iff₀ hd).mp (show 6*J/δ ≤ L from le_max_right _ _)]
  let C := 1+2*(|a| *(2*L^2+(2*L^2+1)/8))/e
  have cp : 0 < C := by unfold C; positivity
  have t : Tendsto (fun x : ℝ => C*(F*(x^(1/8:ℝ)+x^(1/8:ℝ)))) (𝓝[>] 0) (𝓝 0) := by
    have p : Tendsto (fun x : ℝ => x^(1/8:ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Real.continuousAt_rpow_const (x := (0:ℝ)) (q := (1/8:ℝ))
        (Or.inr (by norm_num))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using ((p.add p).const_mul F).const_mul C
  obtain ⟨μ,mp,two⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and (t.eventually (gt_mem_nhds
    (show 0 < δ/3 by positivity)))).exists
  change 0 < μ at mp
  let D := max 1 (Γ*(2*L^2)/(μ/2))
  have dp : 0 < D := lt_max_of_lt_left one_pos
  have u : Tendsto (fun b : ℝ => C*(96*D*b/e^2*Y)) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun b : ℝ => C*(96*D*b/e^2*Y)) := by fun_prop
    simpa using (h.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  obtain ⟨b,bp,bs,three⟩ := ((show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin).and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).and
      (u.eventually (gt_mem_nhds (show 0 < δ/3 by positivity))))).exists
  change 0 < b at bp
  refine ⟨⟨L,μ,D,b,C,hl,mp,dp,bp,by nlinarith,cp,?_,?_,?_⟩⟩
  · unfold C
    rw [add_mul,div_mul_cancel₀ _ he.ne']
    linarith
  · rw [mul_comm (μ/2)]
    exact (div_le_iff₀ (by positivity : 0 < μ/2)).mp (le_max_right _ _)
  · linarith only [one,two,three]

namespace BandRatios
variable {a e J F Y Γ δ : ℝ} (p : BandRatios a e J F Y Γ δ)
  {N M n : ℕ} {T U w : ℝ}

theorem marked (he : 0 < e) (hw : 0 < w) (hn : width N ≤ 2*p.L^2*w)
    (hm : p.b^2*w ≤ width M) {g : ℝ → ℝ} {A B : ℝ} {O : Set ℝ}
    (hΓ : (∫ t in (0:ℝ)..1, g t ^ 2) = Γ) {f : ℝ → ℝ} (hf : Dens f g)
    (holes : ((holeCandidates N A B w (1/width M) O).card:ℝ)*width M ≤
      p.μ/2*p.b^2/(2*p.L^2)) :
    ((jumpCells g N M A B w (p.D*w) O).card:ℝ) ≤ p.μ*2^N ∧
    rankCap N a w (e*w) ≤ p.cap := by
  have lp : 0 < p.L := by linarith [p.large]
  have dp := p.energy
  have bp := p.fine
  have mp := p.share
  have dil := p.dilute
  have eq := width_mul N
  push_cast at eq
  constructor
  · refine (jumpCells_card hf (by positivity)).trans ?_
    rw [hΓ,← mul_le_mul_iff_left₀ (width_pos N),mul_assoc p.μ,eq,mul_one,add_mul]
    refine le_trans (b := p.μ/2+p.μ/2) (add_le_add ?_ ?_) (by linarith)
    · refine (mul_le_mul_of_nonneg_left hn (by positivity)).trans ?_
      have z := (mul_le_mul_of_nonneg_left hm (by positivity)).trans holes
      have z' := (le_div_iff₀ (by positivity : 0 < 2*p.L^2)).mp z
      apply le_of_mul_le_mul_right _ (show 0 < p.b^2 by positivity)
      linarith only [z']
    · have gp : 0 ≤ Γ := hΓ ▸ intervalIntegral.integral_nonneg_of_forall zero_le_one
        (fun _ => sq_nonneg _)
      refine (mul_le_mul_of_nonneg_left hn (by positivity)).trans ?_
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right dil hw.le]
  · unfold rankCap
    refine (Nat.floor_le (by have := width_pos N; positivity)).trans ?_
    rw [div_le_iff₀ (by positivity)]
    refine le_trans ?_ (show p.cap*e*w ≤ p.cap*(e*w) by ring_nf; exact le_rfl)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right p.rank hw.le)
    calc
      _ ≤ 2*(|a| *(2*p.L^2*w+(2*p.L^2*w+w)/8)) := by gcongr
      _ = _ := by ring

theorem cost (he : 0 < e) (hw : 0 < w) (ht : 0 < T)
    (hu : 0 < U) (eq : U^2*w = T)
    (hJ : 0 < J) (hF : 0 < F) (hY : 0 < Y)
    (hn : p.L^2*w ≤ width N) (hm : p.b^2*w ≤ width M) (hm' : width M ≤ 2*p.b^2*w)
    (logsmall : 1+log n ≤ p.μ^(1/8:ℝ)*U) (cap : rankCap N a w (e*w) ≤ p.cap) :
    2*(J*√(T/width N)) + rankCap N a w (e*w) *
      (F*sparseBudget n N T p.μ + 48*(p.D*w)*width M/(e*w)^2*(Y*√(T/width M))) ≤ δ*U := by
  have lp : 0 < p.L := by linarith [p.large]
  have dp := p.energy
  have bp := p.fine
  have mp := p.share
  have root (i : ℕ) (l : ℝ) (hl : 0 < l) (h : l^2*w ≤ width i) :
      √(T/width i) ≤ U/l := by
    rw [sqrt_le_left (by positivity),div_pow,div_le_div_iff₀ (width_pos i) (by positivity),← eq]
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg U)]
  have co := root N p.L lp hn
  have fi := root M p.b bp hm
  have sq : √T*√((2:ℝ)^N) ≤ U := by
    have z := width_mul N
    push_cast at z
    rw [← sqrt_mul ht.le,show T*2^N = T/width N by
      rw [eq_div_iff (width_pos N).ne',mul_assoc,z,mul_one]]
    exact co.trans (div_le_self hu.le p.large)
  have sp : sparseBudget n N T p.μ ≤ (p.μ^(1/8:ℝ)+p.μ^(1/8:ℝ))*U := by
    unfold sparseBudget
    linarith only [logsmall,mul_le_mul_of_nonneg_right sq (by positivity : 0 ≤ p.μ^(1/8:ℝ))]
  have fine : 48*(p.D*w)*width M/(e*w)^2*(Y*√(T/width M)) ≤ 96*p.D*p.b/e^2*Y*U := by
    calc
      _ ≤ 48*(p.D*w)*(2*p.b^2*w)/(e*w)^2*(Y*(U/p.b)) := by gcongr
      _ = _ := by field_simp; ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_right p.total hu.le)
  rw [add_mul, mul_assoc p.cap,add_mul, mul_assoc F,
    show 2*(J/p.L)*U = 2*(J*(U/p.L)) by ring]
  have := log_natCast_nonneg n
  have := width_pos M
  have := p.cap_pos
  unfold sparseBudget at *
  gcongr

end BandRatios
end OracleCount.GridH1
