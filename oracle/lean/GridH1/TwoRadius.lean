module
public import GridH1.InteriorCells
public import GridH1.ProbeBudget

/-! Site count on flat runs with separate drift and swing radii.
The number of runs and the subdivision depths can be chosen after the
density, site budget and failure budget have fixed the constants. -/
open Set MeasureTheory Filter Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridMiddle

def TwoRadiusRuns (f g : ℝ → ℝ) (A B : ℝ) (O : Set ℝ) {n : ℕ} (X : Fin n → ℝ)
    (G : ℕ) (w H R m z : ℝ) : Prop :=
  ∀ P, GridFit f X G P → ∀ S : Finset ℕ, (∀ i ∈ S, 0 < i ∧ i < G) →
    (∀ i ∈ S, |drift X P ((i:ℝ)/G)| ≤ H) →
    ∀ (I : Finset ℕ) (V : ℕ → Finset ℕ), S = I.biUnion V →
    (∀ j ∈ I, RunSelection g A B O X P G w R 0 (V j)) →
    (I.card:ℝ) ≤ m → (S.card:ℝ) ≤ z

variable {f g : ℝ → ℝ} {lam M A B : ℝ} {O : Set ℝ}

structure RunScales (n G N j D Q c : ℕ) (lam M η C K R₀ T H R w e L m : ℝ) : Prop where
  hq : 0 < Q
  hw : 0 < w
  he : 0 < e
  large : R₀ ≤ R
  le : H ≤ R
  sq : R^2 = (n:ℝ)/G*Q
  ratio : 1 ≤ L
  size : n*width N ≤ L*R^2
  short : width N ≤ lam*w
  energy : n*(e*width N) ≤ (R/2)^2
  log : 1+Real.log n ≤ √(T/width N)
  mesh : lam/G ≤ width (N+j)
  rad : H^2 ≤ n*width (N+j)
  cap : T*width (N+j) ≤ 2
  edgeMesh : lam/G ≤ width D
  edgeRad : H^2 ≤ n*width D
  edgeCap : T*width D ≤ 2
  cover : M*(2*Q/G) ≤ c*width (N+j)
  edgeCover : M*(2*w) ≤ c*width D
  few : (2*(c:ℝ)+1)*(2*m) ≤ η*√(T/width D)
  cost : (2*c+1:ℝ)*(C*(1+Real.log (2*(L+6)+3))*√(T/width N)) +
    (2:ℝ)^j*(K*T/e) ≤ η*√(T/width (N+j))

set_option maxHeartbeats 900000 in
theorem grid_two_radius_runs (hf : PosDens f g lam) (spot : Spot f lam M 0 1)
    (hA : 0 < A) (hB : B < 1) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∃ η C K R₀ : ℝ, 0 < η ∧ 1 ≤ C ∧ 0 < K ∧ 1 ≤ R₀ ∧
    ∀ᶠ n : ℕ in atTop, ∀ (G N j D Q c : ℕ) (T H R w e L m : ℝ),
      2 ≤ T → (n:ℝ) = T^3 → T ≤ G → (n:ℝ)^(3/4:ℝ) ≤ G → G ≤ n^2 →
      2 ≤ H → (n:ℝ)^2 ≤ H^5*G → 16*M*((n:ℝ)/G) ≤ H →
      RunScales n G N j D Q c lam M η C K R₀ T H R w e L m →
      (iidLaw (densLaw f) n).real
        {X | ¬ TwoRadiusRuns f g A B O X G w H R m (δ*(H*G/T))} ≤ ε := by
  have := hf.prob
  have lp := hf.pos
  have ep : 0 < ε/4 := by positivity
  obtain ⟨η,hη,sparse⟩ := grid_sparse_limit hf spot.upper (half_pos hd) ep
  obtain ⟨C,R₀,hc,rp,marks⟩ := grid_probe_budget hf spot.upper ep
  let F := 4*(∫ x in (0:ℝ)..1, g x ^ 2)+4
  have fp : 0 < F := by
    have nn : 0 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
    unfold F; positivity
  let K := F/(ε/4)/lam
  have kp : 0 < K := by unfold K; positivity
  refine ⟨η,C,K,R₀,hη,hc,kp,rp,?_⟩
  filter_upwards [sparse,eventually_gt_atTop 0] with n sp np G N j D Q c T H R w e L m
    ht hn tg gl up hh h5 rate s
  have tp : 0 < T := by linarith
  have gp : 0 < G := by exact_mod_cast tp.trans_le tg
  have hr : 0 < R := by linarith [s.le]
  have basic := sp G D T H hn gl up hh h5 rate s.edgeMesh s.edgeRad s.edgeCap
  have refined := sp G (N+j) T H hn gl up hh h5 rate s.mesh s.rad s.cap
  have rad := s.rad.trans (mul_le_mul_of_nonneg_left
    (width_anti.antitone (Nat.le_add_right N j)) (Nat.cast_nonneg n))
  have scan := marks n G Q N T H R L ht hn tg s.log (by nlinarith)
    (le_sqrt_of_sq_le rad) s.large s.sq s.ratio s.size
  obtain ⟨Y,_,py,iy,mean,cheap⟩ := grid_cheap_all hf.toDens (by linarith) hn tg
  have tail : (iidLaw (densLaw f) n).real {X | K*T*lam ≤ Y X} ≤ ε/4 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < K*T*lam)
    refine (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ py) iy _).trans (mean.trans_eq ?_)
    change F*T = K*T*lam*(ε/4)
    unfold K
    field_simp
  have a := (measureReal_union_le _ _).trans (add_le_add basic refined)
  have b := (measureReal_union_le _ _).trans (add_le_add scan tail)
  have u := (measureReal_union_le _ _).trans (add_le_add a b)
  refine le_trans ?_ (u.trans_eq (by ring))
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [hf.reg n] with X reg
  intro bad
  by_contra good
  obtain ⟨u₁,u₂⟩ := not_or.mp good
  obtain ⟨ed,fi⟩ := not_or.mp u₁
  obtain ⟨sc,small⟩ := not_or.mp u₂
  have edge := not_not.mp ed
  have fine := not_not.mp fi
  have probes := not_not.mp sc
  apply bad
  intro P fit S valid hit I V cov sel few
  obtain ⟨B',part,z⟩ := cheap X
  have loss : n*lossOf f X P/lam ≤ K*T := (div_le_iff₀ lp).mpr
    ((mul_le_mul_of_nonneg_left (gridFit_lossOf hf.cont fit part)
      (Nat.cast_nonneg n)).trans (z.trans (not_le.mp small).le))
  obtain ⟨v,en,curve⟩ := fitted_drift_curve hf tp hn fit.1 X
  rw [show δ*(H*G/T) = δ/2*(H*G/T) + δ/2*(H*G/T) by ring]
  refine edge.runs hf spot fit gp hA hB ?_ valid hit cov sel s.edgeCover (le_trans ?_ s.few)
  · intro U vu hu inside
    apply fine P fit U vu hu
    have cnt := interior_cells hf spot.upper fit (fun i => (reg.mem i).1.le) np gp s.hq hr
      s.hw s.short en s.he s.energy curve s.cover s.le vu hu inside
      (fun F sub => probes P fit F (fun i hi => vu i (sub hi)) (fun i hi => hu i (sub hi)))
    refine cnt.trans (le_trans ?_ s.cost)
    have := s.he
    gcongr
  · gcongr

end OracleCount.GridH1
