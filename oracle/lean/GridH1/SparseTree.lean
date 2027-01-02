module

public import GridH1.RecursiveSites
public import GridH1.CellBudget

/-! Sparse trees contain few grid sites, uniformly over minimizers.
All geometric parameters can be chosen before the exceptional event. -/
open Set MeasureTheory Filter Real OracleCount.Dyadic
open scoped Classical ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk

variable {f g : ℝ → ℝ} {lam M : ℝ}

def SparseTree (f : ℝ → ℝ) {n : ℕ} (X : Fin n → ℝ) (G N : ℕ) (H b m : ℝ) : Prop :=
  ∀ P, GridFit f X G P → ∀ S : Finset ℕ, (∀ i ∈ S, 0 < i ∧ i < G) →
    (∀ i ∈ S, |drift X P ((i:ℝ)/G)| ≤ H) →
    (nodes N (S.image fun i => cellOf N (gridTime f G i)):ℝ) ≤ b → (S.card:ℝ) ≤ m

private theorem sparse_cost {n N G r : ℕ} {T U C H K δ η Z E L m : ℝ}
    (hn : (n:ℝ) = T^3) (ht : 0 < T) (hg : 0 < G) (lp : 0 < lam)
    (hh : 0 < H) (hc : 0 < C) (hk : 0 < K) (hd : 0 < δ)
    (hu : U = √(T/width N)) (tu : T ≤ 2*U)
    (node : 16*4^r*η ≤ δ*lam/(18*C))
    (energy : 96*(3/4)^r*K ≤ δ*lam/(18*C))
    (noise : Z ≤ δ*lam/(18*C)*U)
    (small : E ≤ K*T) (discard : K*T+L ≤ δ/2*(H*G/T))
    (occ : m*(lam/G) ≤
      (Z + 16*4^r*(η*U) + 48*(3/4)^r*E)*(C*tubeScale n (3*H) (width N)) +
      (E+L)*(lam/G)) : m ≤ δ*(H*G/T) := by
  have hw := width_pos N
  have up : 0 ≤ U := hu.symm ▸ sqrt_nonneg _
  have scale : U*tubeScale n (3*H) (width N) = 3*H/T := by
    rw [hu,tubeScale,hn,sqrt_div ht.le,show T^3 = T^2*T by ring,
      sqrt_mul (sq_nonneg _),sqrt_sq ht.le]
    field_simp
  have e : 48*(3/4)^r*E ≤ δ*lam/(18*C)*U := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right energy up)
    linarith only [mul_le_mul_of_nonneg_left
      (small.trans (mul_le_mul_of_nonneg_left tu hk.le))
      (by positivity : (0:ℝ) ≤ (3/4)^r)]
  have a : Z+16*4^r*(η*U)+48*(3/4)^r*E ≤ 3*(δ*lam/(18*C))*U := by
    linarith only [noise,mul_le_mul_of_nonneg_right node up,e]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < lam/G)
  refine occ.trans ((add_le_add (mul_le_mul_of_nonneg_right a (by unfold tubeScale; positivity))
    (mul_le_mul_of_nonneg_right ((add_le_add small le_rfl).trans discard) (by positivity))).trans_eq ?_)
  rw [show 3*(δ*lam/(18*C))*U*(C*tubeScale n (3*H) (width N)) =
      3*(δ*lam/(18*C))*C*(U*tubeScale n (3*H) (width N)) by ring,scale]
  field_simp
  ring

private theorem tail_budget {n : ℕ} {V : (Fin n → ℝ) → ℝ}
    (vi : Integrable V (iidLaw (densLaw f) n)) (vp : ∀ X, 0 ≤ V X)
    {b ε : ℝ} (hb : 0 < b) (mean : (∫ X, V X ∂iidLaw (densLaw f) n) ≤ b*ε) :
    (iidLaw (densLaw f) n).real {X | b ≤ V X} ≤ ε := by
  apply le_of_mul_le_mul_left _ hb
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ vp) vi b).trans mean

/-- For any site and probability budgets, a sufficiently small fraction of
the natural node scale suffices. No rate assumption on that fraction. -/
theorem grid_sparse_tree (hf : PosDens f g lam) (bound : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∃ η K : ℝ, 0 < η ∧ 0 < K ∧ ∀ (n G N : ℕ) (T H : ℝ), 1 ≤ T → (n:ℝ) = T^3 →
      T ≤ G → G ≤ n^2 → 1 ≤ H → 16*M*((n:ℝ)/G) ≤ H → lam/G ≤ width N →
      T ≤ 2*√(T/width N) → 1/(n:ℝ) ≤ ε/3 → 1+log n ≤ η*√(T/width N) →
      K*T + countDiscard n H ≤ δ/2*(H*G/T) →
      (iidLaw (densLaw f) n).real
        {X | ¬ SparseTree f X G N H (η*√(T/width N)) (δ*(H*G/T))} ≤ ε := by
  have := hf.prob
  obtain ⟨C,B,hc,hb,tree⟩ := occupation_recursive
  have cp : 0 < C := by linarith
  have lp := hf.pos
  let F := 4*(∫ x in (0:ℝ)..1, g x ^ 2)+4
  have fp : 0 < F := by
    have : 0 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
    unfold F; positivity
  let K := F/(lam*(ε/3))
  have kp : 0 < K := by unfold K; positivity
  let a := δ*lam/(18*C)
  have ap : 0 < a := by unfold a; positivity
  obtain ⟨r,hr⟩ : ∃ r : ℕ, 96*(3/4)^r*K ≤ a := by
    have t : Tendsto (fun r : ℕ => 96*(3/4:ℝ)^r*K) atTop (nhds (96*0*K)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _).mul_const _
    rw [mul_zero,zero_mul] at t
    exact (t.eventually_le_const ap).exists
  let η := min (a/(16*4^r)) (a*(ε/3)/B)
  refine ⟨η,K,by unfold η; positivity,kp,?_⟩
  intro n G N T H ht hn hg up hh size spacing tu tiny lg disc
  have tp : 0 < T := by linarith
  have np : 0 < n := by exact_mod_cast (show (0:ℝ) < n by rw [hn]; positivity)
  have gp : 0 < G := by exact_mod_cast tp.trans_le hg
  have hp : 0 < H := by linarith
  let U := √(T/width N)
  have hw := width_pos N
  have pu : 0 < U := by unfold U; positivity
  obtain ⟨A,ba,ok⟩ := grid_cell_budget hf bound np gp up size
  obtain ⟨Y,_,py,iy,by',cheap⟩ := grid_cheap_all hf.toDens ht hn hg
  obtain ⟨Z,iz,pz,bz,event⟩ := tree n N np (3*H) (by linarith) hf.toDens
  have ytail := tail_budget iy py (by positivity : 0 < K*T*lam)
    (ε := ε/3) (by
      refine by'.trans_eq ?_
      change F*T = K*T*lam*(ε/3)
      unfold K; field_simp)
  have ztail := tail_budget iz pz (show 0 < a*U by positivity) (ε := ε/3) (by
    refine bz.trans ((mul_le_mul_of_nonneg_left lg hb.le).trans ?_)
    have t : η*B ≤ a*(ε/3) := (le_div_iff₀ hb).mp (min_le_right _ _)
    linarith only [mul_le_mul_of_nonneg_right t pu.le])
  have bad := (measureReal_union_le _ _).trans
    (add_le_add (ba.trans tiny) ((measureReal_union_le _ _).trans (add_le_add ytail ztail)))
  refine le_trans ?_ (bad.trans_eq (by ring))
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [event] with X treeX
  intro fail
  by_contra out
  obtain ⟨xa,other⟩ := not_or.mp out
  obtain ⟨xy,xz⟩ := not_or.mp other
  have ey : Y X ≤ K*T*lam := (not_le.mp xy).le
  have ez : Z X ≤ a*U := (not_le.mp xz).le
  apply fail
  intro P fit S valid hit small
  obtain ⟨V,part,b⟩ := cheap X
  have energy : n*lossOf f X P/lam ≤ K*T := (div_le_iff₀ lp).mpr
    ((mul_le_mul_of_nonneg_left (gridFit_lossOf hf.cont fit part) (Nat.cast_nonneg n)).trans
      (b.trans ey))
  have node : 16*4^r*η ≤ a := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have mesh : n*(lam/G) ≤ H := by
    have lm := (hf.low 0).trans (bound 0 ⟨le_rfl,zero_le_one⟩)
    rw [show n*(lam/G) = lam*(n/G) by ring]
    exact (mul_le_mul_of_nonneg_right (by linarith : lam ≤ 16*M) (by positivity)).trans size
  refine sparse_cost hn tp gp lp hp cp kp hd rfl tu node hr ez energy disc ?_
  refine (recursive_sites hf tp hn gp fit hh mesh spacing valid hit (ok X xa) hc treeX r).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_right
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left small (by positivity))) le_rfl)
    (by unfold tubeScale; positivity)) le_rfl

end OracleCount.GridH1
