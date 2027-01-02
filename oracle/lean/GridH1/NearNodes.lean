module

public import GridH1.FittedTube

/-! Occupied dyadic leaves and all their ancestors, for points of small
empirical drift. The points may be sample observations or grid sites. -/
open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk

variable {f g : ℝ → ℝ} {lam : ℝ}

/-- A common integrable bound for the entire tree of approximate contacts
of any minimizer, including subsets selected after seeing the fit. -/
theorem grid_near_nodes (hf : PosDens f g lam) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (T : ℝ), 2 ≤ T → (n:ℝ) = T^3 →
    ∀ G N : ℕ, T ≤ G → 2 ≤ n*width N →
    ∃ Z : (Fin n → ℝ) → ℝ, Integrable Z (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ Z X) ∧
      (∫ X, Z X ∂iidLaw (densLaw f) n) ≤ A*√(T/width N) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ P, GridFit f X G P →
        ∀ S : Finset ℝ, (∀ x ∈ S, x ∈ Ioc (0:ℝ) 1 ∧ |drift X P x| ≤ √(n*width N)) →
        let W := S.image fun x => cellOf N (prim f x)
        (W.card:ℝ) ≤ Z X ∧ (nodes N W:ℝ) ≤ Z X := by
  have lp := hf.pos
  have hΓ : 0 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  let K := (4*(∫ x in (0:ℝ)..1, g x ^ 2)+4)/lam
  obtain ⟨A,ha,cells⟩ := curve_cells_all_near (show 0 ≤ K by unfold K; positivity)
  refine ⟨6*A,by positivity,?_⟩
  intro n T ht hn G N hg hN
  have tp : 0 < T := by linarith
  have np : (0:ℝ) < n := by rw [hn]; positivity
  obtain ⟨d,J,hd,hJ,hj⟩ := upper_scales ht hn
  have hs : Scales n T d J := ⟨hn,hd,fun j h => (hj j h).1,fun j h => (hj j h).2.1⟩
  have htd : T ≤ 2^d := by
    have h := (hj 0 (Nat.zero_le _)).2.2
    rw [Nat.add_zero,pow_zero,sqrt_one,div_one,sqrt_le_left tp.le,hn] at h
    have h1 : T*width d ≤ 1 := by
      refine le_of_mul_le_mul_left ?_ (show 0 < T^2 by positivity)
      linarith
    have h2 := width_mul d
    push_cast at h2
    exact le_of_mul_le_mul_right (by linarith) (width_pos d)
  have depth : N ≤ d+J := by
    by_contra! h
    exact (mul_lt_mul_of_pos_left (width_anti h) np).not_ge (hJ.trans hN)
  obtain ⟨Δ,hΔ,h0,int,mean,all⟩ := grid_cheap_all hf.toDens (by linarith) hn hg
  let D := fun X => Δ X/lam
  have dm : (∫ X, D X ∂iidLaw (densLaw f) n) ≤ K*T := by
    unfold D K
    rw [integral_div,div_mul_eq_mul_div]
    gcongr
  have dp (X) := div_nonneg (h0 X) lp.le
  obtain ⟨V,hv,k⟩ := cells n T d J (by linarith) htd hs hf D (hΔ.div_const _) dp (int.div_const _) dm
  have level (i) (hi : i ∈ Finset.range (N+1)) : i ≤ d+J :=
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans depth
  refine ⟨fun X => ∑ i ∈ Finset.range (N+1), V i X,
    integrable_finsetSum _ (fun i hi => (hv i (level i hi)).1),
    fun X => Finset.sum_nonneg fun i hi => (hv i (level i hi)).2.1 X,?_,?_⟩
  · rw [integral_finsetSum _ fun i hi => (hv i (level i hi)).1]
    refine (Finset.sum_le_sum fun i hi => (hv i (level i hi)).2.2).trans ?_
    have geom := geometric_sqrt (N+1)
    rw [pow_succ,sqrt_mul (by positivity)] at geom
    have eq : √(T/width N) = √T*√((2:ℝ)^N) := by
      rw [← sqrt_mul tp.le,div_eq_mul_one_div, width,← one_div_pow,one_div_one_div]
    rw [eq]
    simp_rw [← mul_assoc,← Finset.mul_sum]
    have h2 : √(2:ℝ) ≤ 2 := by rw [sqrt_le_iff]; norm_num
    calc
      _ ≤ A*√T*(3*(√((2:ℝ)^N)*2)) := by gcongr; exact geom.trans (by gcongr)
      _ = _ := by ring
  filter_upwards [k] with X kx P fit S good
  obtain ⟨U,hu,cheap⟩ := all X
  have loss := (mul_le_mul_of_nonneg_left (gridFit_lossOf hf.cont fit hu) np.le).trans cheap
  obtain ⟨v,ev,eq⟩ := fitted_drift_curve hf tp hn fit.1 X
  have e : HasEnergyOn v 0 1 (2*D X) := ev.mono le_rfl le_rfl
    ((div_le_div_of_nonneg_right loss lp.le).trans (by change D X ≤ _; linarith [dp X]))
  let Y := S.image (prim f)
  have hits (i) (hi : i ≤ N) : NearHits f X v Y i := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨⟨xl,xu⟩,small⟩ := good x hx
    refine ⟨⟨prim_zero.symm.trans_lt (hf.strict xl),(hf.mono xu).trans_eq hf.prim_one⟩,?_⟩
    rw [eq x ⟨xl.le,xu⟩]
    exact small.trans (sqrt_le_sqrt (mul_le_mul_of_nonneg_left (width_anti.antitone hi) np.le))
  have bound (i) (hi : i ≤ N) := kx v e Y i (hi.trans depth) (hits i hi)
  have ident : (S.image fun x => cellOf N (prim f x)) = Y.image (cellOf N) := by
    rw [show Y = S.image (prim f) from rfl,Finset.image_image]; rfl
  dsimp only
  rw [ident,nodes_cellOf N Y (fun y hy => (hits N le_rfl y hy).1.1),Nat.cast_sum]
  refine ⟨(bound N le_rfl).trans (Finset.single_le_sum (f := fun i => V i X)
    (fun i hi => (hv i (level i hi)).2.1 X) (Finset.mem_range.mpr (Nat.lt_succ_self _))),?_⟩
  exact Finset.sum_le_sum fun i hi => bound i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

end OracleCount.GridH1
