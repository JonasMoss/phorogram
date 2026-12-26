module

public import GridH1.RefinedLeaves
public import GridH1.TubeRuns

/-! A second dyadic depth absorbs the failed coarse leaves in broad windows. -/
open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridMiddle
variable {f g : ℝ → ℝ} {lam : ℝ}

/-- Uniform over minimizers, selected grid sites and their anchor knots.
Only the grid, tube radius and dyadic parameters are fixed in advance. -/
theorem grid_tube_near_knots_refined (hf : PosDens f g lam) :
    ∃ C B A K M C' B' : ℝ, 1 ≤ C ∧ 0 < B ∧ 0 ≤ A ∧ 0 < K ∧ 0 < M ∧ 1 ≤ C' ∧ 0 < B' ∧
    ∀ (n : ℕ) (T : ℝ), 2 ≤ T → (n:ℝ) = T^3 → ∀ G : ℕ, T ≤ G →
    ∀ (N R r c : ℕ) (H : ℝ), N ≤ R → 2 ≤ n*width N → 1 ≤ H → n*(lam/G) ≤ H →
    ∃ D Z Z' : (Fin n → ℝ) → ℝ, Integrable D (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ D X) ∧
      (∫ X, D X ∂iidLaw (densLaw f) n) ≤ K*T ∧
      Integrable Z (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ Z X) ∧
      (∫ X, Z X ∂iidLaw (densLaw f) n) ≤ B*(1+log n) +
        2*(2*(c:ℝ)+1)*(A*√T*(3*√((2:ℝ)^(N+1-r)))) ∧
      Integrable Z' (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ Z' X) ∧
      (∫ X, Z' X ∂iidLaw (densLaw f) n) ≤ B'*(1+log n) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ P, GridFit f X G P → (n:ℝ)*lossOf f X P ≤ D X ∧
        ∀ Q ⊆ posKnots P, ∀ a : ℝ, M*a+lam/G ≤ c*width N →
        ∀ S : Finset ℕ, (∀ i ∈ S, i < G) → (∀ i ∈ S, ∃ y ∈ Q, |(i:ℝ)/G-y| ≤ a) →
        (∀ i ∈ S, |drift X P ((i:ℝ)/G)| ≤ H) →
        (S.card:ℝ)*(lam/G) ≤
          (Z X + 2*r*((2*(c:ℝ)+1)*Q.card)) * (C*tubeScale n (3*H) (width N)) +
          (D X*width R + (Z' X + 2*((R:ℝ)+1)*(2:ℝ)^(R-N)*D X)*
      (C'*tubeScale n (3*H) (width R))) + (D X+n/H)*(lam/G) := by
  have lp := hf.pos
  obtain ⟨M,spot⟩ := hf.spot
  have hΓ : 0 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  let K := (4*(∫ x in (0:ℝ)..1, g x ^ 2)+4)/lam
  have kp : 0 < K := by unfold K; positivity
  obtain ⟨C,B,A,hc,hb,ha,tree⟩ := occupation_near_knots kp.le
  obtain ⟨C',B',hc',hb',fine⟩ := occupation_tree
  refine ⟨C,B,A,K,M,C',B',hc,hb,ha,kp,(hf.fpos 0).trans_le (spot.upper 0 ⟨le_rfl,zero_le_one⟩),hc',hb',?_⟩
  intro n T hT hn G hG N R r c H nr hN hh mesh
  have ht : 0 < T := by linarith
  have hg : 0 < G := by exact_mod_cast ht.trans_le hG
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  obtain ⟨d,J,hd,hJ,hj⟩ := upper_scales hT hn
  have hs : Scales n T d J := ⟨hn,hd,fun j h => (hj j h).1,fun j h => (hj j h).2.1⟩
  have hTd : T ≤ 2^d := by
    have h := (hj 0 (Nat.zero_le _)).2.2
    rw [Nat.add_zero,pow_zero,sqrt_one,div_one,sqrt_le_left ht.le,hn] at h
    have h1 : T*width d ≤ 1 := by
      refine le_of_mul_le_mul_left ?_ (show 0 < T^2 by positivity)
      linarith
    have h2 := width_mul d
    push_cast at h2
    exact le_of_mul_le_mul_right (by linarith) (width_pos d)
  have depth : N ≤ d+J := by
    by_contra! h
    exact (mul_lt_mul_of_pos_left (width_anti h) hn0).not_ge (hJ.trans hN)
  obtain ⟨Δ,hΔ,h0,int,mean,all⟩ := grid_cheap_all hf.toDens (by linarith) hn hG
  let D := fun X => Δ X/lam
  have dm : (∫ X, D X ∂iidLaw (densLaw f) n) ≤ K*T := by
    unfold D K
    rw [integral_div,div_mul_eq_mul_div]
    gcongr
  have dp (X) := div_nonneg (h0 X) lp.le
  obtain ⟨Z,iz,pz,bz,ev⟩ := tree n T d J N r c (3*H) (by exact_mod_cast hn0)
    (by linarith) hTd hs depth (by linarith) hf D (hΔ.div_const _) dp (int.div_const _) dm
  obtain ⟨Z',iz',pz',bz',ev'⟩ := fine n R (by exact_mod_cast hn0) (3*H) (by linarith) hf.toDens
  refine ⟨D,Z,Z',int.div_const _,dp,dm,iz,pz,bz,iz',pz',bz',?_⟩
  filter_upwards [ev,ev',hf.reg n] with X treeX fineX reg P fit
  obtain ⟨U,hu,cheap⟩ := all X
  have loss := (mul_le_mul_of_nonneg_left (gridFit_lossOf hf.cont fit hu) hn0.le).trans cheap
  refine ⟨loss.trans (le_div_self (h0 X) lp hf.lam_le_one),?_⟩
  intro Q hq a scale S valid near hit
  obtain ⟨u,eu,knots⟩ := pos_knots hf reg.mem ht hn fit.1 (h0 X) loss
  obtain ⟨v,ev,eq⟩ := fitted_drift_curve hf ht hn fit.1 X
  have e : HasEnergyOn v 0 1 (D X) := ev.mono le_rfl le_rfl (div_le_div_of_nonneg_right loss lp.le)
  obtain ⟨W,vw,cw,nw,cover⟩ := anchor_cover hf spot fit.1 hq hg valid near scale
  have hits (i) (hi : i ∈ S) : |before (times f X) (gridTime f G i) -
      n*gridTime f G i - √(n:ℝ)*v (gridTime f G i)| ≤ H := by
    unfold gridTime
    rw [eq _ ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast (valid i hi).le)⟩]
    exact hit i hi
  obtain ⟨L,sub,good,bound⟩ := (gridTime_separated hf hg valid).refined_volume_bound
    rfl hh mesh e hits vw cover nr hc' (fun V vd en => fineX V vd (fun _ => v) en)
  have t := treeX u eu _ knots L (fun l hl => vw l (sub hl))
    (fun l hl => nw l (sub hl)) (fun _ => v) good
  have lc : (L.card:ℝ) ≤ (2*(c:ℝ)+1)*Q.card := by
    exact_mod_cast (Finset.card_le_card sub).trans cw
  have cp : 0 < C := by linarith
  have hp : 0 < H := by linarith
  refine bound.trans (add_le_add (add_le_add (t.trans ?_) le_rfl) le_rfl)
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left lc
    (by positivity))) (by unfold tubeScale; positivity)

/-- A single triple of random bounds works for every family of selected runs
and every minimizer. The interior event is supplied separately. -/
theorem grid_tube_runs_refined {lam : ℝ} (hf : PosDens f g lam) :
    ∃ C B A K M C' B' : ℝ, 1 ≤ C ∧ 0 < B ∧ 0 ≤ A ∧ 0 < K ∧ 0 < M ∧ 1 ≤ C' ∧ 0 < B' ∧
    ∀ (n : ℕ) (T : ℝ), 2 ≤ T → (n:ℝ) = T^3 → ∀ G : ℕ, T ≤ G →
    ∀ (N R r c : ℕ) (H : ℝ), N ≤ R → 2 ≤ n*width N → 1 ≤ H → n*(lam/G) ≤ H →
    ∃ D Z Z' : (Fin n → ℝ) → ℝ, Integrable D (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ D X) ∧
      (∫ X, D X ∂iidLaw (densLaw f) n) ≤ K*T ∧
      Integrable Z (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ Z X) ∧
      (∫ X, Z X ∂iidLaw (densLaw f) n) ≤ B*(1+log n) +
        2*(2*(c:ℝ)+1)*(A*√T*(3*√((2:ℝ)^(N+1-r)))) ∧
      Integrable Z' (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ Z' X) ∧
      (∫ X, Z' X ∂iidLaw (densLaw f) n) ≤ B'*(1+log n) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ (L R₀ w : ℝ) (O : Set ℝ) (Q k : ℕ),
        0 < L → R₀ < 1 → M*(2*w)+lam/G ≤ c*width N →
        RunInteriors f g L R₀ O X G Q k w H →
        ∀ P, GridFit f X G P → ∀ (I : Finset ℕ) (S : ℕ → Finset ℕ),
        (∀ j ∈ I, RunSelection g L R₀ O X P G w H 0 (S j)) →
        ((I.biUnion S).card:ℝ)*(lam/G) ≤
          (Z X + 2*r*((2*(c:ℝ)+1)*(2*I.card))) * (C*tubeScale n (3*H) (width N)) +
          (D X*width R + (Z' X + 2*((R:ℝ)+1)*(2:ℝ)^(R-N)*D X)*
      (C'*tubeScale n (3*H) (width R))) + (D X+n/H)*(lam/G) +
          2*Q*(I.card*(k:ℝ) + D X)*(lam/G) := by
  obtain ⟨C,B,A,K,M,C',B',hc,hb,ha,hk,hm,hc',hb',grid⟩ := grid_tube_near_knots_refined hf
  refine ⟨C,B,A,K,M,C',B',hc,hb,ha,hk,hm,hc',hb',?_⟩
  intro n T ht hn G hG N R r c H nr depth hh mesh
  obtain ⟨D,Z,Z',i,p,b,j,q,e,j',q',e',ev⟩ := grid n T ht hn G hG N R r c H nr depth hh mesh
  refine ⟨D,Z,Z',i,p,b,j,q,e,j',q',e',?_⟩
  filter_upwards [ev] with X gx L R₀ w O Q k hl hr scale inside P fit I S sel
  have hg : 0 < G := by exact_mod_cast (show (0:ℝ) < G by linarith)
  have cp : 0 < C := by linarith
  have hp : 0 < H := by linarith
  have lp := hf.pos
  let cost (m : ℝ) := (Z X + 2*r*((2*(c:ℝ)+1)*m)) * (C*tubeScale n (3*H) (width N)) +
    (D X*width R + (Z' X + 2*((R:ℝ)+1)*(2:ℝ)^(R-N)*D X)*
      (C'*tubeScale n (3*H) (width R))) + (D X+n/H)*(lam/G)
  have mono : Monotone cost := by
    intro x y h
    unfold cost tubeScale
    gcongr
  refine le_trans (inside.tube_visits hg hl hr fit (by positivity) mono
    (fun Y hy => (gx P fit).2 Y hy (2*w) scale) I S sel) ?_
  have loss := (gx P fit).1
  unfold cost
  gcongr

end OracleCount.GridH1
