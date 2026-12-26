module

public import GridH1.GridTube
public import GridH1.VisitBound
public import GridH1.StepTotal
public import GridCounts.Strip

/-! From fitted drift on the original grid to occupation near positive knots. -/
open MeasureTheory Set Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk

variable {n G N c : ℕ} {S : Finset ℕ} {f g : ℝ → ℝ} {lam T H M a : ℝ}
  {X : Fin n → ℝ} {P : Bins} {allowed : ℝ → Prop}

theorem gridTime_separated (hf : PosDens f g lam) (hg : 0 < G) (hs : ∀ i ∈ S, i < G) :
    SeparatedTimes S (gridTime f G) (lam/G) := by
  have hp := hf.pos
  have gap (i j : ℕ) (lt : i < j) : gridTime f G i + lam/G ≤ gridTime f G j := by
    have h : (i:ℝ)+1 ≤ j := by exact_mod_cast lt
    have e : 1/(G:ℝ) ≤ (j:ℝ)/G - (i:ℝ)/G := by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have t := (mul_le_mul_of_nonneg_left e hp.le).trans
      (hf.mass_ge (by linarith [show 0 < 1/(G:ℝ) by positivity] : (i:ℝ)/G ≤ (j:ℝ)/G))
    unfold gridTime
    rw [mul_one_div] at t
    linarith
  refine ⟨by positivity,fun i _ => ?_,fun i hi => (gap i G (hs i hi)).trans ?_,
    fun i _ j _ => gap i j⟩
  · exact prim_zero.symm.le.trans (hf.mono (by positivity))
  · simp [gridTime,div_self (by positivity : (G:ℝ) ≠ 0),hf.prim_one]

theorem fitted_drift_curve (hf : PosDens f g lam) (ht : 0 < T) (hn : (n:ℝ) = T^3)
    (part : PartitionOn allowed P) (X : Fin n → ℝ) :
    ∃ v, HasEnergyOn v 0 1 (n*lossOf f X P/lam) ∧ ∀ x ∈ Icc (0:ℝ) 1,
      before (times f X) (prim f x) - n*prim f x - √(n:ℝ)*v (prim f x) = drift X P x := by
  obtain ⟨_,spot⟩ := hf.spot
  refine ⟨fun t => curve f X P T 0 1 (T*t)/√T,?_,?_⟩
  · have hu := spot.curve_energy (X := X) hf.toDens ht hn part le_rfl zero_le_one le_rfl
    rw [prim_zero,hf.prim_one,mul_zero,mul_one,show (∫ z in (0:ℝ)..1, (histogram X P z - f z)^2) = lossOf f X P from part.histLoss_cont X hf.cont] at hu
    have hu' : HasEnergyOn (curve f X P T 0 1) 0 (0+T) (n*lossOf f X P/lam) := by simpa using hu
    simpa using hu'.rescale ht 0
  intro x hx
  have hn0 : (0:ℝ) < n := by rw [hn]; positivity
  have e : √(n:ℝ) = T*√T := by
    rw [hn,show T^3 = T^2*T by ring,sqrt_mul (sq_nonneg _),sqrt_sq ht.le]
  simp only
  rw [before_times hf X (by exact_mod_cast hn0),spot.curve_eq hf.toDens ht hx,drift,e]
  have : √T ≠ 0 := (sqrt_pos.mpr ht).ne'
  rw [hn]
  field_simp
  ring

private theorem cell_close {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : x-y ≤ c*width N) : cellOf N x ≤ cellOf N y + c := by
  have t := mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤ 2^N)
  rw [mul_assoc,show width N * 2^N = 1 by unfold width; rw [← mul_pow]; norm_num,mul_one] at t
  have u : (cellOf N x:ℝ) < (cellOf N y:ℝ)+c+1 := by
    linarith [(cellOf_spec (N := N) hx).1,(cellOf_spec (N := N) hy).2]
  exact Nat.lt_succ_iff.mp (by exact_mod_cast u)

theorem anchor_cover (hf : PosDens f g lam) (spot : Spot f lam M 0 1)
    (part : PartitionOn allowed P) {Q : Finset ℝ} (hq : Q ⊆ posKnots P)
    (hg : 0 < G) (hs : ∀ i ∈ S, i < G)
    (near : ∀ i ∈ S, ∃ y ∈ Q, |(i:ℝ)/G-y| ≤ a) (scale : M*a+lam/G ≤ c*width N) :
    ∃ W : Finset ℕ, (∀ l ∈ W, l < 2^N) ∧ W.card ≤ (2*c+1)*Q.card ∧
      (∀ l ∈ W, ∃ y ∈ (posKnots P).image (prim f), l ≤ cellOf N y+c ∧ cellOf N y ≤ l+c) ∧
      ∀ i ∈ S, ∀ x ∈ Ioc (gridTime f G i) (gridTime f G i+lam/G), cellOf N x ∈ W := by
  let p l := ∃ y ∈ Q, l ≤ cellOf N (prim f y)+c ∧ cellOf N (prim f y) ≤ l+c
  let W := (Finset.range (2^N)).filter p
  refine ⟨W,fun l hl => Finset.mem_range.mp (Finset.mem_filter.mp hl).1,?_,?_,?_⟩
  · have sub : W ⊆ (Finset.range (2*c+1) ×ˢ Q).image
        (fun z => cellOf N (prim f z.2)+z.1-c) := by
      intro l hl
      obtain ⟨y,hy,b,d⟩ := (Finset.mem_filter.mp hl).2
      refine Finset.mem_image.mpr ⟨(l+c-cellOf N (prim f y),y),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),hy⟩,?_⟩
      dsimp
      omega
    exact ((Finset.card_le_card sub).trans Finset.card_image_le).trans_eq (by simp)
  · intro l hl
    obtain ⟨y,hy,b,d⟩ := (Finset.mem_filter.mp hl).2
    exact ⟨_,Finset.mem_image_of_mem _ (hq hy),b,d⟩
  intro i hi x hx
  have sep := gridTime_separated hf hg hs
  have xp := (sep.start i hi).trans_lt hx.1
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (cellOf_lt xp (hx.2.trans (sep.stop i hi))),?_⟩
  obtain ⟨y,hy,dist⟩ := near i hi
  have ym := posKnots_mem part (hq hy)
  have yp := hf.strict ym.1
  rw [prim_zero] at yp
  have ix : (i:ℝ)/G ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast (hs i hi).le)
  have mp : 0 ≤ M := (hf.fpos 0).le.trans (spot.upper 0 ⟨le_rfl,zero_le_one⟩)
  have b := mul_le_mul_of_nonneg_left dist mp
  have diff : |gridTime f G i - prim f y| ≤ M*a := by
    unfold gridTime
    rcases le_total ((i:ℝ)/G) y with e|e
    · rw [abs_of_nonpos (sub_nonpos.mpr (hf.mono e))]
      rw [abs_of_nonpos (sub_nonpos.mpr e)] at b
      linarith [(spot.time hf.cont zero_le_one (by positivity) e ym.2).2]
    rw [abs_of_nonneg (sub_nonneg.mpr (hf.mono e))]
    rw [abs_of_nonneg (sub_nonneg.mpr e)] at b
    linarith [(spot.time hf.cont zero_le_one ym.1.le e ix).2]
  rw [abs_le] at diff
  exact ⟨y,hy,cell_close xp yp (by linarith [hx.2]),cell_close yp xp (by linarith [hx.1,hx.2])⟩

/-- Uniform over minimizers, selected grid sites and their anchor knots.
Only the grid, tube radius and dyadic parameters are fixed in advance. -/
theorem grid_tube_near_knots (hf : PosDens f g lam) :
    ∃ C B A K M : ℝ, 1 ≤ C ∧ 0 < B ∧ 0 ≤ A ∧ 0 < K ∧ 0 < M ∧
    ∀ (n : ℕ) (T : ℝ), 2 ≤ T → (n:ℝ) = T^3 → ∀ G : ℕ, T ≤ G →
    ∀ (N r c : ℕ) (H : ℝ), 2 ≤ n*width N → 1 ≤ H → n*(lam/G) ≤ H →
    ∃ D Z : (Fin n → ℝ) → ℝ, Integrable D (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ D X) ∧
      (∫ X, D X ∂iidLaw (densLaw f) n) ≤ K*T ∧
      Integrable Z (iidLaw (densLaw f) n) ∧ (∀ X, 0 ≤ Z X) ∧
      (∫ X, Z X ∂iidLaw (densLaw f) n) ≤ B*(1+log n) +
        2*(2*(c:ℝ)+1)*(A*√T*(3*√((2:ℝ)^(N+1-r)))) ∧
      ∀ᵐ X ∂iidLaw (densLaw f) n, ∀ P, GridFit f X G P → (n:ℝ)*lossOf f X P ≤ D X ∧
        ∀ Q ⊆ posKnots P, ∀ a : ℝ, M*a+lam/G ≤ c*width N →
        ∀ S : Finset ℕ, (∀ i ∈ S, i < G) → (∀ i ∈ S, ∃ y ∈ Q, |(i:ℝ)/G-y| ≤ a) →
        (∀ i ∈ S, |drift X P ((i:ℝ)/G)| ≤ H) →
        (S.card:ℝ)*(lam/G) ≤
          (Z X + 2*r*((2*(c:ℝ)+1)*Q.card)) * (C*tubeScale n (3*H) (width N)) +
          D X*width N + (D X+n/H)*(lam/G) := by
  have lp := hf.pos
  obtain ⟨M,spot⟩ := hf.spot
  have hΓ : 0 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
  let K := (4*(∫ x in (0:ℝ)..1, g x ^ 2)+4)/lam
  have kp : 0 < K := by unfold K; positivity
  obtain ⟨C,B,A,hc,hb,ha,tree⟩ := occupation_near_knots kp.le
  refine ⟨C,B,A,K,M,hc,hb,ha,kp,(hf.fpos 0).trans_le (spot.upper 0 ⟨le_rfl,zero_le_one⟩),?_⟩
  intro n T hT hn G hG N r c H hN hh mesh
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
  refine ⟨D,Z,int.div_const _,dp,dm,iz,pz,bz,?_⟩
  filter_upwards [ev,hf.reg n] with X treeX reg P fit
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
  obtain ⟨L,sub,good,bound⟩ := (gridTime_separated hf hg valid).volume_bound
    rfl hh mesh e hits vw cover
  have t := treeX u eu _ knots L (fun l hl => vw l (sub hl))
    (fun l hl => nw l (sub hl)) (fun _ => v) good
  have lc : (L.card:ℝ) ≤ (2*(c:ℝ)+1)*Q.card := by
    exact_mod_cast (Finset.card_le_card sub).trans cw
  have cp : 0 < C := by linarith
  have hp : 0 < H := by linarith
  refine bound.trans (add_le_add (add_le_add (t.trans ?_) le_rfl) le_rfl)
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left lc
    (by positivity))) (by unfold tubeScale; positivity)

end OracleCount.GridH1
