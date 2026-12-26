module
public import GridH1.StrictPhaseTail

/-! Nonresonant site counts with a fixed per-bin allowance. -/
open MeasureTheory Set Real Filter
open scoped Classical ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridFine GridGeneral
variable {f g : ℝ → ℝ} {lam A B a : ℝ}

theorem unmergeable_seq_le_twice {n G m : ℕ} {X : Fin n → ℝ} {P : Bins} {s : ℕ → ℕ}
    (hf : Continuous f) (fit : GridFit f X G P) (hs : Unmergeable f X P)
    (seq : GridSeq P G m s) : m ≤ 2*occupied X P + 1 := by
  refine seq_le_twice seq (gridFit_pos fit) X ?_
  intro l x r p q
  by_contra! h
  have hl : l < x := (fit.1.proper _ p).2.1
  have hr : x < r := (fit.1.proper _ q).2.1
  have eq := empty_join hf X hl hr (le_antisymm h.1 (mass_nonneg X _ _))
    (le_antisymm h.2 (mass_nonneg X _ _))
  rw [bin_gain hf hl hr] at eq
  exact (div_pos (mul_pos (sub_pos.mpr (hl.trans hr)) (hs _ _ _ p q))
    (mul_pos (sub_pos.mpr hl) (sub_pos.mpr hr))).ne eq.symm

def NonresonantBound (f g : ℝ → ℝ) (A B a : ℝ) {n : ℕ} (X : Fin n → ℝ)
    (G Q : ℕ) (h H C δ : ℝ) : Prop :=
  ∀ P, GridFit f X G P → Unmergeable f X P → ∀ m s, GridSeq P G m s →
    (∑ i ∈ (fullIndices X G m s).filter (fun i =>
      ¬ BadHeight h Q (binRate X G (s i) (s (i+1)))),
      ((slopeSites X P g A B a G (s i) (s (i+1)) Q H).card:ℝ)) ≤
      Q*(C*m+δ*gridOrder n G)

private theorem phase_log {C ε : ℝ} (cp : 0 < C) (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ G : ℕ, (n:ℝ)^(3/4:ℝ) ≤ G →
      C*(1+log n)*(n:ℝ)^(1/3:ℝ) ≤ ε*gridOrder n G := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^(1/24:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (25*C/ε), eventually_gt_atTop 0] with n h1 hn G hG
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h2 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have lg := log_le_rpow_div hn'.le (by norm_num : (0:ℝ)<1/24)
  have ll : 1+log n ≤ 25*(n:ℝ)^(1/24:ℝ) :=
    by linarith [one_le_rpow h2 (by norm_num : (0:ℝ) ≤ 1/24)]
  rw [div_le_iff₀ ep] at h1
  calc
    _ ≤ C*(25*(n:ℝ)^(1/24:ℝ))*(n:ℝ)^(1/3:ℝ) := by gcongr
    _ = 25*C*((n:ℝ)^(1/24:ℝ)*(n:ℝ)^(1/3:ℝ)) := by ring
    _ ≤ (n:ℝ)^(1/24:ℝ)*ε*((n:ℝ)^(1/24:ℝ)*(n:ℝ)^(1/3:ℝ)) := by gcongr
    _ = ε*((n:ℝ)^(4/15:ℝ)*((n:ℝ)^(3/4:ℝ))^(1/5:ℝ)) := by
      rw [mul_comm _ ε,mul_assoc,← rpow_mul hn'.le,← rpow_add hn',← rpow_add hn',← rpow_add hn']
      norm_num
    _ ≤ _ := by unfold gridOrder; gcongr

private theorem phase_ready {hi : ℝ} (hp : 0 < lam) (hl : lam ≤ hi) :
    ∃ c T : ℝ, 1 < c ∧ 1 ≤ T ∧ ∀ d : Walker, Clock d.τ d.n d.G lam hi →
    0 < d.Q → (d.σ = 1 ∨ d.σ = -1) → 0 < d.h → d.h ≤ 1/4 → 32 ≤ d.h*d.Q →
    1 ≤ d.h*√((d.Q:ℝ)/((d.n:ℝ)/d.G)) → T ≤ √((d.n:ℝ)/d.G)*√(d.Q:ℝ) →
    d.a ≤ √((d.n:ℝ)/d.G)*√(d.Q:ℝ) → d.c = ENNReal.ofReal c → PhaseReady d lam hi := by
  obtain ⟨c,T,hc,hT,h⟩ := arithmetic_reward lam hi hp hl
  refine ⟨c,T,hc,hT,?_⟩
  intro d clk hq hσ hh hh' h32 hμ ht ha he
  have good := fun v => h d v clk hq hσ hh hh' h32 hμ ht ha he
  refine ⟨good 0 ?_,good⟩
  rintro ⟨q,p,hq1,_,hp,hbad⟩
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq1
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  rw [zero_mul,zero_sub,abs_neg,abs_of_nonneg (Nat.cast_nonneg p)] at hbad
  have hge := h32.trans (le_mul_of_one_le_left (by linarith) hq')
  exact (lt_div_iff₀ (by linarith)).mp hbad |>.not_ge
    (hge.trans (le_mul_of_one_le_left (by linarith) hp'))

set_option maxHeartbeats 2000000 in
theorem strict_nonresonant_probability (hf : PosDens f g lam) (hB : B ≤ 1) (ha : a ≠ 0)
    {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∃ C T : ℝ, 0 < C ∧ 1 ≤ T ∧ ∀ᶠ n : ℕ in atTop, ∀ G Q : ℕ,
    (n:ℝ)^(3/4:ℝ) ≤ G → G ≤ n^2 → 0 < Q → ∀ h H : ℝ, 0 < h → h ≤ 1/4 →
    32 ≤ h*Q → 1 ≤ h*√((Q:ℝ)/((n:ℝ)/G)) → T ≤ H → H = √((n:ℝ)/G)*√(Q:ℝ) →
    h ≤ |a|/4*(n/(G:ℝ)^2*(Q:ℝ)^2) →
    (iidLaw (densLaw f) n).real {X | ¬ NonresonantBound f g A B a X G Q h H C δ} ≤ ε := by
  have := hf.prob
  obtain ⟨hi,sp⟩ := hf.spot
  obtain ⟨c,T,hc,ht,ready⟩ := phase_ready hf.pos ((hf.low 0).trans (sp.upper 0 ⟨le_rfl,zero_le_one⟩))
  obtain ⟨J,jp,reward⟩ := strict_rewarded_bound c hc
  let β := δ*ε/(4*J)
  have bp : 0<β := by unfold β; positivity
  obtain ⟨F,fp,tail⟩ := strict_phase_tail hf β bp
  let L := 4*(∫ x in (0:ℝ)..1, g x^2)+4
  have lp : 0<L := by
    have h : 0 ≤ ∫ x in (0:ℝ)..1, g x^2 :=
      intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
    unfold L; linarith
  let C := 2*J*(1+F)+6
  refine ⟨C,T,by unfold C; positivity,ht,?_⟩
  filter_upwards [tail,phase_log (show 0 < 2*J+2*J*F+2*L by positivity)
    (show 0<δ*ε/2 by positivity),eventually_gt_atTop 0] with n lev lg hn G Q hg up qp h H hp h4 h32 hμ htH eq bound
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have nt : 1 ≤ (n:ℝ)^(1/3:ℝ) := one_le_rpow hn1 (by norm_num)
  have tg : (n:ℝ)^(1/3:ℝ) ≤ G := (rpow_le_rpow_of_exponent_le hn1 (by norm_num)).trans hg
  have gp : 0<G := by exact_mod_cast (show 0 < (G:ℝ) by linarith)
  let d : Walker := ⟨gridTime f G,n,G,Q,H,h,if 0 < a then 1 else -1, ENNReal.ofReal c⟩
  have rd := ready d (gridClock hf sp.upper hn gp) qp (by simp only [d]; split <;> simp)
    hp h4 h32 hμ (htH.trans_eq eq) eq.le rfl
  obtain ⟨Z,zi,zp,zm,za⟩ := reward hf d rd rfl up rfl (wideEligible g A B a G)
  obtain ⟨U,ui,u0,um,ua⟩ := lev G hg up
  obtain ⟨D,_,d0,di,de,da⟩ := grid_cheap_all hf.toDens nt (cube_scale n).2.1 tg
  let V (X : Fin n → ℝ) := 2*Z X + (2*J*Q)*U X + (2*(Q:ℝ))*D X
  have vi : Integrable V (iidLaw (densLaw f) n) :=
    ((zi.const_mul _).add (ui.const_mul _)).add (di.const_mul _)
  have vp (X) : 0 ≤ V X := by
    have := zp X
    have := d0 X
    have := u0 X
    unfold V; positivity
  have vm : ∫ X, V X ∂iidLaw (densLaw f) n ≤ Q*(δ*gridOrder n G)*ε := by
    unfold V
    have zi2 : Integrable (fun X : Fin n → ℝ => 2*Z X + (2*J*Q)*U X) (iidLaw (densLaw f) n) :=
      (zi.const_mul _).add (ui.const_mul _)
    rw [integral_add zi2 (di.const_mul _),
      integral_add (zi.const_mul _) (ui.const_mul _),integral_const_mul,integral_const_mul,
      integral_const_mul]
    change (∫ X, Z X ∂iidLaw (densLaw f) n) ≤ J*Q*(1+log n) at zm
    change (∫ X, D X ∂iidLaw (densLaw f) n) ≤ L*(n:ℝ)^(1/3:ℝ) at de
    have := log_natCast_nonneg n
    have h1 := zm.trans (le_mul_of_one_le_right (by positivity) nt)
    have h2 := mul_le_mul_of_nonneg_left um (by positivity : 0 ≤ 2*J*Q)
    have h3 := mul_le_mul_of_nonneg_left (de.trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right lp.le
      (by linarith : 1 ≤ 1+log n)) (by positivity))) (by positivity : 0 ≤ 2*(Q:ℝ))
    have h5 : 2*J*β=δ*ε/2 := by unfold β; field_simp; ring
    linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left (lg G hg) (Nat.cast_nonneg Q),
      congrArg (fun z : ℝ => z*Q*gridOrder n G) h5]
  refine le_trans ?_ (le_of_mul_le_mul_left ((mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ vp) vi (Q*(δ*gridOrder n G))).trans vm) (by unfold gridOrder; positivity))
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [za,ua,hf.reg n,offTimes_ae hf.toDens n G] with X hz hu reg off fail
  by_contra notbig
  have small : V X < Q*(δ*gridOrder n G) := not_le.mp notbig
  apply fail
  intro P fit strict m s seq
  obtain ⟨P',hp',hy⟩ := da X
  have loss := (mul_le_mul_of_nonneg_left (gridFit_lossOf hf.cont fit hp')
    (Nat.cast_nonneg n)).trans hy
  let sel := fun u v => ¬BadHeight h Q (binRate X G u v)
  have ag : Agrees f d.G d.τ 0 G := fun _ _ _ => rfl
  have hloc (u v) (ok : wideEligible g A B a G u v) : 0 ≤ u ∧ v ≤ G :=
    ⟨Nat.zero_le _,by exact_mod_cast (div_le_one (by positivity)).mp (ok.2.1.trans hB)⟩
  have sites := slope_rewarded_selected (b := H/4) sel hf.toDens rd.zero ag eq reg.mem
    (off.counted hf.toDens) seq fit hloc (by change 4*(H/4) ≤ H; linarith)
  rw [show 4*(H/4)=H by ring] at sites
  have pay := hz P strict m s seq (fun i im ok => safe_of_slope (d := d)
    hf.toDens fit hn gp qp ha rfl bound (seq.mem i im) ok.1.2.2)
  refine le_trans ?_ (sites.trans (show _ ≤ (Q:ℝ)*(C*m + δ*gridOrder n G) from ?_))
  · apply le_of_eq
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp only [Finset.mem_filter,sel,d]
  have h1 := pay true
  have h2 := pay false
  unfold phaseEligible at h1 h2
  dsimp only [d,sel,V,C] at h1 h2 small ⊢
  linarith only [h1,h2,small,mul_le_mul_of_nonneg_left (hu P fit strict m s seq)
    (by positivity : 0≤2*J*Q),mul_le_mul_of_nonneg_left loss (by positivity : 0≤2*(Q:ℝ))]

end OracleCount.GridH1
