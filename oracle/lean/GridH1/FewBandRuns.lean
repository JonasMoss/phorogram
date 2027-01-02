module
public import GridH1.BandRatios

/-! A vanishing fraction of the critical number of runs. -/
open Set MeasureTheory Filter Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridFine GridMiddle

def FewBandRuns {n : ℕ} (f g : ℝ → ℝ) (A B : ℝ) (O : Set ℝ) (X : Fin n → ℝ)
    (G : ℕ) (C R v w H m₀ : ℝ) : Prop :=
  ∀ P, GridFit f X G P → ∀ m s, GridSeq P G m s → ∀ S : Finset ℕ,
    (∀ x ∈ S, ∃ i, BandSite X P G m s A B C R v w H O i x) →
    ∃ (I : Finset ℕ) (V : ℕ → Finset ℕ), S = I.biUnion V ∧
      (∀ j ∈ I, RunSelection g A B O X P G w H 0 (V j)) ∧ (I.card:ℝ) ≤ m₀

variable {f g : ℝ → ℝ} {A B lo hi lam a e : ℝ} {O : Set ℝ}

theorem few_band_runs (hf : PosDens f g lam) (spot : Spot f lo hi A B)
    (hA : 0 < A) (hB : B < 1) (calm : OracleCount.Calm g a A B O) (he : 0 < e)
    {ε δ : ℝ} (hε : 0 < ε) (hd : 0 < δ) :
    ∃ L Z τ : ℝ, 0 < L ∧ 0 < Z ∧ 0 < τ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ (T U : ℝ) (G Q : ℕ), 2 ≤ T → (n:ℝ) = T^3 → 2*T ≤ G → G ≤ n^2 → 0 < Q →
    ∀ C R v w H : ℝ, 0 < w → w < τ → 0 < U → U^2*w = T → 1+log n ≤ τ*U →
    Z ≤ n*w → 2*(Q:ℝ)/G ≤ w → Z ≤ H → H^2 = (n:ℝ)/G*Q →
    (∀ N, width N ≤ L*w → BandGeometry n G N a C R v (e*w) w H) →
    (iidLaw (densLaw f) n).real {X | ¬ FewBandRuns f g A B O X G C R v w H (δ*U)} ≤ ε := by
  obtain ⟨q,T₀,C₀,J,F,Y,Z,_,_,ht₀,_,hj,hf',hy,hz,prob⟩ := jump_visits_probability hf spot hA hB
  let Γ := ∫ t in (0:ℝ)..1, g t ^ 2
  obtain ⟨p⟩ := band_ratios (J := J/ε) (F := F/ε) (Y := Y/ε) (Γ := Γ) (a := a) he hd
  have lp : 0 < p.L := by linarith [p.large]
  have bp := p.fine
  have mp := p.share
  obtain ⟨ρ,rp,hole⟩ := holes_vanish O A B
    (show 0 < p.μ/2*p.b^2/(2*p.L^2) by positivity)
  let L := 2*p.L^2
  have large : 1 ≤ p.L^2 := one_le_pow₀ p.large
  have zp : 0 < T₀ := by linarith
  refine ⟨L,max T₀ (Z/p.b^2),min (min ρ 1/(L+1)) (p.μ^(1/8:ℝ)),
    by unfold L; positivity,by positivity,by unfold L; positivity,?_⟩
  filter_upwards [prob ε hε,eventually_gt_atTop 0] with n pr hn T U G Q ht eq hg up hq
    C R v w H hw small hu scale logsm nw span hh hsq geom
  have gp : 0 < G := by exact_mod_cast (show (0:ℝ) < G by linarith)
  have tiny := (lt_div_iff₀ (show 0 < L+1 by unfold L; positivity)).mp (lt_min_iff.mp small).1
  obtain ⟨leρ,le1⟩ := lt_min_iff.mp tiny
  unfold L at leρ le1
  have fine := mul_le_mul_of_nonneg_right p.small hw.le
  have coarse := mul_le_mul_of_nonneg_right large hw.le
  obtain ⟨N,nl,nu⟩ := band_depth (by positivity : 0 < p.L^2*w) (by linarith)
  obtain ⟨M,ml,mu⟩ := band_depth (by positivity : 0 < p.b^2*w) (by linarith)
  rw [← mul_assoc] at nu mu
  have nm : N ≤ M := by
    by_contra! h
    linarith [width_anti h]
  have hz' : Z ≤ n*width M := by
    have z := (div_le_iff₀ (by positivity : 0 < p.b^2)).mp (max_le_iff.mp nw).2
    linarith only [z,mul_le_mul_of_nonneg_left ml (Nat.cast_nonneg n)]
  obtain ⟨count,cap⟩ := p.marked he hw nu ml rfl hf.toDens
    (hole N M w (by linarith))
  have cost := p.cost he hw (by linarith : 0 < T) hu scale (by positivity) (by positivity)
    (by positivity) nl ml mu (logsm.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hu.le)) cap
  have dp := p.energy
  have bad := pr T G N M Q ht eq hg up nm hz' hq w H hw span (max_le_iff.mp hh).1 hsq
    O (p.D*w) p.μ (by positivity) mp count
  have := hf.prob
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)) bad
  intro X fail ev
  apply fail
  intro P fit m s seq S sites
  have bg := geom N nu
  obtain ⟨I,V,cov,sel,num⟩ := fitted_run_cover bg seq fit calm gp hA sites
  refine ⟨I,V,cov,sel,num.trans (le_trans ?_ cost)⟩
  refine add_le_add (mul_le_mul_of_nonneg_left (ev.band.cells P fit) (by norm_num))
    ((fittedCharge_split bg seq fit hf.toDens calm hn gp hA nm (by positivity : 0 < p.D*w)).trans ?_)
  have := width_pos M
  exact mul_le_mul_of_nonneg_left (add_le_add (ev.coarse P fit)
    (mul_le_mul_of_nonneg_left (ev.fine P fit) (by positivity))) (by unfold rankCap; positivity)

end OracleCount.GridH1
