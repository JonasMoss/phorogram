module
public import GridH1.CappedCells
public import GridH1.SparseLimit
public import GridH1.BandHoles

/-! Uniform probability bound for capped first-row sites.
The drift and small-denominator certificates use the same height H. -/
open Set MeasureTheory Filter Real OracleCount.Dyadic
open scoped Classical ENNReal
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk

variable {f g : ℝ → ℝ} {lam M A B a c K δ ε : ℝ} {O : Set ℝ}

/-- Simultaneously for every grid fit and every selected subset of the
capped row having drift at most H. -/
def CappedSites (f : ℝ → ℝ) (A B : ℝ) (O : Set ℝ) (c K : ℝ)
    {n : ℕ} (X : Fin n → ℝ) (G : ℕ) (T H δ : ℝ) : Prop :=
  ∀ P, GridFit f X G P → ∀ S : Finset ℕ,
    (∀ i ∈ S, CappedSite X P G A B O c T ((n:ℝ)/G) K H i) →
    (∀ i ∈ S, |drift X P ((i:ℝ)/G)| ≤ H) → (S.card:ℝ) ≤ δ*(H*G/T)

private theorem capped_depth {n G : ℕ} {T H : ℝ} (hl : lam ≤ 1)
    (ht : 1 ≤ T) (hn : (n:ℝ) = T^3) (tg : T ≤ G) (hp : 0 ≤ H) (hu : H ≤ T) :
    ∃ N, (2:ℝ)^N ≤ T ∧ lam/G ≤ width N ∧ H^2 ≤ n*width N ∧
      T*width N ≤ 2 ∧ T ≤ 2*√(T/width N) := by
  have tp : 0 < T := by linarith
  have gp := tp.trans_le tg
  obtain ⟨N,lo,hi⟩ := band_depth (by positivity : 0 < 1/T) ((div_le_one tp).mpr ht)
  have wp := width_pos N
  have lb := (div_le_iff₀ tp).mp lo
  have cap : T*width N ≤ 2 := by
    rw [← le_div_iff₀' tp]
    convert hi using 1
    ring
  refine ⟨N,?_,?_,?_,cap,?_⟩
  · have t := width_mul N
    push_cast at t
    exact le_of_mul_le_mul_right (by linarith only [lb,t]) wp
  · refine le_trans ?_ lo; gcongr
  · calc
      _ ≤ T^2 := by gcongr
      _ = T^3*(1/T) := by field_simp
      _ ≤ _ := by rw [hn]; gcongr
  · rw [← div_le_iff₀' (by norm_num : (0:ℝ)<2)]
    apply le_sqrt_of_sq_le
    rw [le_div_iff₀ wp]
    nlinarith only [mul_le_mul_of_nonneg_left cap tp.le,tp]

set_option maxHeartbeats 800000 in
/-- The original occupation radius suffices for this row. All constants
precede the sample size, grid and drift radius. -/
theorem capped_sites_probability (hf : PosDens f g lam)
    (cap : ∀ x ∈ Icc (0:ℝ) 1, f x ≤ M)
    (hc : OracleCount.Calm g a A B O) (ha : a ≠ 0) (hA : 0 < A) (hB : B < 1)
    (hk : 0 ≤ K) (hc₀ : 0 ≤ c) (hd : 0 < δ) (he : 0 < ε) :
    ∃ C : ℝ, 64 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ (G : ℕ) (T H : ℝ),
      (n:ℝ) = T^3 → (n:ℝ)^(3/4:ℝ) ≤ G → G ≤ n^2 →
      C*(1+log n) ≤ H → H ≤ T → (n:ℝ)^2 ≤ H^5*G → 16*M*((n:ℝ)/G) ≤ H →
      (iidLaw (densLaw f) n).real {X | ¬ CappedSites f A B O c K X G T H δ} ≤ ε := by
  have := hf.prob
  obtain ⟨η,ep,sparse⟩ := grid_sparse_limit hf cap hd (half_pos he)
  let F := 4*(∫ x in (0:ℝ)..1, g x ^ 2)+4
  have fp : 0 < F := by
    have nn : 0 ≤ ∫ x in (0:ℝ)..1, g x ^ 2 :=
      intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _
    unfold F; positivity
  let D := F/(ε/2)
  have dp : 0 < D := by unfold D; positivity
  obtain ⟨C,hC,cells⟩ := capped_cells_log hf cap hc ha hA.le hB hk hc₀ D (half_pos ep)
  have grow : Tendsto (fun n : ℕ => (n:ℝ)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  refine ⟨C,hC,?_⟩
  filter_upwards [sparse,grow.eventually_ge_atTop C,eventually_gt_atTop 0]
    with n count big hn0 G T H hn gl gu lg hu h5 rate
  have te : T = (n:ℝ)^(1/3:ℝ) := by
    apply (Odd.strictMono_pow (by decide : Odd 3)).injective
    change T^3 = ((n:ℝ)^(1/3:ℝ))^3
    rw [← hn,← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have ct : C ≤ T := big.trans_eq te.symm
  have ht : 1 ≤ T := by linarith
  have tp : 0 < T := by linarith
  have tg : T ≤ G := te.trans_le
    ((rpow_le_rpow_of_exponent_le (by exact_mod_cast hn0 : (1:ℝ) ≤ n) (by norm_num)).trans gl)
  have gp : 0 < G := by exact_mod_cast tp.trans_le tg
  have hh : 2 ≤ H := by nlinarith [log_natCast_nonneg n]
  obtain ⟨N,depth,sp,rad,top,tu⟩ := capped_depth hf.lam_le_one ht hn tg (by linarith : 0 ≤ H) hu
  have event := count G N T H hn gl gu hh h5 rate sp rad top
  obtain ⟨Y,_,py,iy,mean,cheap⟩ := grid_cheap_all hf.toDens ht hn tg
  have tail : (iidLaw (densLaw f) n).real {X | D*T ≤ Y X} ≤ ε/2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < D*T)
    refine (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ py) iy (D*T)).trans (mean.trans_eq ?_)
    change F*T = D*T*(ε/2)
    unfold D
    field_simp
  have budget := (measureReal_union_le _ _).trans (add_le_add event tail)
  refine le_trans ?_ (budget.trans_eq (by ring))
  refine measureReal_mono ?_
  intro X fail
  by_contra good
  obtain ⟨sx,yx⟩ := not_or.mp good
  have few := not_not.mp sx
  apply fail
  intro P fit S sites drift
  have valid (i) (hi : i ∈ S) : 0 < i ∧ i < G := by
    have loc := (sites i hi).1
    have ig := (div_lt_one (by positivity : (0:ℝ) < G)).mp (loc.2.trans_lt hB)
    exact ⟨Nat.pos_of_ne_zero fun e => by simp [e] at loc; linarith [loc.1],by exact_mod_cast ig⟩
  obtain ⟨V,part,b⟩ := cheap X
  have loss := (mul_le_mul_of_nonneg_left (gridFit_lossOf hf.cont fit part)
    (Nat.cast_nonneg n)).trans (b.trans (not_le.mp yx).le)
  refine few P fit S valid drift ((cells fit gp gu ct hn depth lg loss sites).trans ?_)
  linarith only [mul_le_mul_of_nonneg_left tu ep.le]

end OracleCount.GridH1
