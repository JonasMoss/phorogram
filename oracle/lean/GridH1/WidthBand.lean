module

public import GridH1.PhysicalBand

/-! A single physical-width criterion for all denominator bands. -/
open Set MeasureTheory Filter Real OracleCount.Dyadic
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridH1
open SharpRisk GridMiddle GridFine

variable {f g : ℝ → ℝ} {lam M A B a lo hi : ℝ} {O : Set ℝ}
  {n G : ℕ} {J K L D T w r R τ : ℝ}

/-- The chord and depth bounds both follow from the smallness of
`n*w^3 = (T*w)^3`, even when the auxiliary radius is minimal. -/
private theorem width_depth (hl : 0 < L) (dp : 0 < D)
    (t : 0 < T) (hn : (n:ℝ) = T^3) (wp : 0 < w) (cap : T*w ≤ 1)
    (small : T*w ≤ lam/(2*L*D^2)) (rp : 0 < R) (sq : n*(lam*w) ≤ 2*L*R^2) :
    n*D*w^2 ≤ R := by
  have cube : (n:ℝ)*w^3 ≤ lam/(2*L*D^2) := by
    rw [hn, ← mul_pow]
    apply le_trans _ small
    have hp : 0 ≤ T*w := by positivity
    exact pow_le_of_le_one hp cap (by decide)
  apply le_of_sq_le_sq _ rp.le
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*L)
  calc
    _ = n*w*((n:ℝ)*w^3*(2*L*D^2)) := by ring
    _ ≤ n*w*lam := mul_le_mul_of_nonneg_left
      ((le_div_iff₀ (by positivity)).mp cube) (by positivity)
    _ = n*(lam*w) := by ring
    _ ≤ _ := sq

private theorem width_log (tp : 0 < τ) (ht : 2 ≤ T) (hn : (n:ℝ) = T^3)
    (big : (6/τ)^6 ≤ (n:ℝ)) (wp : 0 < w) (cap : T*w ≤ 1) :
    1+log n ≤ τ*√(T/w) := by
  have t : 0 < T := by linarith
  have eq : (n:ℝ) = (√T)^6 := by
    rw [show (6:ℕ) = 2*3 by decide, pow_mul, sq_sqrt t.le, hn]
  have large : 6/τ ≤ √T := by
    by_contra! h
    exact (big.trans_eq eq).not_gt (pow_lt_pow_left₀ h (sqrt_nonneg _) (by decide))
  have logeq : log n = 6*log (√T) := by rw [eq, log_pow]; norm_num
  calc
    _ ≤ 6*√T := by linarith only [logeq, log_le_sub_one_of_pos (sqrt_pos.mpr t)]
    _ ≤ τ*T := by
      have b := mul_le_mul_of_nonneg_right ((div_le_iff₀ tp).mp large) (sqrt_nonneg T)
      nlinarith only [b, congrArg (fun x => τ*x) (sq_sqrt t.le)]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ tp.le
      rw [le_sqrt t.le (by positivity), le_div_iff₀ wp]
      linarith only [mul_le_mul_of_nonneg_left cap t.le]

private theorem width_geometry {k : ℕ}
    (ha : a ≠ 0) (np : 0 < (n:ℝ)) (gp : 0 < (G:ℝ))
    (wp : 0 < w) (w1 : w ≤ 1) (rp : 0 < r)
    (fine : width k ≤ J*w)
    (space : 4*(2*(|a| *(J+(J+1)/8))+|a|/4096) < K)
    (mesh : (M+1+2*(|a|/4096))*32/|a| ≤ K)
    (count : K ≤ G*w^2) (band : K*((n:ℝ)/G)*r^2*w ≤ 1)
    (ch : 2*(|a|/4096)*J ≤ D) (de : |a|/32 ≤ D)
    (depth : n*D*w^2 ≤ R) :
    BandGeometry n G k a (M+1) r (|a|/4096*w) (|a|/4096*w) w R := by
  have ap := abs_pos.mpr ha
  refine ⟨ha,by positivity,by positivity,?_,by linarith,?_,?_,?_⟩
  · let C := 2*(|a| *(J+(J+1)/8))+|a|/4096
    have upper : 2*(|a| *(width k+(width k+w)/8))+|a|/4096*w ≤ C*w := by
      calc
        _ ≤ 2*(|a| *(J*w+(J*w+w)/8))+|a|/4096*w := by gcongr
        _ = _ := by unfold C; ring
    refine upper.trans_lt ?_
    rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 4), lt_div_iff₀ (by positivity)]
    refine lt_of_eq_of_lt (by ring : C*w*4*((n:ℝ)/G*r^2) = 4*C*((n:ℝ)/G)*r^2*w) ?_
    exact lt_of_lt_of_le (by gcongr) band
  · calc
      _ ≤ n*(|a|/4096*w+|a|/4096*w)*(J*w) :=
        mul_le_mul_of_nonneg_left fine (by positivity)
      _ = n*(2*(|a|/4096)*J)*w^2 := by ring
      _ ≤ n*D*w^2 := by gcongr
      _ ≤ _ := depth
  · have h := (div_le_iff₀ ap).mp (mesh.trans count)
    have v := mul_le_of_le_one_right (show 0 ≤ |a|/4096 by positivity) w1
    rw [← mul_div_assoc, div_le_iff₀ gp]
    apply le_of_mul_le_mul_right _ (by norm_num : (0:ℝ) < 32)
    linarith only [mul_le_mul_of_nonneg_right h np.le, mul_le_mul_of_nonneg_right v np.le]
  · calc
      _ = n*(|a|/32)*w^2 := by ring
      _ ≤ n*D*w^2 := by gcongr
      _ ≤ _ := depth

/-- A band at physical width `w` and height tolerance `|a|*w/4096`.
The constants are uniform over the grid, width and denominator cutoff. -/
theorem width_band (hf : PosDens f g lam) (whole : Spot f lam M 0 1)
    (spot : Spot f lo hi A B) (hA : 0 < A) (hB : B < 1)
    (calm : OracleCount.Calm g a A B O) (ha : a ≠ 0)
    {δ ε : ℝ} (hδ : 0 < δ) (he : 0 < ε) :
    ∃ K b : ℝ, 1 ≤ K ∧ 0 < b ∧
    ∀ᶠ n : ℕ in atTop, ∀ (G : ℕ) (T H w r : ℝ),
      2 ≤ T → (n:ℝ) = T^3 → 2*T ≤ G → (n:ℝ)^(3/4:ℝ) ≤ G → G ≤ n^2 →
      K ≤ H → (n:ℝ)^2 ≤ H^5*G → 16*M*((n:ℝ)/G) ≤ H →
      0 < w → T*w ≤ b → K ≤ G*w^2 → K*H^2 ≤ n*w →
      0 < r → K*((n:ℝ)/G)*r^2*w ≤ 1 →
      (iidLaw (densLaw f) n).real
        {X | ¬ BandBound f A B O X G (M+1) r (|a|/4096*w) w H (δ*(H*G/T))} ≤ ε := by
  have ap := abs_pos.mpr ha
  have lp := hf.pos
  obtain ⟨J,Z,τ,L,b,jp,z2,tp,hl,bp,est⟩ :=
    physical_band hf whole spot hA hB calm (by positivity : 0 < |a|/4096) hδ he
  have l : 0 < L := by linarith
  let D := max (2*(|a|/4096)*J) (|a|/32)
  let C := 2*(|a| *(J+(J+1)/8))+|a|/4096
  let F := (M+1+2*(|a|/4096))*32/|a|
  let K := max Z (max (2*L/lam) (max (4*C+1) F))
  let b' := min b (min 1 (min τ (lam/(2*L*D^2))))
  have dp : 0 < D := by unfold D; positivity
  have zk : Z ≤ K := le_max_left _ _
  have kl : 2*L/lam ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have kc : 4*C < K := (lt_add_one _).trans_le
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have kf : F ≤ K := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨K,b',by linarith only [z2,zk],by unfold b'; positivity,?_⟩
  filter_upwards [est,tendsto_natCast_atTop_atTop.eventually_ge_atTop ((6/τ)^6)]
    with n bound big G T H w r ht hn hg gl up hh h5 rate wp cap count rad rp band
  have t : 0 < T := by linarith
  have np : 0 < (n:ℝ) := by rw [hn]; positivity
  have gp : 0 < (G:ℝ) := by linarith
  have caps : T*w ≤ b ∧ T*w ≤ 1 ∧ T*w ≤ τ ∧ T*w ≤ lam/(2*L*D^2) := by
    simpa only [b',le_min_iff] using cap
  obtain ⟨tb,t1,tw,small⟩ := caps
  have wt : w < T*w := lt_mul_of_one_lt_left wp (by linarith)
  have w1 := wt.le.trans t1
  have lk := (div_le_iff₀ lp).mp kl
  refine bound G T H w r _ ht hn hg gl up (zk.trans hh) h5 rate wp (wt.trans_le tw)
    tb (width_log tp ht hn big wp t1) ?_ ?_ ?_
  · calc
      _ ≤ K*lam := lk
      _ ≤ G*w^2*lam := by gcongr
      _ ≤ G*w*lam := by gcongr; exact pow_le_of_le_one wp.le w1 (by decide)
      _ = _ := by ring
  · calc
      _ ≤ K*lam*H^2 := mul_le_mul_of_nonneg_right lk (sq_nonneg _)
      _ = K*H^2*lam := by ring
      _ ≤ n*w*lam := mul_le_mul_of_nonneg_right rad lp.le
      _ = _ := by ring
  intro k R fine pos sq
  exact width_geometry ha np gp wp w1 rp fine kc kf count band
    (le_max_left _ _) (le_max_right _ _) (width_depth l dp t hn wp t1 small pos sq)

end OracleCount.GridH1
