module

public import Information.SharpUpMoments
public import Information.SharpUpMax
import Mathlib.Tactic

@[expose] public section

/-! # Noise of grids whose shift is coded by digits

The grids of the N candidates have the same shifts on average over sub-blocks, and any two
candidates see all pairs of shifts equally often. After centering over the p shifts their noises
are exactly uncorrelated. -/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology
noncomputable section
namespace OracleCount.Information
open SharpRisk
variable {ν p q c : ℕ}

theorem Nice.sum {ι : Type*} (s : Finset ι) {F : ι → (ℕ → ℝ) → ℝ} (h : ∀ i, Nice (F i)) :
    Nice (fun g => ∑ i ∈ s, F i g) := fun k hk => memLp_finsetSum _ fun i _ => h i k hk

theorem Nice.cmul {F : (ℕ → ℝ) → ℝ} (h : Nice F) (a : ℝ) : Nice (fun g => a * F g) :=
  (Nice.const a).mul h

theorem Nice.sub {F G : (ℕ → ℝ) → ℝ} (hF : Nice F) (hG : Nice G) : Nice (fun g => F g - G g) := by
  simpa only [neg_one_mul, ← sub_eq_add_neg] using hF.add (hG.cmul (-1))

/-- Shift of candidate i on sub-block u: a digit of u in base p. -/
def dig (ν p : ℕ) (u : Fin (p^(ν+1))) (i : Fin (ν+1)) : Fin p := finFunctionFinEquiv.symm u i

theorem dig_shift (hp : 0 < p) (F : (Fin (ν+1) → Fin p) → ℝ) (i : Fin (ν+1)) :
    ∑ u, F (dig ν p u) = (p:ℝ)⁻¹ * ∑ φ : Fin (ν+1) → Fin p, ∑ z, F (Function.update φ i z) := by
  have : NeZero p := ⟨hp.ne'⟩
  have h1 : ∑ u, F (dig ν p u) = ∑ φ, F φ := finFunctionFinEquiv.symm.sum_comp F
  have h2 (z : Fin p) : ∑ φ : Fin (ν+1) → Fin p, F (φ + Pi.single i z) = ∑ φ, F φ :=
    Equiv.sum_comp (Equiv.addRight (Pi.single i z : Fin (ν+1) → Fin p)) F
  have h3 (φ : Fin (ν+1) → Fin p) :
      ∑ z, F (φ + Pi.single i z) = ∑ z, F (Function.update φ i z) := by
    rw [← Equiv.sum_comp (Equiv.addLeft (φ i)) fun z => F (Function.update φ i z)]
    refine sum_congr rfl fun z _ => congrArg F ?_
    ext j
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  have hp' : (p:ℝ) ≠ 0 := by positivity
  rw [h1, ← sum_congr rfl fun φ _ => h3 φ, sum_comm, sum_congr rfl fun z _ => h2 z]
  simp [hp']

theorem dig_single (hp : 0 < p) (F : Fin p → ℝ) (i : Fin (ν+1)) :
    ∑ u, F (dig ν p u i) = (p:ℝ)^ν * ∑ z, F z := by
  rw [dig_shift hp (fun φ => F (φ i)) i]
  have hp' : (p:ℝ) ≠ 0 := by positivity
  simp [pow_succ]
  field_simp

theorem dig_pair (hp : 0 < p) {K : Fin p → Fin p → ℝ} (hK : ∀ t, ∑ s, K s t = 0)
    {i j : Fin (ν+1)} (h : i ≠ j) : ∑ u, K (dig ν p u i) (dig ν p u j) = 0 := by
  rw [dig_shift hp (fun φ => K (φ i) (φ j)) i]
  simp [Function.update_of_ne h.symm, hK]

/-- Centering over the shifts. -/
def cen (Y : Fin p → ℝ) (s : Fin p) : ℝ := Y s - (p:ℝ)⁻¹ * ∑ t, Y t

/-- Covariances of the centered digit sums. -/
theorem dig_cov (hp : 0 < p) {Y : Fin (p^(ν+1)) → Fin p → (ℕ → ℝ) → ℝ} (hY : ∀ u s, Nice (Y u s))
    {R : Fin p → Fin p → ℝ}
    (hR : ∀ u v s t, ∫ g, Y u s g * Y v t g ∂gaussLaw = if u = v then R s t else 0)
    (i j : Fin (ν+1)) :
    ∫ g, (-∑ u, cen (fun s => Y u s g) (dig ν p u i)) * (-∑ u, cen (fun s => Y u s g) (dig ν p u j))
      ∂gaussLaw = if i = j then (p:ℝ)^ν * (∑ s, R s s - (p:ℝ)⁻¹ * ∑ s, ∑ t, R s t) else 0 := by
  have hp' : (p:ℝ) ≠ 0 := by positivity
  let K (s t : Fin p) : ℝ := R s t - (p:ℝ)⁻¹ * ∑ a, R a t - (p:ℝ)⁻¹ * ∑ b, R s b +
    (p:ℝ)⁻¹ * ((p:ℝ)⁻¹ * ∑ a, ∑ b, R a b)
  have n2 (u v s t) : Integrable (fun g => Y u s g * Y v t g) gaussLaw := ((hY u s).mul (hY v t)).int
  have nc (u s) : Nice (fun g => cen (fun s => Y u s g) s) := by
    unfold cen; exact (hY u s).sub ((Nice.sum univ fun t => hY u t).cmul _)
  have hcov (u v s t) : ∫ g, cen (fun s => Y u s g) s * cen (fun s => Y v s g) t ∂gaussLaw =
      if u = v then K s t else 0 := by
    have e (g : ℕ → ℝ) : cen (fun s => Y u s g) s * cen (fun s => Y v s g) t =
        Y u s g * Y v t g - (p:ℝ)⁻¹ * ∑ a, Y u a g * Y v t g - (p:ℝ)⁻¹ * ∑ b, Y u s g * Y v b g +
          (p:ℝ)⁻¹ * ((p:ℝ)⁻¹ * ∑ a, ∑ b, Y u a g * Y v b g) := by
      simp only [cen, ← sum_mul, ← mul_sum]
      ring
    have i1 : Integrable (fun g => (p:ℝ)⁻¹ * ∑ a, Y u a g * Y v t g) gaussLaw :=
      (integrable_finsetSum _ fun a _ => n2 u v a t).const_mul _
    have i2 : Integrable (fun g => (p:ℝ)⁻¹ * ∑ b, Y u s g * Y v b g) gaussLaw :=
      (integrable_finsetSum _ fun b _ => n2 u v s b).const_mul _
    have i3a (a) : Integrable (fun g => ∑ b, Y u a g * Y v b g) gaussLaw :=
      integrable_finsetSum _ fun b _ => n2 u v a b
    have i3 : Integrable (fun g => (p:ℝ)⁻¹ * ((p:ℝ)⁻¹ * ∑ a, ∑ b, Y u a g * Y v b g)) gaussLaw :=
      ((integrable_finsetSum _ fun a _ => i3a a).const_mul _).const_mul _
    have i4 : Integrable (fun g => Y u s g * Y v t g - (p:ℝ)⁻¹ * ∑ a, Y u a g * Y v t g) gaussLaw :=
      (n2 u v s t).sub i1
    have i5 : Integrable (fun g => Y u s g * Y v t g - (p:ℝ)⁻¹ * ∑ a, Y u a g * Y v t g -
      (p:ℝ)⁻¹ * ∑ b, Y u s g * Y v b g) gaussLaw := i4.sub i2
    simp only [e]
    rw [integral_add i5 i3, integral_sub i4 i2, integral_sub (n2 u v s t) i1]
    simp only [integral_const_mul]
    rw [integral_finsetSum _ fun a _ => n2 u v a t, integral_finsetSum _ fun b _ => n2 u v s b,
      integral_finsetSum _ fun a _ => i3a a, sum_congr rfl fun a _ =>
        integral_finsetSum _ fun b _ => n2 u v a b]
    simp only [hR]
    by_cases h : u = v
    · simp [h, K]
    · simp [h]
  have hK (t) : ∑ s, K s t = 0 := by
    simp only [K, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_sum]
    field_simp
    ring
  have e (g : ℕ → ℝ) : (-∑ u, cen (fun s => Y u s g) (dig ν p u i)) *
      (-∑ u, cen (fun s => Y u s g) (dig ν p u j)) = ∑ u, ∑ v,
        cen (fun s => Y u s g) (dig ν p u i) * cen (fun s => Y v s g) (dig ν p v j) := by
    rw [neg_mul_neg, sum_mul_sum]
  have ni (u v s t) := ((nc u s).mul (nc v t)).int
  simp only [e]
  rw [integral_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ => ni u v _ _,
    sum_congr rfl fun u _ => integral_finsetSum _ fun v _ => ni u v _ _]
  simp only [hcov, sum_ite_eq, mem_univ, ite_true]
  split_ifs with h
  · subst h
    rw [dig_single hp (fun s => K s s) i]
    congr 1
    have h2 : ∑ s, ∑ a, R a s = ∑ s, ∑ t, R s t := sum_comm
    simp only [K, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_sum, h2]
    field_simp
    ring
  · exact dig_pair hp hK h

/-! ### Overlaps -/

/-- Half the overlap of windows of length 2p starting at 2y+1 and 2z+1. -/
def tri (p y z : ℕ) : ℕ := p - (y-z) - (z-y)

theorem ovl_tri (p b y z : ℕ) : ovl (b+2*y+1) (2*p) (b+2*z+1) (2*p) = 2 * tri p y z := by
  rw [ovl, Ico_inter_Ico, Nat.card_Ico, tri]
  rcases le_total y z with h | h
  · rw [max_eq_right (by omega), min_eq_left (by omega)]; omega
  · rw [max_eq_left (by omega), min_eq_right (by omega)]; omega

theorem sum_cut (F : ℕ → ℕ) (hF : ∀ d, p ≤ d → F d = 0) (m : ℕ) :
    ∑ d ∈ range m, F d ≤ ∑ d ∈ range p, F d := by
  rcases le_total m p with h | h
  · exact sum_le_sum_of_subset (range_mono h)
  · exact (sum_subset (range_mono h) fun d _ hd => hF d (by simpa using hd)).ge

theorem tri_sum (p y n : ℕ) : 3 * ∑ z ∈ range n, (tri p y z)^2 ≤ p*(2*p^2+1) := by
  have h1 : ∑ z ∈ range n, (tri p y z)^2 ≤ ∑ z ∈ range (y+1+n), (tri p y z)^2 :=
    sum_le_sum_of_subset (range_mono (by omega))
  have h2 : ∑ z ∈ range (y+1), (tri p y z)^2 ≤ ∑ d ∈ range p, (p-d)^2 := by
    rw [← sum_range_reflect]
    refine le_trans (sum_le_sum fun d hd => ?_) (sum_cut (fun d => (p-d)^2) (fun d hd => by
      simp [Nat.sub_eq_zero_of_le hd]) (y+1))
    have := mem_range.mp hd
    exact (congrArg (·^2) (by unfold tri; omega : tri p y (y+1-1-d) = p-d)).le
  have h3 : ∑ d ∈ range n, (tri p y (y+1+d))^2 ≤ ∑ d ∈ range p, (p-(d+1))^2 := by
    refine le_trans (sum_le_sum fun d hd => ?_) (sum_cut (fun d => (p-(d+1))^2) (fun d hd => by
      simp [Nat.sub_eq_zero_of_le (hd.trans d.le_succ)]) n)
    exact (congrArg (·^2) (by unfold tri; omega : tri p y (y+1+d) = p-(d+1))).le
  have h4 : ∑ d ∈ range p, (p-d)^2 = ∑ d ∈ range p, (d+1)^2 := by
    rw [← sum_range_reflect]
    exact sum_congr rfl fun d hd => by
      have := mem_range.mp hd
      congr 1; omega
  have h5 : ∑ d ∈ range p, (p-(d+1))^2 = ∑ d ∈ range p, d^2 := by
    rw [← sum_range_reflect]
    exact sum_congr rfl fun d hd => by
      have := mem_range.mp hd
      congr 1; omega
  have h6 (p : ℕ) : 3*(∑ d ∈ range p, (d+1)^2 + ∑ d ∈ range p, d^2) = p*(2*p^2+1) := by
    induction p with
    | zero => simp
    | succ p ih => rw [sum_range_succ, sum_range_succ]; linarith
  rw [sum_range_add] at h1
  have := h6 p
  rw [h4] at h2; rw [h5] at h3
  omega

theorem sum_digits (p c : ℕ) (F : ℕ → ℝ) :
    ∑ s : Fin p, ∑ ρ ∈ range c, F (s+p*ρ) = ∑ y ∈ range (p*c), F y := by
  induction c with
  | zero => simp
  | succ c ih =>
    simp only [sum_range_succ, sum_add_distrib, ih, Nat.mul_succ, sum_range_add]
    rw [← Fin.sum_univ_eq_sum_range (fun x => F (p*c+x)) p]
    simp only [add_comm]

/-! ### The noise of the full bins of one chunk -/

/-- Centered noise of c consecutive bins of length 2p, for shift s, in a chunk starting at b. -/
def chunk (p c b s : ℕ) (g : ℕ → ℝ) : ℝ :=
  ∑ ρ ∈ range c, (win (b+2*(s+p*ρ)+1) (2*p) g - 1)

theorem nice_chunk (p c b s : ℕ) : Nice (chunk p c b s) :=
  Nice.sum _ fun _ => (nice_win _ _).sub (Nice.const 1)

theorem win_mean' (a : ℕ) {m : ℕ} (hm : 0 < m) : ∫ g, (win a m g - 1) ∂gaussLaw = 0 := by
  rw [integral_sub (nice_win a m).int (integrable_const _), win_mean a hm]; simp

theorem chunk_mean (hp : 0 < p) (b s : ℕ) : ∫ g, chunk p c b s g ∂gaussLaw = 0 := by
  unfold chunk
  rw [integral_finsetSum _ fun ρ _ => ((nice_win _ _).sub (Nice.const 1)).int]
  exact sum_eq_zero fun ρ _ => win_mean' _ (by omega)

def chunkCov (p c s t : ℕ) : ℝ :=
  ∑ ρ ∈ range c, ∑ σ ∈ range c, 2*(tri p (s+p*ρ) (t+p*σ):ℝ)^2/(p:ℝ)^2

theorem chunk_cov (hp : 0 < p) (b s t : ℕ) :
    ∫ g, chunk p c b s g * chunk p c b t g ∂gaussLaw = chunkCov p c s t := by
  have hp' : (p:ℝ) ≠ 0 := by positivity
  unfold chunk chunkCov
  simp only [sum_mul_sum]
  have n (a b : ℕ) : Integrable (fun g => (win a (2*p) g - 1) * (win b (2*p) g - 1)) gaussLaw :=
    (((nice_win _ _).sub (Nice.const 1)).mul ((nice_win _ _).sub (Nice.const 1))).int
  rw [integral_finsetSum _ fun ρ _ => integrable_finsetSum _ fun σ _ => n _ _]
  refine sum_congr rfl fun ρ _ => ?_
  rw [integral_finsetSum _ fun σ _ => n _ _]
  refine sum_congr rfl fun σ _ => ?_
  rw [win_cov _ _ (by omega) (by omega), ovl_tri]
  push_cast; field_simp

theorem chunk_far (hp : 0 < p) {b b' s t : ℕ} (hs : s < p) (ht : t < p)
    (h : b + 2*p*(c+1) ≤ b' ∨ b' + 2*p*(c+1) ≤ b) :
    ∫ g, chunk p c b s g * chunk p c b' t g ∂gaussLaw = 0 := by
  unfold chunk
  simp only [sum_mul_sum]
  have n (a b : ℕ) : Integrable (fun g => (win a (2*p) g - 1) * (win b (2*p) g - 1)) gaussLaw :=
    (((nice_win _ _).sub (Nice.const 1)).mul ((nice_win _ _).sub (Nice.const 1))).int
  rw [integral_finsetSum _ fun ρ _ => integrable_finsetSum _ fun σ _ => n _ _]
  refine sum_eq_zero fun ρ hρ => ?_
  rw [integral_finsetSum _ fun σ _ => n _ _]
  refine sum_eq_zero fun σ hσ => ?_
  have h1 : p*ρ + p ≤ p*c := by
    have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt (mem_range.mp hρ)); rwa [Nat.mul_succ] at this
  have h2 : p*σ + p ≤ p*c := by
    have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt (mem_range.mp hσ)); rwa [Nat.mul_succ] at this
  have h3 : 2*p*(c+1) = 2*(p*c) + 2*p := by ring
  rw [win_cov _ _ (by omega) (by omega), ovl_disjoint (by rw [h3] at h; omega)]
  simp

theorem chunkCov_diag (hp : 0 < p) (s : ℕ) : chunkCov p c s s = 2*c := by
  have hp' : (p:ℝ) ≠ 0 := by positivity
  have h (ρ σ : ℕ) : 2*(tri p (s+p*ρ) (s+p*σ):ℝ)^2/(p:ℝ)^2 = if ρ = σ then 2 else 0 := by
    split_ifs with h
    · subst h; simp [tri]; field_simp
    · have : tri p (s+p*ρ) (s+p*σ) = 0 := by
        unfold tri
        rcases lt_or_gt_of_ne h with h | h
        · have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt h)
          rw [Nat.mul_succ] at this; omega
        · have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt h)
          rw [Nat.mul_succ] at this; omega
      simp [this]
  simp only [chunkCov, h, sum_ite_eq, mem_range]
  rw [sum_congr rfl fun ρ hρ => ite_eq_left (mem_range.mp hρ)]
  simp [mul_comm]

theorem chunkCov_sum (hp : 0 < p) :
    ∑ s : Fin p, ∑ t : Fin p, chunkCov p c s t ≤ 2*(c:ℝ)*(2*(p:ℝ)^2+1)/3 := by
  have hp' : (0:ℝ) < p := by positivity
  have e : ∑ s : Fin p, ∑ t : Fin p, chunkCov p c s t =
      ∑ y ∈ range (p*c), ∑ z ∈ range (p*c), 2*(tri p y z:ℝ)^2/(p:ℝ)^2 := by
    rw [← sum_digits]
    refine sum_congr rfl fun s _ => ?_
    unfold chunkCov
    rw [sum_comm]
    refine sum_congr rfl fun ρ _ => ?_
    rw [← sum_digits p c fun z => 2*(tri p (s+p*ρ) z:ℝ)^2/(p:ℝ)^2]
  rw [e]
  have h (y : ℕ) : ∑ z ∈ range (p*c), 2*(tri p y z:ℝ)^2/(p:ℝ)^2 ≤ 2*(2*(p:ℝ)^2+1)/(3*(p:ℝ)) := by
    have h1 : (3:ℝ) * ∑ z ∈ range (p*c), (tri p y z:ℝ)^2 ≤ p*(2*p^2+1) := by
      exact_mod_cast tri_sum p y (p*c)
    rw [← sum_div, ← mul_sum, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1 hp'.le]
  refine (sum_le_sum fun y _ => h y).trans_eq ?_
  simp; field_simp

/-- Variance constant of one chunk. -/
theorem chunk_var (hp : 0 < p) (ν : ℕ) :
    (p:ℝ)^(ν+1) * (2/3*(1-((p:ℝ)^2)⁻¹)*c) ≤
      (p:ℝ)^ν * (∑ s : Fin p, chunkCov p c s s - (p:ℝ)⁻¹ * ∑ s : Fin p, ∑ t : Fin p, chunkCov p c s t) := by
  have hp' : (0:ℝ) < p := by positivity
  rw [pow_succ, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h := mul_le_mul_of_nonneg_left (chunkCov_sum (c := c) hp) (inv_pos.mpr hp').le
  have e : (p:ℝ) * (2/3*(1-((p:ℝ)^2)⁻¹)*c) = p*(2*c) - (p:ℝ)⁻¹*(2*c*(2*p^2+1)/3) := by
    field_simp; ring
  simp only [chunkCov_diag hp, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

end OracleCount.Information
