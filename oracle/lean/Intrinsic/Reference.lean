module

public import Intrinsic.CountChoice
import Mathlib.Tactic

/-! Regular empirical histograms on an arbitrary positive number of cells. -/

open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.Intrinsic.Dyadic.Regular
open GeneralPilot Layout

variable {N n : ℕ} {f : ℝ → ℝ}

def bin (i : Fin N) := (cut N i.val,cut N (i.val+1))
def partition (N : ℕ) : Bins := Finset.univ.image (bin (N := N))

theorem bin_inj (hp : 0 < N) : Function.Injective (bin (N := N)) := by
  intro i j he
  exact Fin.ext ((cut_inc hp).injective (congrArg Prod.fst he))

theorem size (hp : 0 < N) : (partition N).card = N := by
  rw [partition,Finset.card_image_of_injective _ (bin_inj hp),Finset.card_univ,Fintype.card_fin]

theorem free (hp : 0 < N) : FreePartition (partition N) := by
  refine ⟨?_,fun _ _ => ⟨trivial,trivial⟩,?_,?_⟩
  · intro e he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact ⟨by simp only [bin,cut]; positivity,cut_inc hp (Nat.lt_succ_self _),
      ((cut_inc hp).monotone i.isLt).trans_eq (cut_last hp)⟩
  · intro e he d hd
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hd
    rcases lt_trichotomy i j with h | rfl | h
    · exact Or.inr (Or.inl ((cut_inc hp).monotone h))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ((cut_inc hp).monotone h))
  · intro t ht
    have hN : (0:ℝ) < N := by positivity
    have hi : ⌊t*N⌋₊ < N := Nat.floor_lt (mul_nonneg ht.1 hN.le) |>.mpr
      (by simpa using mul_lt_mul_of_pos_right ht.2 hN)
    refine ⟨_,Finset.mem_image.mpr ⟨⟨_,hi⟩,Finset.mem_univ _,rfl⟩,?_⟩
    simp only [bin,cut,mem_Ico,mul_one_div,Nat.cast_add,Nat.cast_one,
      div_le_iff₀ hN,lt_div_iff₀ hN]
    exact ⟨Nat.floor_le (mul_nonneg ht.1 hN.le),Nat.lt_floor_add_one _⟩

theorem mass_identity (h : H1Density f) (hp : 0 < N) (hn : 0 < n)
    {X : Fin n → ℝ} {x : Fin n → Fin N} (hx : X ∈ box x) (a : Fin N) :
    massErr (ext f) X (cut N a.val) (cut N (a.val+1)) =
      (∑ i, (dist h hp).residual id (x i) a) / n := by
  have he (i : Fin n) := cell_iff hp hx i a
  have ha : (dist h hp).avg (fun b => CellLaw.cell id b a) =
      prim (ext f) (cut N (a.val+1)) - prim (ext f) (cut N a.val) := by
    rw [prim_sub h.dens.cont]
    simp [CellLaw.avg,CellLaw.cell,dist,Layout.law]
  simp only [interval,mem_Ico] at he
  simp only [CellLaw.cell,id_eq] at ha
  simp only [massErr,sampleMass,CellLaw.residual,ha,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,he,CellLaw.cell,id_eq]
  field_simp

def energy (f : ℝ → ℝ) :=
  ∫ z in (0:ℝ)..1, ((Ioc (0:ℝ) 1).indicator (deriv f) z)^2

theorem energy_nonneg (f : ℝ → ℝ) : 0 ≤ energy f :=
  intervalIntegral.integral_nonneg_of_forall zero_le_one fun _ => sq_nonneg _

theorem loss_bound (h : H1Density f) (hp : 0 < N) (hn : 0 < n)
    {X : Fin n → ℝ} {x : Fin n → Fin N} (hx : X ∈ box x) :
    histLoss f X (partition N) ≤ (1/(N:ℝ))^2 * energy f + (dist h hp).noise id N x := by
  let g := (Ioc (0:ℝ) 1).indicator (deriv f)
  let V (i : ℕ) := ∫ z in cut N i..cut N (i+1), g z ^ 2
  have hv : ∑ a : Fin N, V a.val = energy f := by
    rw [Fin.sum_univ_eq_sum_range V]
    have he := intervalIntegral.sum_integral_adjacent_intervals (a := cut N)
      (n := N) (μ := volume) (fun i _ => h.dens.sq (cut N i) (cut N (i+1)))
    rw [cut_last hp,show cut N 0 = 0 by simp [cut]] at he
    exact he
  rw [← histLoss_ext f,(free hp).histLoss_cont X h.dens.cont,lossOf,
    partition,Finset.sum_image (bin_inj hp).injOn,← hv,CellLaw.noise,
    Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have he := h.dens.loss_le (X := X) (cut_inc hp (Nat.lt_succ_self a.val))
  rw [mass_identity h hp hn hx a,show cut N (a.val+1) - cut N a.val = 1/N by
    unfold cut; push_cast; ring] at he
  exact he.trans_eq (by unfold V g; field_simp)

/-- The fourth moment of frequency noise gives a second moment for
integrated squared loss. No relation between n and N is needed. -/
theorem second (h : H1Density f) (hp : 0 < N) (hn : 0 < n) (r : ℝ) :
    (∫ X, (r * histLoss f X (partition N))^2 ∂sampleLaw f n) ≤
      2 * (r * (1/N)^2 * energy f)^2 + 192 * (r * (N/n:ℝ))^2 := by
  have := sampleLaw_prob h n
  let L (x : Fin n → Fin N) := (dist h hp).noise id N x
  let b := (1/(N:ℝ))^2 * energy f
  obtain ⟨hi,he⟩ := integral_indices h hp (fun x : Fin n → Fin N => L x ^ 2)
  have hu : (∫ X, (r * histLoss f X (partition N))^2 ∂sampleLaw f n) ≤
      ∫ X, (2 * (r*b)^2 + (2*r^2) * L (indices hp X)^2) ∂sampleLaw f n := by
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _)
      ((integrable_const _).add (hi.const_mul _)) ?_
    filter_upwards [box_ae h hp n] with X hx
    obtain ⟨x,hx⟩ := hx
    rw [indices_eq hp hx,mul_pow]
    have hh : histLoss f X (partition N) ≤ b + L x := loss_bound h hp hn hx
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (histLoss_nonneg _ _ _) hh 2)
      (sq_nonneg r)).trans ?_
    linarith only [sq_nonneg (r * (b - L x))]
  rw [integral_add (integrable_const _) (hi.const_mul _), integral_const,
    probReal_univ,one_smul,integral_const_mul,he] at hu
  have hv := (dist h hp).noise_fourth n id N
  refine hu.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hv
    (by positivity : 0 ≤ 2*r^2))).trans_eq ?_)
  unfold b
  ring

open OracleCount.Intrinsic.Cuts

theorem point_eq {i j : ℕ} :
    cut (2^j) i = (i:ℝ) / 2^j := by simp [cut,div_eq_mul_inv]

theorem grid {j : ℕ} (hj : j ≤ level n) : Intrinsic.Cuts.OnGrid n (partition (2^j)) := by
  have he (a : ℕ) (ha : a ≤ 2^j) :
      cut (2^j) a ∈ points (level n + extra n) ∨ cut (2^j) a = 1 := by
    rcases ha.eq_or_lt with rfl | h
    · exact Or.inr (cut_last (by positivity))
    · exact Or.inl (points_nested (hj.trans (Nat.le_add_right _ _))
        (Finset.mem_image.mpr ⟨a,Finset.mem_range.mpr h,point_eq.symm⟩))
  intro e hem
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hem
  exact ⟨he i.val i.isLt.le,he _ i.isLt⟩

theorem pins {i j : ℕ} (h : i ≤ j) : Pinned (points i) (partition (2^j)) := by
  intro x hx e he hu
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp (points_nested h hx)
  simp only [bin,point_eq] at hu
  have h1 := (div_lt_div_iff_of_pos_right (by positivity : 0 < (2:ℝ)^j)).mp hu.1
  have h2 := (div_lt_div_iff_of_pos_right (by positivity : 0 < (2:ℝ)^j)).mp hu.2
  norm_cast at h1 h2
  omega

/-- Every required boundary, including 0, starts a distinct bin. -/
theorem pins_card {B : Bins} {j : ℕ} (hb : FreePartition B) (hc : Pinned (points j) B) :
    2^j ≤ B.card := by
  classical
  have hp : (points j).card = 2^j := by
    unfold points
    rw [Finset.card_image_of_injective,Finset.card_range]
    intro a b he
    exact_mod_cast (div_left_inj₀ (by positivity : (2:ℝ)^j ≠ 0)).mp he
  have hs : points j ⊆ B.image Prod.fst := by
    intro x hx
    have hu : x ∈ Ico (0:ℝ) 1 := by
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hx
      refine ⟨by positivity, (div_lt_one (by positivity)).mpr ?_⟩
      exact_mod_cast Finset.mem_range.mp ha
    obtain ⟨e,he,hl,hr⟩ := hb.covers x hu
    exact Finset.mem_image.mpr ⟨e,he,hl.eq_or_lt.resolve_right
      (fun h => hc x hx e he ⟨h,hr⟩)⟩
  exact hp.symm.trans_le ((Finset.card_le_card hs).trans Finset.card_image_le)

/-- Largest dyadic count within the hard cap and the base resolution. -/
def exponent (n b : ℕ) := min (level n) (Nat.log 2 b)
def count (n b : ℕ) := 2^exponent n b

theorem positive (n b : ℕ) : 0 < count n b := by unfold count; positivity

theorem within {b : ℕ} (n : ℕ) (hb : 0 < b) : count n b ≤ b :=
  (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right _ _)).trans
    (Nat.pow_log_le_self 2 hb.ne')

theorem feasible {b : ℕ} {i : Scale n} {B : Bins}
    (hb : FreePartition B) (hp : Pinned (points (depth i)) B) (hk : B.card ≤ b) :
    Pinned (points (depth i)) (partition (count n b)) :=
  pins (le_min (depth_le i) (Nat.le_log_of_pow_le (by decide) ((pins_card hb hp).trans hk)))

variable {l : ℝ} {b : ℕ}

theorem lower (hl : 0 < l) (hb : ⌊l*(n:ℝ)^(1/3:ℝ)⌋₊ ≤ b) :
    (n:ℝ)^(1/3:ℝ) / count n b ≤ 1 + 2/l := by
  let T := (n:ℝ)^(1/3:ℝ)
  have hp : (0:ℝ) < count n b := by exact_mod_cast positive n b
  rw [div_le_iff₀ hp]
  rcases le_total (level n) (Nat.log 2 b) with h | h
  · have ht : T ≤ K n := by
      apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (Kpos n).le
      rw [show T^3 = (n:ℝ) from root_cube n]
      exact cube n
    have he : (count n b:ℝ) = K n := by simp [count,exponent,min_eq_left h,K]
    rw [he]
    exact ht.trans (le_mul_of_one_le_left (Kpos n).le (by simp; positivity))
  · have h1 : b < count n b * 2 := by
      rw [count,exponent,min_eq_right h,← pow_succ]
      exact Nat.lt_pow_succ_log_self (by decide) _
    have ht : l*T < count n b * (2:ℝ) :=
      (Nat.lt_floor_add_one (l*T)).trans_le (by exact_mod_cast Nat.lt_of_le_of_lt hb h1)
    have hu : T ≤ 2/l * count n b := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hl]; linarith
    exact hu.trans (by linarith)

theorem upper (hn : 0 < n) (b : ℕ) : (count n b:ℝ) ≤ 2 * (n:ℝ)^(1/3:ℝ) := by
  have h : (count n b:ℝ) ≤ K n := by
    unfold count K
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (min_le_left _ _)
  refine h.trans ?_
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
  rw [mul_pow,root_cube]
  rcases (show 1 ≤ n from hn).eq_or_lt with rfl | h'
  · norm_num [K,level]
  · norm_num
    exact cube_upper h'

theorem scaled_second (h : H1Density f) (hl : 0 < l)
    (hb : ⌊l*(n:ℝ)^(1/3:ℝ)⌋₊ ≤ b) :
    (∫ X, ((n:ℝ)^(2/3:ℝ) * histLoss f X (partition (count n b)))^2 ∂sampleLaw f n) ≤
      2 * ((1 + 2/l)^2 * energy f)^2 + 768 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)]
    positivity
  have hp := positive n b
  let T := (n:ℝ)^(1/3:ℝ)
  have ht : 0 < T := by unfold T; positivity
  have he : (n:ℝ)^(2/3:ℝ) = T^2 := by
    unfold T
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [he]
  refine (second h hp hn (T^2)).trans (add_le_add ?_ ?_)
  · rw [← mul_pow,mul_one_div]
    have := energy_nonneg f
    have := lower hl hb
    gcongr
  · have hu : T^2 * ((count n b:ℝ)/n) ≤ 2 := by
      rw [← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ) < n)]
      exact (mul_le_mul_of_nonneg_left (upper hn b) (sq_nonneg T)).trans_eq (by
        change T^2 * (2*T) = 2 * n
        rw [← show T^3 = (n:ℝ) from root_cube n]
        ring)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2)
      (by norm_num : (0:ℝ) ≤ 192)).trans (by norm_num)

end OracleCount.Intrinsic.Dyadic.Regular
