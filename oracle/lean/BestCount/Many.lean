module
public import BestCount.Sites
import Penalised.FastPhasePrediction
import Mathlib.Tactic

/-! More bins: a cut never raises the least squares cost, and a partition with more than L/(2d) bins
always has much noise. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.BestCount
open Penalised.Local BestWidth DropCuts
open Penalised.Extreme.Fast.WienerClock (look law)

variable {W V : Path} {d g L τ a b s ε : ℝ} {l : List Bin}

/-- One more cut fits at least as well. -/
theorem cut_fits (W : Path) (h1 : a < s) (h2 : s < b) :
    cost W 1 0 0 (a,s)+cost W 1 0 0 (s,b) ≤ cost W 1 0 0 (a,b) := by
  set z := level W a b with hz
  rw [cost_level W 0 h1,cost_level W 0 h2,cost_level W 0 (h1.trans h2),← hz]
  have e1 := square_split h1 (data W s-data W a) z
  have e2 := square_split h2 (data W b-data W s) z
  have hab : b-a ≠ 0 := by linarith
  have e4 : z*(b-a) = data W b-data W a := by rw [hz,level]; field_simp
  have n1 : 0 ≤ (s-a)*((data W s-data W a)/(s-a)-z)^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have n3 : 0 ≤ (b-s)*((data W b-data W s)/(b-s)-z)^2 := mul_nonneg (by linarith) (sq_nonneg _)
  simp only [level]
  have e5 : z^2*(b-a) = z*(data W b-data W a) := by rw [← e4]; ring
  linarith

theorem one_more (hd : 0 < d) (W : Path) (h : BestWidth.Wide d a b l) (hw : l.length*(2*d) < b-a) :
    ∃ k, BestWidth.Wide d a b k ∧ k.length = l.length+1 ∧ total (cost W 1 0 0) k ≤ total (cost W 1 0 0) l := by
  induction h with
  | nil => simp at hw
  | @cons a b c l hab hl ih =>
    rcases le_or_gt (2*d) (b-a) with h|h
    · refine ⟨(a,(a+b)/2)::((a+b)/2,b)::l,.cons (by linarith) (.cons (by linarith) hl),rfl,?_⟩
      have := cut_fits W (a := a) (s := (a+b)/2) (b := b) (by linarith) (by linarith)
      simp only [total,List.map_cons,List.sum_cons]; linarith
    · obtain ⟨k,h1,h2,h3⟩ := ih (by simp only [List.length_cons] at hw; push_cast at hw; linarith)
      refine ⟨(a,b)::k,.cons hab h1,by simp [h2],?_⟩
      simp only [total,List.map_cons,List.sum_cons] at h3 ⊢; linarith

/-- Up to (b-a)/(2d) bins, more bins fit at least as well. -/
theorem refine_to (hd : 0 < d) (W : Path) (h : BestWidth.Wide d a b l) (n : ℕ) (hw : ((l.length+n:ℕ):ℝ)*(2*d) ≤ b-a) :
    ∃ k, BestWidth.Wide d a b k ∧ k.length = l.length+n ∧ total (cost W 1 0 0) k ≤ total (cost W 1 0 0) l := by
  induction n with
  | zero => exact ⟨l,h,rfl,le_rfl⟩
  | succ n ih =>
    push_cast at hw ih
    obtain ⟨k,h1,h2,h3⟩ := ih (by linarith)
    obtain ⟨k',g1,g2,g3⟩ := one_more hd W h1 (by rw [h2]; push_cast; linarith)
    exact ⟨k',g1,by omega,g3.trans h3⟩

/-- 1 if the noise of the bin i of width d is below τ. -/
def quiet (τ d : ℝ) (i : ℕ) (W : Path) : ℝ := by
  classical exact if noise W (i*d,i*d+d) < τ then 1 else 0

theorem quiet_bounds (τ d : ℝ) (i : ℕ) (W : Path) : 0 ≤ quiet τ d i W ∧ quiet τ d i W ≤ 1 := by
  unfold quiet; split_ifs <;> norm_num

theorem noise_nonneg (h : a ≤ b) : 0 ≤ noise W (a,b) := div_nonneg (sq_nonneg _) (by simp only; linarith)

theorem Wide.noise_nonneg (hd : 0 < d) (h : BestWidth.Wide d a b l) : 0 ≤ total (noise W) l := by
  induction h with
  | nil => simp [total]
  | @cons a b c l hab hl ih =>
    have := BestCount.noise_nonneg (W := W) (show a ≤ b by linarith)
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢; linarith

theorem row (hg : d ≤ g) (M : ℕ) : ∀ k : ℕ, ∀ a, ∃ l, BestWidth.Wide d (a+k*g) (a+(k+M:ℕ)*g) l ∧ l.length = M ∧
    total (Penalised.Local.bias 1) l = M*(g^3/12) := by
  induction M with
  | zero => intro k a; exact ⟨[],.nil _,rfl,by simp [total]⟩
  | succ M ih =>
    intro k a
    obtain ⟨l,h1,h2,h3⟩ := ih (k+1) a
    rw [show k+1+M = k+(M+1) by omega] at h1
    refine ⟨(a+k*g,a+(k+1:ℕ)*g)::l,.cons (by push_cast; linarith) h1,by simp [h2],?_⟩
    simp only [total,List.map_cons,List.sum_cons] at h3 ⊢
    rw [h3]; unfold Penalised.Local.bias; push_cast; ring

theorem row_noise (hd : 0 < d) (hτ : 0 ≤ τ) (W : Path) (M : ℕ) : ∀ k : ℕ, ∃ l, BestWidth.Wide d (k*d) ((k+M:ℕ)*d) l ∧
    l.length = M ∧ total (Penalised.Local.bias 1) l = M*(d^3/12) ∧
      τ*(M-∑ i ∈ Finset.range M, quiet τ d (k+i) W) ≤ total (noise W) l := by
  induction M with
  | zero => intro k; exact ⟨[],.nil _,rfl,by simp [total],by simp [total]⟩
  | succ M ih =>
    intro k
    obtain ⟨l,h1,h2,h3,h4⟩ := ih (k+1)
    rw [show k+1+M = k+(M+1) by omega] at h1
    have e : ((k+1:ℕ):ℝ)*d = k*d+d := by push_cast; ring
    rw [e] at h1
    refine ⟨(k*d,k*d+d)::l,.cons le_rfl h1,by simp [h2],?_,?_⟩
    · simp only [total,List.map_cons,List.sum_cons] at h3 ⊢
      rw [h3]; unfold Penalised.Local.bias; push_cast; ring
    · have q : τ*(1-quiet τ d k W) ≤ noise W (k*d,k*d+d) := by
        unfold quiet
        split_ifs with h
        · simpa using noise_nonneg (W := W) (show (k:ℝ)*d ≤ k*d+d by linarith)
        · simpa using not_lt.mp h
      have es : ∑ i ∈ Finset.range (M+1), quiet τ d (k+i) W =
          quiet τ d k W+∑ i ∈ Finset.range M, quiet τ d (k+1+i) W := by
        rw [Finset.sum_range_succ',add_comm]
        exact congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => by rw [show k+(i+1) = k+1+i by omega])
      simp only [total,List.map_cons,List.sum_cons] at h4 ⊢
      rw [es]; push_cast; linarith

/-- With m > L/(2d) bins some partition has much noise. The same bins serve for all m. -/
theorem crowd (hd : 0 < d) (hd' : 4*d ≤ 1) (hτ : 0 ≤ τ) (W : Path) {m : ℕ} (h1 : L < m*(2*d)) (h2 : m*d ≤ L) :
    ∃ l, BestWidth.Wide d 0 L l ∧ l.length = m ∧ total (Penalised.Local.bias 1) l ≤ 2*L ∧
      τ*(⌊L/(4*d)⌋₊-∑ i ∈ Finset.range ⌊L/(4*d)⌋₊, quiet τ d i W) ≤ total (noise W) l := by
  have hL : 0 ≤ L := le_trans (by positivity) h2
  set n := ⌊L/(4*d)⌋₊
  have hn : (n:ℝ)*(4*d) ≤ L := by
    have := Nat.floor_le (show 0 ≤ L/(4*d) by positivity)
    rwa [le_div_iff₀ (by positivity)] at this
  have hnm : n < m := by
    have : (n:ℝ) < m := by
      by_contra hc
      have : (m:ℝ)*(4*d) ≤ n*(4*d) := mul_le_mul_of_nonneg_right (not_lt.mp hc) (by positivity)
      nlinarith
    exact_mod_cast this
  obtain ⟨M,rfl⟩ := Nat.exists_eq_add_of_lt hnm
  set K := M+1
  have hK : ((n+M+1:ℕ):ℝ) = n+K := by simp only [K]; push_cast; ring
  rw [hK] at h1 h2
  have hK0 : (0:ℝ) < K := by simp only [K]; positivity
  set g := (L-n*d)/K
  have hKg : (K:ℝ)*g = L-n*d := by simp only [g]; field_simp
  have hg1 : d ≤ g := by rw [le_div_iff₀ hK0]; linarith
  have hg2 : g ≤ 4*d := by
    rw [div_le_iff₀ hK0]; nlinarith
  obtain ⟨l,a1,a2,a3,a4⟩ := row_noise hd hτ W n 0
  obtain ⟨l',b1,b2,b3⟩ := row hg1 K 0 (n*d)
  simp only [Nat.cast_zero,zero_mul,zero_add,add_zero] at a1 a4 b1
  rw [hKg,add_sub_cancel] at b1
  refine ⟨l++l',a1.join b1,by simp only [List.length_append,a2,b2,K]; omega,?_,?_⟩
  · rw [total_append,a3,b3]
    have hg0 : 0 ≤ g := hd.le.trans hg1
    have c1 : (n:ℝ)*(d^3/12) ≤ L := by
      have : d^2 ≤ 1 := by nlinarith
      have : (n:ℝ)*d*d^2 ≤ n*d*1 := by gcongr
      nlinarith [show 0 ≤ (n:ℝ)*d by positivity]
    have c2 : (K:ℝ)*(g^3/12) ≤ L := by
      have : g^2 ≤ 1 := by nlinarith
      have : (K:ℝ)*g*g^2 ≤ K*g*1 := by gcongr
      nlinarith [show 0 ≤ (n:ℝ)*d by positivity]
    linarith
  · rw [total_append]
    linarith [Wide.noise_nonneg (W := W) hd b1]

theorem quiet_mean (hd : 0 < d) (hτ : 0 ≤ τ) (i : ℕ) : Integrable (quiet τ d i) wiener ∧
    ∫ W, quiet τ d i W ∂wiener ≤ 2*√τ := by
  classical
  have hi : (0:ℝ) ≤ i*d := by positivity
  have hl := law hi hd
  have hm : MeasurableSet {V : Path | V 1 ∈ Icc (-√τ) √τ} := (ContinuousMap.measurable_eval 1) measurableSet_Icc
  have e1 (W : Path) : W (i*d+d)-W (i*d) = √d*look (i*d) d W 1 := by
    change _ = √d*((W (i*d+d*max 1 0)-W (i*d))/√d)
    rw [max_eq_left zero_le_one,mul_one,mul_div_cancel₀ _ (Real.sqrt_pos.mpr hd).ne']
  have hc : Continuous fun W : Path => noise W (i*d,i*d+d) := by unfold noise; fun_prop
  have hq : Measurable (quiet τ d i) := by
    unfold quiet
    exact Measurable.ite (isOpen_lt hc continuous_const).measurableSet measurable_const measurable_const
  have le (W : Path) : quiet τ d i W ≤ (look (i*d) d ⁻¹' {V : Path | V 1 ∈ Icc (-√τ) √τ}).indicator 1 W := by
    by_cases hW : noise W (i*d,i*d+d) < τ
    · have : W ∈ look (i*d) d ⁻¹' {V : Path | V 1 ∈ Icc (-√τ) √τ} := by
        change look (i*d) d W 1 ∈ Icc (-√τ) √τ
        unfold noise at hW
        simp only [e1,add_sub_cancel_left,mul_pow,Real.sq_sqrt hd.le] at hW
        rw [mul_div_cancel_left₀ _ hd.ne'] at hW
        exact abs_le.mp (Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact hW.le))
      rw [indicator_of_mem this]; exact (quiet_bounds ..).2
    · have : quiet τ d i W = 0 := by unfold quiet; exact ite_eq_right hW
      rw [this]; exact indicator_nonneg (fun _ _ => zero_le_one) _
  have hI : Integrable (quiet τ d i) wiener := Integrable.of_bound hq.aestronglyMeasurable 1 (ae_of_all _ fun W => by
    rw [Real.norm_of_nonneg (quiet_bounds ..).1]; exact (quiet_bounds ..).2)
  refine ⟨hI,(integral_mono hI ((integrable_const (1:ℝ)).indicator (hl.measurable hm)) le).trans ?_⟩
  change ∫ W, (look (i*d) d ⁻¹' {V : Path | V 1 ∈ Icc (-√τ) √τ}).indicator 1 W ∂wiener ≤ _
  rw [integral_indicator_one (hl.measurable hm),hl.measureReal_preimage hm.nullMeasurableSet]
  have hz := wiener_brownian.toIsPreBrownianReal.hasLaw_eval 1
  have h2 : wiener.real {V : Path | V 1 ∈ Icc (-√τ) √τ} = (gaussianReal 0 1).real (Icc (-√τ) √τ) := by
    rw [← hz.map_eq,map_measureReal_apply (ContinuousMap.measurable_eval _) measurableSet_Icc]; rfl
  rw [h2]
  refine (Penalised.Extreme.Fast.LongResponse.Phase.normal_interval (by linarith [Real.sqrt_nonneg τ])).trans ?_
  have h5 : (√(2*Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi]))
  have := Real.sqrt_nonneg τ
  nlinarith

end OracleCount.BestCount
