module
public import BestWidth.Cuts
public import Penalised.Localize
import Mathlib.Tactic

/-! A sharp peak of the path is a cut of the best fit, also when the least width is slightly above one. -/
open Set
noncomputable section
@[expose] public section
namespace OracleCount.BestWidth
open Penalised Penalised.Local

variable {v P L R a b c s t τ ε : ℝ} {l m : List Bin} {y : ℝ → ℝ}

/-- The fit l has the largest energy minus price, among all bins of width at least v. -/
def Best (v : ℝ) (y : ℝ → ℝ) (P L R : ℝ) (l : List Bin) : Prop :=
  Wide v L R l ∧ ∀ k, Wide v L R k → total (Local.energy y) k-P*k.length ≤ total (Local.energy y) l-P*l.length

theorem scale_wide (hv : 0 < v) (h : Tiles a b l) : Wide v (v*a) (v*b) (l.map (scaleBin v)) := by
  induction h with
  | nil => exact .nil _
  | cons hab _ ih => exact .cons (by nlinarith) ih

theorem scale_energy (hv : 0 < v) (y : ℝ → ℝ) (l : List Bin) :
    total (Local.energy y) (l.map (scaleBin v)) = total (Local.energy fun x => y (v*x)) l/v := by
  induction l with
  | nil => simp [total]
  | cons e l ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih,add_div]
    congr 1
    simp only [Local.energy,scaleBin]
    rw [← mul_sub,div_mul_eq_div_div_swap]

/-- A sharp peak forces a cut. -/
theorem peak_cut (hv : 1 ≤ v) (hv' : v ≤ 1+1/10^5) (hε : ε ≤ 1/10^6) (hP : 0 ≤ P) (hP' : P ≤ 1/2000)
    (hl : Best v y P L R l) (hL : L ≤ c-5) (hR : c+5 ≤ R)
    (ht : ∀ x, |x-c| ≤ 51/10 → |y x-tent c x| ≤ ε) (hτ : |τ-c| ≤ 1/64)
    (hc : ∀ x, |x-c| ≤ 1/16 → |τ-x|/3 ≤ y τ-y x) : CutAt v L R τ l := by
  have hv0 : 0 < v := by linarith
  obtain ⟨k,hk,rfl⟩ := hl.1.tiles hv0
  set c' := c/v
  set y' : ℝ → ℝ := fun x => y (v*x)
  have ec : v*c' = c := mul_div_cancel₀ _ hv0.ne'
  have move (x : ℝ) : v*x-c = v*(x-c') := by rw [mul_sub,ec]
  have hbest : BestEnergy y' (v*P) (L/v) (R/v) k := by
    intro j hj
    have h1 := scale_wide hv0 hj
    rw [mul_div_cancel₀ _ hv0.ne',mul_div_cancel₀ _ hv0.ne'] at h1
    have h2 := hl.2 _ h1
    rw [scale_energy hv0,scale_energy hv0,List.length_map,List.length_map] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 hv0.le
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ hv0.ne',mul_div_cancel₀ _ hv0.ne'] at h3
    linarith
  have near (x r : ℝ) (h : |x-c'| ≤ r) : |v*x-c| ≤ v*r := by
    rw [move,abs_mul,abs_of_pos hv0]; exact mul_le_mul_of_nonneg_left h hv0.le
  have tube (x : ℝ) (h : |x-c'| ≤ 5) : |y' x-tent c' x| ≤ 1/16000 := by
    have h1 := ht (v*x) ((near x 5 h).trans (by linarith))
    have h2 : |tent c (v*x)-tent c' x| ≤ (v-1)*5 := by
      have e : |v*x-c| = v*|x-c'| := by rw [move,abs_mul,abs_of_pos hv0]
      have h3 : (v-1)*|x-c'| ≤ (v-1)*5 := mul_le_mul_of_nonneg_left h (by linarith)
      have h4 : abs (|v*x-c|-|x-c'|) ≤ (v-1)*5 := by
        rw [e,show v*|x-c'|-|x-c'| = (v-1)*|x-c'| by ring,abs_of_nonneg (mul_nonneg (by linarith) (abs_nonneg _))]
        exact h3
      unfold tent
      refine (abs_max_sub_max_le_abs _ _ _).trans ?_
      rw [sub_sub_sub_cancel_left,abs_sub_comm]; exact h4
    have := abs_le.mp h1
    have := abs_le.mp h2
    exact abs_le.mpr ⟨by simp only [y']; linarith,by simp only [y']; linarith⟩
  have hL' : L/v ≤ c'-4 := by
    rw [div_le_iff₀ hv0,sub_mul,mul_comm c',ec]; linarith
  have hR' : c'+4 ≤ R/v := by
    rw [le_div_iff₀ hv0,add_mul,mul_comm c',ec]; linarith
  have hvP : 0 ≤ v*P := by positivity
  have knots := energy_knots hk hbest hL' hR' (r := 1/32) (by norm_num) le_rfl (δ := 1/16000) (by norm_num)
    (by rw [abs_of_nonneg hvP]; nlinarith) (fun x h1 h2 => tube x (abs_le.mpr ⟨by linarith,by linarith⟩))
  obtain ⟨a,x,b,left,right,ha,hx,hb,hA,hB,rfl⟩ := three_consecutive hk le_rfl knots
  set τ' := τ/v
  have eτ : v*τ' = τ := mul_div_cancel₀ _ hv0.ne'
  have hτ' : |τ'-c'| ≤ 1/32 := by
    have : |v*τ'-c| = v*|τ'-c'| := by rw [move,abs_mul,abs_of_pos hv0]
    rw [eτ] at this
    nlinarith [abs_nonneg (τ'-c')]
  have gain := pin_gain (y := y') (τ := τ') le_rfl ha hx hb hτ' (fun x h => (tube x (by linarith)).trans (by norm_num))
    (fun x h => by
      have h1 := hc (v*x) ((near x _ h).trans (by linarith))
      simp only [y',eτ]
      have : |τ-v*x| = v*|τ'-x| := by rw [← eτ,← mul_sub,abs_mul,abs_of_pos hv0]
      rw [this] at h1
      nlinarith [abs_nonneg (τ'-x)])
  have ha' := abs_le.mp ha
  have hb' := abs_le.mp hb
  have hx' := abs_le.mp hx
  have ht' := abs_le.mp hτ'
  have alt : Tiles (L/v) (R/v) (left++[(a,τ'),(τ',b)]++right) :=
    (hA.join (.cons (by linarith) (.cons (by linarith) (.nil _)))).join hB
  have h := hbest _ alt
  have pair (z : ℝ) : total (Local.energy y') (left++[(a,z),(z,b)]++right) =
      total (Local.energy y') left+pairFit y' a z b+total (Local.energy y') right := by
    simp only [total_append]
    congr 2
    simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Local.energy,pairFit]
    ring
  rw [pair,pair] at h
  simp only [List.length_append,List.length_cons,List.length_nil] at h
  have hx2 : x = τ' := by
    have : |τ'-x| ≤ 0 := by linarith
    linarith [sub_eq_zero.mp (abs_nonpos_iff.mp this)]
  subst hx2
  have t1 : Tiles (L/v) τ' (left++[(a,τ')]) := hA.join (.cons (by linarith) (.nil _))
  have t2 : Tiles τ' (R/v) ((τ',b)::right) := .cons (by linarith) hB
  have w1 := scale_wide hv0 t1
  have w2 := scale_wide hv0 t2
  rw [eτ] at w1 w2
  rw [mul_div_cancel₀ _ hv0.ne'] at w1 w2
  exact ⟨_,_,w1,w2,by simp⟩

/-- Fits with least total cost have the largest energy. -/
theorem cost_energy (hv : 1 ≤ v) (hl : Wide v s t l) (hm : Wide v s t m) (W : Path) (θ p u K : ℝ) {M : ℝ} (hM : 0 < M) :
    total (cost W θ p 0) l-total (cost W θ p 0) m =
      M^2*((total (Local.energy (recentered W θ M u K)) m-p/M^2*m.length)-
        (total (Local.energy (recentered W θ M u K)) l-p/M^2*l.length)) := by
  have h1 := (hl.tiles_one hv).cost_score W θ p
  have h2 := (hm.tiles_one hv).cost_score W θ p
  have e := recentered_eq W θ u K hM
  rw [(hl.tiles_one hv).rescale W θ p M _ _ _ e] at h1
  rw [(hm.tiles_one hv).rescale W θ p M _ _ _ e] at h2
  have e2 (x : ℝ) : M^2*(p/M^2*x) = p*x := by field_simp
  rw [mul_sub,mul_sub,mul_sub,e2,e2]
  linarith

theorem best_of_cost (hv : 1 ≤ v) (hl : Wide v L R l) {W : Path} {θ p : ℝ}
    (h : ∀ k, Wide v L R k → total (cost W θ p 0) l ≤ total (cost W θ p 0) k) (u K : ℝ) {M : ℝ} (hM : 0 < M) :
    Best v (recentered W θ M u K) (p/M^2) L R l := by
  refine ⟨hl,fun k hk => ?_⟩
  have h1 := cost_energy hv hl hk W θ p u K hM
  have h2 := h k hk
  have h3 : 0 < M^2 := by positivity
  by_contra h4
  nlinarith [mul_pos h3 (sub_pos.mpr (not_le.mp h4))]

/-- **A block with a sharp peak forces a cut at the peak**, in every best fit with least width v on [0,T]. -/
theorem block_cut {M θ p T : ℝ} {i : ℕ} {W : Path} {x₀ : Clock} (hv : 1 ≤ v) (hv' : v ≤ 1+1/10^5) (hM : 0 < M)
    (hε0 : 0 < ε) (hε : ε ≤ 1/10^7) (hθ : |θ| ≤ M*ε/144) (hp : 0 ≤ p) (hpM : p ≤ M^2/2000)
    (hpk : Peak M ε (1/16) (block i W) x₀) (hT : 12*(i:ℝ)+12 ≤ T) (hl : Wide v 0 T l)
    (h : ∀ k, Wide v 0 T k → total (cost W θ p 0) l ≤ total (cost W θ p 0) k) :
    CutAt v 0 T (12*i+x₀) l ∧ |(x₀:ℝ)-6| ≤ 2*ε := by
  set u : ℝ := 12*i
  have hu : 0 ≤ u := by positivity
  have hM2 : 0 < M^2 := by positivity
  have hk : |θ/(2*M)| ≤ ε/144 := by
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*M),div_le_iff₀ (by positivity)]
    nlinarith
  have drift := hpk.drift hk (by linarith)
  have eY (x : Clock) : recentered W θ M u (W u) (u+x) = block i W x/M+θ/(2*M)*(x:ℝ)^2 := by
    simp only [recentered,block,shift,ContinuousMap.coe_mk,max_eq_left x.2.1,add_sub_cancel_left]
    rw [add_comm (x:ℝ)]
    push_cast; rfl
  have six : (6:ℝ) ∈ Icc (0:ℝ) 12 := by constructor <;> norm_num
  have h6 : |(x₀:ℝ)-6| ≤ 2*ε := by
    have h1 := hpk.2.2 ⟨6,six⟩ (by simp)
    have h2 := abs_le.mp (hpk.2.1 ⟨6,six⟩)
    have h3 := abs_le.mp (hpk.2.1 x₀)
    have h4 : tent 6 6 = 3/2 := by norm_num [tent]
    have h5 : tent 6 (x₀:ℝ) = 3/2-|(x₀:ℝ)-6| := max_eq_left (by linarith [hpk.1])
    simp only at h1 h2
    rw [h4] at h2; rw [h5] at h3
    linarith [abs_nonneg ((x₀:ℝ)-6)]
  refine ⟨?_,h6⟩
  refine peak_cut (c := u+6) (ε := 2*ε) hv hv' (by linarith) (by positivity) ?_
    (best_of_cost hv hl h u (W u) hM) (by linarith) (by linarith) (fun x hx => ?_) ?_ fun x hx => ?_
  · rw [div_le_iff₀ hM2]; linarith
  · obtain ⟨h1,h2⟩ := abs_le.mp hx
    have h3 := (drift ⟨x-u,by constructor <;> linarith⟩).1
    rw [← eY] at h3
    simp only [add_sub_cancel] at h3
    have : tent 6 (x-u) = tent (u+6) x := by unfold tent; rw [show x-u-6 = x-(u+6) by ring]
    rwa [this] at h3
  · rw [add_sub_add_left_eq_sub]; linarith
  · obtain ⟨h1,h2⟩ := abs_le.mp hx
    have h3 := (drift ⟨x-u,by constructor <;> linarith⟩).2 (by rwa [show x-u-6 = x-(u+6) by ring])
    rw [← eY,← eY] at h3
    simp only [add_sub_cancel] at h3
    rwa [show (x₀:ℝ)-(x-u) = u+x₀-x by ring] at h3

end OracleCount.BestWidth
