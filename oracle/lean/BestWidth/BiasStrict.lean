module
public import BestWidth.SpikeEvent
public import BestWidth.Curvature
import Mathlib.Tactic

/-! At the best width and price the bias is strictly more than one third of the loss. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.BestWidth
open Penalised Penalised.Local

variable {θ p δ t M : ℝ}

/-- The gap event in the j-th block of length 36. -/
def gapAt (θ p M t : ℝ) (j : ℕ) : Set Path := shift (36*j) ⁻¹'
  gapEvent (fun W => cost W θ p 0) (fun W => cost W ((1+t)*θ) ((1+t)*p) 0) M (1/10^9) (60*(t*θ*M))

open Classical in
def gapSum (θ p M t : ℝ) (n : ℕ) (W : Path) : ℝ :=
  ∑ j ∈ Finset.range (n/36), if W ∈ gapAt θ p M t j then 30*(t*θ*M) else 0

theorem block_shift (W : Path) (i j : ℕ) : block i (shift (36*j) W) = block (3*j+i) W := by
  ext ⟨x,h0,h1⟩
  rw [block_eq _ _ h0 h1,block_eq _ _ h0 h1]
  have a1 : 0 ≤ 12*(i:ℝ)+x := by positivity
  have a2 : 0 ≤ 12*(i:ℝ) := by positivity
  simp only [shift,ContinuousMap.coe_mk,max_eq_left a1,max_eq_left a2]
  push_cast
  rw [sub_sub_sub_cancel_right]
  congr 2 <;> ring

theorem untranslate {a b : ℝ} {m : ℕ} {l : List Bin} (h : Tiles (m+a) (m+b) l) :
    ∃ k, Tiles a b k ∧ k.map (translate m) = l := by
  refine ⟨l.map (move (-m)),?_,?_⟩
  · have := (move_wide (Tiles.wide_one h) (-(m:ℝ))).tiles_one le_rfl
    rwa [add_neg_cancel_comm,add_neg_cancel_comm] at this
  · have := unmove (m:ℝ) l
    exact this

theorem ends_unique {a b a' b' : ℝ} {l : List Bin} (h : Tiles a b l) (h' : Tiles a' b' l) (hab : a' < b') : a = a' ∧ b = b' := by
  induction l generalizing a a' with
  | nil => exact absurd (tiles_nil h') hab.ne
  | cons e l ih =>
    obtain ⟨h1,h2,h3⟩ := tiles_cons h
    obtain ⟨g1,g2,g3⟩ := tiles_cons h'
    refine ⟨h1.symm.trans g1,?_⟩
    rcases l with _|⟨e',l⟩
    · rw [← tiles_nil h3,← tiles_nil g3]
    · have h4 := (tiles_mem g3 e' List.mem_cons_self)
      exact (ih h3 g3 (by linarith)).2

/-- **The best fit for slope θ loses for slope (1+t)θ** a fixed amount in each block with a gap. -/
theorem gap_gain (hθ : 0 < θ) (hp : 0 ≤ p) (hM : 0 < M) (hθM : θ ≤ M/10^12) (hpM : p ≤ M^2/2000) (ht : 0 < t)
    {n : ℕ} {W : Path} {l : List Bin} (hl : Tiles 0 n l) (h : total (cost W θ p 0) l = value θ p 0 n W) :
    value ((1+t)*θ) ((1+t)*p) 0 n W+gapSum θ p M t n W ≤ total (cost W ((1+t)*θ) ((1+t)*p) 0) l := by
  classical
  have hg : 0 < 30*(t*θ*M) := by positivity
  have sel (j : ℕ) : ∃ xy : Clock × Clock, W ∈ gapAt θ p M t j → Flank M (1/10^9) (shift (36*j) W) xy.1 xy.2 := by
    by_cases h : W ∈ gapAt θ p M t j
    · obtain ⟨x,y,hxy⟩ := h.1
      exact ⟨(x,y),fun _ => hxy⟩
    · exact ⟨(⟨0,by norm_num⟩,⟨0,by norm_num⟩),fun h' => absurd h' h⟩
  choose xy hxy using sel
  have hopt (k) (hk : Wide 1 0 (n:ℝ) k) : total (cost W θ p 0) l ≤ total (cost W θ p 0) k := by
    rw [h]; exact value_le θ p 0 W (hk.tiles_one le_rfl)
  have hθa : |θ| ≤ M*(1/10^9)/144 := by rw [abs_of_pos hθ]; linarith
  have hbig (j : ℕ) (hj : j < n/36) : 36*((j:ℝ)+1) ≤ n := by
    have : 36*(j+1) ≤ n := by omega
    exact_mod_cast this
  have cuts (j : ℕ) (hg : W ∈ gapAt θ p M t j) : Peak M (1/10^9) (1/16) (block (3*j) W) (xy j).1 ∧
      Peak M (1/10^9) (1/16) (block (3*j+2) W) (xy j).2 := by
    have := hxy j hg
    unfold Flank at this
    rwa [block_shift,block_shift] at this
  obtain ⟨l',h1,h2⟩ := improve (cost W ((1+t)*θ) ((1+t)*p) 0) (d := 1) (d' := 1) (D := 36) one_pos le_rfl
    (fun j => W ∈ gapAt θ p M t j) (fun j => 36*(j:ℝ)+(xy j).1) (fun j => 36*(j:ℝ)+(24+(xy j).2))
    (g := fun _ => 30*(t*θ*M))
    (fun j hj => by
      have a1 := abs_le.mp (cuts j hj).1.1
      have a2 := abs_le.mp (cuts j hj).2.1
      exact ⟨by linarith,by linarith,by linarith⟩) (n/36) n l (Tiles.wide_one hl)
    (fun j hj hg => by
      have hj' := hbig j hj
      have c1 := (block_cut (T := n) le_rfl (by norm_num) hM (by norm_num) (by norm_num) hθa hp hpM (cuts j hg).1
        (by push_cast; linarith) (Tiles.wide_one hl) hopt).1
      have c2 := (block_cut (T := n) le_rfl (by norm_num) hM (by norm_num) (by norm_num) hθa hp hpM (cuts j hg).2
        (by push_cast; linarith) (Tiles.wide_one hl) hopt).1
      rw [show 12*((3*j:ℕ):ℝ)+(xy j).1 = 36*j+(xy j).1 by push_cast; ring] at c1
      rw [show 12*((3*j+2:ℕ):ℝ)+(xy j).2 = 36*j+(24+(xy j).2) by push_cast; ring] at c2
      exact ⟨c1,c2⟩)
    fun j hj hg' u m w e hm => by
      have ec : ((36*j:ℕ):ℝ) = 36*j := by push_cast; ring
      have hm1 := hm.tiles_one le_rfl
      rw [← ec] at hm1
      obtain ⟨k,k1,rfl⟩ := untranslate hm1
      have x0 := (xy j).1.2.1
      have T (θ p : ℝ) {k : List Bin} (hk : Tiles ((xy j).1:ℝ) (24+(xy j).2) k) := hk.translate_total x0 (36*j) W θ p 0
      obtain ⟨k',k2,k3⟩ := gap_use (ι := 30*(t*θ*M)) hg' (hxy j hg') k1 (fun r hr => by
        have hr' := Tiles.wide_one (hr.translate_right (36*j))
        rw [add_comm,add_comm (24+((xy j).2:ℝ)),ec] at hr'
        obtain ⟨c,q1,q2⟩ := tiles_split (e ▸ hl)
        obtain ⟨c',q0,q3⟩ := tiles_split q1
        have q4 := (Tiles.wide_one q0)
        have start : c' = 36*j+(xy j).1 ∧ c = 36*j+(24+(xy j).2) := by
          have : Tiles c' c (k.map (translate (36*j))) := q3
          have a1 := abs_le.mp (cuts j hg').1.1
          have a2 := abs_le.mp (cuts j hg').2.1
          exact ends_unique this (hm.tiles_one le_rfl) (by linarith)
        obtain ⟨rfl,rfl⟩ := start
        have := hopt _ ((q4.join hr').join (Tiles.wide_one q2))
        rw [e] at this
        simp only [total_append] at this
        rw [T θ p hr,T θ p k1] at this
        linarith) hg
      refine ⟨k'.map (translate (36*j)),?_,?_⟩
      · have := Tiles.wide_one (k2.translate_right (36*j))
        rwa [add_comm,add_comm (24+((xy j).2:ℝ)),ec] at this
      · rw [T _ _ k2,T _ _ k1]; linarith
  have := value_le ((1+t)*θ) ((1+t)*p) 0 W (h1.tiles_one le_rfl)
  unfold gapSum
  linarith

theorem gapAt_measurable (θ p M t : ℝ) (j : ℕ) : MeasurableSet (gapAt θ p M t j) :=
  (stationary_shift (36*j)).measurable (gap_measurable (cost_steady θ p 0) (cost_steady _ _ 0) _ _ _)

theorem gapSum_mean (θ p M : ℝ) {c : ℝ} (hg : 0 ≤ t*θ*M) (hc : c*t ≤ wiener.real (gapEvent (fun W => cost W θ p 0)
    (fun W => cost W ((1+t)*θ) ((1+t)*p) 0) M (1/10^9) (60*(t*θ*M)))) :
    ∀ n : ℕ, Integrable (gapSum θ p M t n) wiener ∧
      ((n/36:ℕ):ℝ)*(30*(t*θ*M)*(c*t)) ≤ ∫ W, gapSum θ p M t n W ∂wiener := by
  classical
  intro n
  have hi (j : ℕ) : Integrable (fun W => if W ∈ gapAt θ p M t j then 30*(t*θ*M) else 0) wiener :=
    (integrable_const (30*(t*θ*M))).indicator (gapAt_measurable θ p M t j)
  have hI (j : ℕ) : 30*(t*θ*M)*(c*t) ≤ ∫ W, (if W ∈ gapAt θ p M t j then 30*(t*θ*M) else 0) ∂wiener := by
    have h1 : ∫ W, (if W ∈ gapAt θ p M t j then 30*(t*θ*M) else 0) ∂wiener = wiener.real (gapAt θ p M t j)*(30*(t*θ*M)) :=
      (integral_indicator_const _ (gapAt_measurable θ p M t j))
    have h2 : wiener.real (gapAt θ p M t j) = _ := (stationary_shift (36*j)).measureReal_preimage
      (gap_measurable (cost_steady θ p 0) (cost_steady _ _ 0) _ _ _).nullMeasurableSet
    rw [h1,h2,mul_comm]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  refine ⟨integrable_finsetSum _ fun j _ => hi j,?_⟩
  unfold gapSum
  rw [integral_finsetSum _ fun j _ => hi j]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun j _ => hI j)
  simp

/-- **At the best width and price, bias is strictly more than one third of the loss**, in the limit of long
intervals. The excess a - δR/3 depends only on δ and p, and the bound holds for any choice of exact fits. -/
theorem bias_strict (hδ : 0 < δ) (hp : 0 ≤ p) (hbest : unitRisk δ p = bestUnitRisk) :
    ∃ a > δ*unitRisk δ p/3, ∀ l : ℕ → Path → List Bin,
      (∀ n : ℕ, ∀ᵐ W ∂wiener, Tiles 0 n (l n W) ∧
        total (cost W (δ^(3/2:ℝ)) p 0) (l n W) = value (δ^(3/2:ℝ)) p 0 n W) →
      ∀ᶠ n : ℕ in atTop, ENNReal.ofReal (a*n) ≤
        ∫⁻ W, ENNReal.ofReal (total (bias (δ^(3/2:ℝ))) (l n W)) ∂wiener := by
  have eL : δ*unitRisk δ p = lossConstant (δ^(3/2:ℝ)) p := by unfold unitRisk; field_simp
  rw [eL]
  set θ := δ^(3/2:ℝ)
  have hθ : 0 < θ := by positivity
  obtain ⟨M,hM,hθM,hpM,c,hc,hgap⟩ := gap_mass hθ hp
  set c₁ := 30*(θ*M)*c/72
  have hc₁ : 0 < c₁ := by positivity
  refine ⟨lossConstant θ p/3+c₁/2,by linarith,fun l hl => ?_⟩
  obtain ⟨w,hw0,hw1,hw2,haw⟩ := third_close (show lossConstant θ p/3-c₁/2 < lossConstant θ p/3 by linarith)
  have hu : 1 < 1/w^3 := by
    rw [lt_div_iff₀ (by positivity),one_mul]; exact pow_lt_one₀ hw0.le hw1 (by norm_num)
  have ht : 0 < 1/w^3-1 := sub_pos.mpr hu
  have ht1 : 1/w^3-1 ≤ 1 := by
    have : 1/w^3 ≤ 2 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  set t := 1/w^3-1
  have et : 1/w^3 = 1+t := by unfold t; ring
  have hS := gapSum_mean θ p M (t := t) (by positivity) (hgap t ht ht1)
  refine bias_lower hp hu l hl (S := gapSum θ p M t) (fun n => (hS n).1) (s := c₁*t^2) ?_
    (fun n => (hl n).mono fun W hW => by rw [et]; exact gap_gain hθ hp hM hθM hpM ht hW.1 hW.2) ?_
  · filter_upwards [eventually_ge_atTop 72] with n hn
    refine le_trans ?_ (hS n).2
    have h1 : (n:ℝ)/72 ≤ (n/36:ℕ) := by
      rw [div_le_iff₀ (by norm_num)]
      have : n ≤ (n/36)*72 := by omega
      exact_mod_cast this
    calc c₁*t^2*n = n/72*(30*(t*θ*M)*(c*t)) := by unfold c₁; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
  · have h1 := ray_second hδ hp hbest hw0 hw1
    have e : (c₁*t^2)/t^2 = c₁ := by field_simp
    change _ < (_+c₁*t^2)/t^2
    rw [add_div,e]
    change _ ≤ _/t^2 at h1
    linarith

end OracleCount.BestWidth
