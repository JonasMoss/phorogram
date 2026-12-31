module
public import GridCounts.StableTollAppend
import Mathlib.Tactic

/-! # Forcing the knot on the chosen prefix

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
Extend the best prefix to the predecessor using the reference path.
The prefix test requires only a small increase in savings, even if
savings accumulated earlier are large.
-/

open Real MeasureTheory ProbabilityTheory Filter Finset
open Set (Icc)
open scoped Topology NNReal ENNReal Classical
noncomputable section
@[expose] public section
namespace OracleCount.GridCone
open OracleCount.Penalised.Local

variable {S : Set ℝ} {l r a b z e f s R σ γ v d c : ℝ} {W V : ℝ → ℝ}
    {x y : ℕ → ℝ} {i j m n : ℕ}
    {rule : ℝ → Finset ℝ → ℝ}

variable {k : ℕ}

theorem Route.toll_prefix_switch (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (hi : i+2 ≤ k) (hk : k ≤ j) (hw : x (i+1)-x i ≤ s)
    (hσ : |σ| = 1) (hR : 0 < R) (hsz : 0 < s) (hn : 0 < n)
    (hcost : 2*γ*s < R/n*R)
    (he : R ≤ σ*(W (x (i+1)) - splitChord W (x (i+1)) (x i) (x (i+2))))
    (hg : tollGain S l x (fee W id v) k - tollGain S l x (fee W id v) i ≤ γ)
    (ha : visitAvoid S l (x k) (x (i+1)) v γ W) :
    visitSwitch S l (x k) (x (i+1)) v γ (-(σ*(R/n))) n W := by
  have hix := hx.site (show i ≤ j by omega)
  have hi' := hs.subset (Set.inter_subset_inter_right S (Set.Icc_subset_Icc le_rfl hix.2.2))
  have hk' := hs.subset (Set.inter_subset_inter_right S
    (Set.Icc_subset_Icc le_rfl (hx.site hk).2.2))
  have hl : l ∈ S := hx.left ▸ hx.mem _ (Nat.zero_le _)
  obtain ⟨y,m,hy,_,hy'⟩ := mem_routeCosts.mp
    (segment_min hi' hl hix.1 hix.2.1 (fee W id v)).1
  obtain ⟨w,hw',_,hr,hc⟩ := hx.toll_append hy (show i ≤ k by omega) hk (fee W id v)
  refine hw'.visit_switch hk' (i:=m) (by omega) (hr 1 (by omega)) ?_ hσ hR hsz hn hcost ?_ ?_ ha
  · simpa using (show x (i+1)-w (m+0) ≤ s by rw [hr 0 (by omega),Nat.add_zero]; exact hw)
  · rw [hr 2 (by omega),show w m = x i by simpa using hr 0 (by omega)]
    exact he
  intro z b hz
  have hm := (hz.minimum (P:=fun _ _ => True) trivial hk' (fee W id v)).2
    (mem_routeCosts.mpr ⟨z,b,hz,trivial,rfl⟩)
  change segmentValue S l (x k) _ ≤ _ at hm
  unfold tollGain at hg
  linarith only [hm,hg,hc,hy',pathCost_add (fee W id v) x (Nat.zero_le i) (show i ≤ k by omega)]

theorem Route.toll_force (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (ox : BestPath S (fee W id 0) x j) (hf : uniqueFirst S (fee W id 0))
    (hi : i+2 ≤ k) (hk : k ≤ j) (hw : x (i+1)-x i ≤ s) (hw' : x (i+2)-x (i+1) ≤ s)
    (hσ : |σ| = 1) (hR : 0 < R) (hsz : 0 < s) (hn : 0 < n)
    (hcost : 2*γ*s < R/n*R)
    (he : R ≤ σ*(W (x (i+1)) - splitChord W (x (i+1)) (x i) (x (i+2))))
    (hm : ¬ visitAvoid S l r (x (i+2)) 0 (6*s*R) W)
    (hb : rule (x (i+1)) ((Finset.Icc (i+2) j).image x) = x k)
    (hg : tollGain S l x (fee W id v) k - tollGain S l x (fee W id v) i ≤ γ)
    (ha : visitAvoid S l (x k) (x (i+1)) v γ W) :
    tollSwitch S l r (x (i+1)) s R v γ (-(σ*(R/n))) n rule W := by
  have hj := hi.trans hk
  have hi' := hx.inc i (by omega)
  have hj' := hx.inc (i+1) hj
  have hchoice := hx.toll_tail_choice hs ox hf hj (x (i+1)) rule
  rw [hb] at hchoice
  have hrad := ox.toll_radius hj
  have hl : R ≤ splitRadius (x (i+1)) (x i) (x (i+2)) := by
    refine (he.trans (le_abs_self _)).trans ?_
    rwa [abs_mul,hσ,one_mul]
  refine ⟨hx.interior (d:=s) ⟨i,hj,rfl,hw,hw'⟩,?_,⟨_,hx.site hj⟩,⟨_,hx.site hk⟩,hj',
    ⟨hm,x,j,hx.turnNear_of_best hs ox le_rfl,i,hj,rfl,rfl,hw,hw',hl⟩,hchoice,
    hx.toll_prefix_switch hs hi hk hw hσ hR hsz hn hcost he hg ha⟩
  intro b hb hbn h
  have hr : (b:ℝ)*(R/n) ≤ R := by
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hbn) (by positivity : 0 ≤ R/n)).trans_eq ?_
    exact mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)
  let V := fun t => W t + if t=x (i+1) then (b:ℝ)*(-(σ*(R/n))) else 0
  have hv (t) (_ : t ∈ S ∩ Icc l r) :
      V t = W t + if t=x (i+1) then -(σ*((b:ℝ)*(R/n))) else 0 := by
    unfold V
    rw [show -(σ*((b:ℝ)*(R/n))) = b*(-(σ*(R/n))) by ring]
  have hd := hx.turn_cost_drop hj rfl hw hσ (by positivity) hr hv he
  obtain ⟨y,m,hy,hno,hy'⟩ := (visitAvoid.iff_costs hs).mp h
  have hy' : pathCost (fee V id 0) y 0 m ≤ pathCost (fee V id 0) x 0 j + 0 := hy' hx
  rw [hy.turn_cost_same 0 m le_rfl (fun a _ h h' => hno ⟨a,h,h'⟩) hv] at hy'
  have hlt := lt_of_lt_of_le (by positivity) hd
  linarith only [hy',hlt,(hx.turnNear_of_best hs ox (le_refl 0)).le hs hy]

end OracleCount.GridCone
