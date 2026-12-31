module
public import BestCount.Main
import Mathlib.Tactic

/-! Every number m of bins with md ≤ L has an exact least squares fit, so no m is left out of `countRisk`. -/
open MeasureTheory Set Filter Topology
noncomputable section
@[expose] public section
namespace OracleCount.BestCount
open Penalised.Local BestWidth DropCuts

variable {W : Path} {a b d L : ℝ} {m : ℕ} {l : List Bin}

/-- The bins with the cuts x. -/
def binsOf (x : ℕ → ℝ) : ℕ → List Bin
  | 0 => []
  | m+1 => (x 0,x 1)::binsOf (fun i => x (i+1)) m

theorem binsOf_length (m : ℕ) : ∀ x, (binsOf x m).length = m := by
  induction m with
  | zero => intro x; rfl
  | succ m ih => intro x; simp [binsOf,ih]

theorem binsOf_wide (m : ℕ) : ∀ x : ℕ → ℝ, (∀ i < m, x i+d ≤ x (i+1)) → BestWidth.Wide d (x 0) (x m) (binsOf x m) := by
  induction m with
  | zero => intro x _; exact .nil _
  | succ m ih => intro x h; exact .cons (h 0 (by omega)) (ih (fun i => x (i+1)) fun i hi => h (i+1) (by omega))

theorem binsOf_total (F : Bin → ℝ) (m : ℕ) : ∀ x, total F (binsOf x m) = ∑ i ∈ Finset.range m, F (x i,x (i+1)) := by
  induction m with
  | zero => intro x; simp [binsOf,total]
  | succ m ih =>
    intro x
    have := ih fun i => x (i+1)
    rw [Finset.sum_range_succ',← this]
    simp only [binsOf,total,List.map_cons,List.sum_cons]; ring

theorem wide_cuts (hd : 0 < d) (h : BestWidth.Wide d a b l) : ∃ x : ℕ → ℝ, x 0 = a ∧ x l.length = b ∧
    (∀ i < l.length, x i+d ≤ x (i+1)) ∧ (∀ i, x i ∈ Icc a b) ∧ binsOf x l.length = l := by
  induction h with
  | nil a => exact ⟨fun _ => a,rfl,rfl,by simp,by simp,rfl⟩
  | @cons a b c l hab hl ih =>
    obtain ⟨x,h1,h2,h3,h4,h5⟩ := ih
    have := hl.le hd.le
    refine ⟨fun i => Nat.casesOn i a x,rfl,h2,?_,?_,?_⟩
    · rintro (_|i) hi
      · change a+d ≤ x 0; linarith
      · exact h3 i (by simp only [List.length_cons] at hi; omega)
    · rintro (_|i)
      · exact ⟨le_rfl,by change a ≤ c; linarith⟩
      · exact ⟨by linarith [(h4 i).1],(h4 i).2⟩
    · change (a,x 0)::binsOf x l.length = _
      rw [h1,h5]

theorem data_cont (W : Path) : Continuous (data W) := by unfold data; fun_prop

theorem base_cont (W : Path) : Continuous (base W) := by
  have : Continuous fun x => ∫ y in (0:ℝ)..x, W y :=
    intervalIntegral.continuous_primitive (fun _ _ => W.continuous.intervalIntegrable _ _) 0
  unfold base; fun_prop

/-- For every m with md ≤ L there is a best partition with m bins. -/
theorem exists_best (hd : 0 < d) (hm : 0 < m) (hL : m*d ≤ L) (W : Path) : ∃ l, IsBest d L m W l := by
  let K : Set (ℕ → ℝ) := (Set.univ.pi fun _ => Icc 0 L) ∩ ({x | x 0 = 0} ∩ ({x | x m = L} ∩ {x | ∀ i < m, x i+d ≤ x (i+1)}))
  have hK : IsCompact K := by
    refine (isCompact_univ_pi fun _ => isCompact_Icc).inter_right ?_
    refine (isClosed_eq (continuous_apply 0) continuous_const).inter
      ((isClosed_eq (continuous_apply m) continuous_const).inter ?_)
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_le ((continuous_apply i).add continuous_const) (continuous_apply (i+1))
  have hc : ContinuousOn (fun x : ℕ → ℝ => ∑ i ∈ Finset.range m, cost W 1 0 0 (x i,x (i+1))) K := by
    refine continuousOn_finsetSum _ fun i hi => ?_
    have pos : ∀ x ∈ K, x i < x (i+1) := fun x hx => by
      have := hx.2.2.2 i (Finset.mem_range.mp hi); linarith
    refine ContinuousOn.congr (f := fun x : ℕ → ℝ =>
      0-(x (i+1)-x i)*level W (x i) (x (i+1))^2+(base W (x (i+1))-base W (x i))) ?_ fun x hx => cost_level W 0 (pos x hx)
    have a1 : Continuous fun x : ℕ → ℝ => x i := continuous_apply i
    have a2 : Continuous fun x : ℕ → ℝ => x (i+1) := continuous_apply (i+1)
    have c : ContinuousOn (fun x : ℕ → ℝ => level W (x i) (x (i+1))) K := by
      unfold level
      exact (((data_cont W).comp a2).sub ((data_cont W).comp a1)).continuousOn.div (a2.sub a1).continuousOn
        fun x hx => (sub_pos.mpr (pos x hx)).ne'
    exact (continuousOn_const.sub ((a2.sub a1).continuousOn.mul (c.pow 2))).add
      (((base_cont W).comp a2).sub ((base_cont W).comp a1)).continuousOn
  have mem (l : List Bin) (h : BestWidth.Wide d 0 L l) (hl : l.length = m) : ∃ x ∈ K, binsOf x m = l := by
    obtain ⟨x,h1,h2,h3,h4,h5⟩ := wide_cuts hd h
    rw [hl] at h2 h3 h5
    exact ⟨x,⟨fun i _ => h4 i,h1,h2,h3⟩,h5⟩
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨l0,g1,g2,-⟩ := row (d := d) (g := L/m) (by rw [le_div_iff₀ hm0]; linarith) m 0 0
  simp only [Nat.cast_zero,zero_mul,zero_add] at g1
  rw [mul_div_cancel₀ _ hm0.ne'] at g1
  obtain ⟨x0,hx0,-⟩ := mem l0 g1 g2
  obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn ⟨x0,hx0⟩ hc
  refine ⟨binsOf x m,?_,binsOf_length m x,fun k hk hkm => ?_⟩
  · have := binsOf_wide (d := d) m x hx.2.2.2
    rwa [show x 0 = 0 from hx.2.1,show x m = L from hx.2.2.1] at this
  · obtain ⟨y,hy,rfl⟩ := mem k hk hkm
    rw [binsOf_total,binsOf_total]
    exact hmin hy

end OracleCount.BestCount
