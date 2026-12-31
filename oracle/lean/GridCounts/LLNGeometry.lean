module
public import GridCounts.LLNWindow
public import GridCounts.ConeSampleExample
import Mathlib.Tactic

/-! # A growing block of adjacent windows on the original grid

For oracle/notes/ratio-one-general.md, §5, Step 4.
Start at the first knot at or above one quarter. Use floor(G/T) cells
per window and floor(T/4) windows, with centres at their midpoints.
-/

open Filter Real Set
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.GridCone

/-- The global lattice addresses of the endpoints and the interior knots. -/
structure LatticeBlock (T G : ℝ) {m : ℕ} (d : ℝ)
    (w : Fin m → CountWindow T (G/T) 1) : Prop where
  size : m = ⌊T/4⌋₊
  width : d = (⌊G/T⌋₊ : ℝ)/G
  cells : ∀ i, (w i).k = ⌊G/T⌋₊
  start : ∀ i, (w i).l = (⌈G/4⌉₊ : ℝ)/G + i.val*d
  stop : ∀ i, (w i).r = (w i).l + d
  center : ∀ i, (w i).x = (w i).l + d/2
  site : ∀ i j, ((w i).t j).val = ((⌈G/4⌉₊ + i.val*⌊G/T⌋₊ + j.val : ℕ) : ℝ)/G

private theorem lattice_window {T G l : ℝ} {k : ℕ} (ht : 0 < T) (hg : 0 < G)
    (hk : 0 < k) (hl : 0 ≤ l) (hr : l + k/G ≤ 1) (hd : k/G ≤ 1/T) :
    ∃ w : CountWindow T (G/T) 1, w.k = k ∧ w.l = l ∧ w.r = l + k/G ∧
      w.x = l + k/G/2 ∧ ∀ j, (w.t j).val = l + j.val/G := by
  let t : Fin (k+1) → Icc l (l + k/G) := fun j => ⟨l + j.val/G,by
    have hj : (j.val : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    exact ⟨le_add_of_nonneg_right (by positivity),
      add_le_add_right (div_le_div_of_nonneg_right hj hg.le) _⟩⟩
  have hgrid : WindowGrid T (G/T) (l + k/G/2) 1 t := by
    have : 0 < 1/T := by positivity
    refine ⟨ht,by positivity,hl,hr,by linarith,by linarith,by simp [t],by simp [t],?_⟩
    intro j
    simp only [t,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
    field_simp
    ring
  exact ⟨⟨k,l,l+k/G,l+k/G/2,t,hk,hgrid⟩,rfl,rfl,rfl,rfl,fun _ => rfl⟩

private theorem lattice_width {T G : ℝ} (hT : 8 ≤ T) (hΛ : 2 ≤ G/T) :
    let d := (⌊G/T⌋₊ : ℝ)/G
    let m := ⌊T/4⌋₊
    0 < d ∧ d ≤ 1/T ∧ 1/16 ≤ (m : ℝ)*d ∧ (m : ℝ)*d ≤ 1/4 := by
  intro d m
  have ht : 0 < T := by linarith
  have hg : 0 < G := (show 0 < 2*T by positivity).trans_le ((le_div_iff₀ ht).mp hΛ)
  have hm : T/8 ≤ (m : ℝ) := by unfold m; linarith [Nat.lt_floor_add_one (T/4)]
  have hk : G/T/2 ≤ (⌊G/T⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (G/T)]
  have hlo : 1/(2*T) ≤ d := by
    refine le_trans (b := G/T/2/G) (le_of_eq ?_) (div_le_div_of_nonneg_right hk hg.le)
    field_simp
  have hhi : d ≤ 1/T := by
    refine (div_le_div_of_nonneg_right (Nat.floor_le (by positivity : 0 ≤ G/T)) hg.le).trans_eq ?_
    field_simp
  have hd : 0 < d := lt_of_lt_of_le (by positivity) hlo
  refine ⟨hd,hhi,?_,?_⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul hm hlo (by positivity) (by positivity))
    field_simp
    ring
  · exact (mul_le_mul (Nat.floor_le (by positivity : 0 ≤ T/4)) hhi hd.le
      (by positivity)).trans_eq (by field_simp)

/-- The number of windows grows without bound while their common width
goes to zero. -/
theorem lln_geometry_limit {G : ℕ → ℝ}
    (hfine : Tendsto (fun n => G n / cubeTime n) atTop atTop) :
    Tendsto (fun n => ⌊cubeTime n/4⌋₊) atTop atTop ∧
      Tendsto (fun n => (⌊G n / cubeTime n⌋₊ : ℝ)/G n) atTop (𝓝 0) := by
  have ht : Tendsto cubeTime atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  have bounds := ((ht.eventually_ge_atTop 8).and (hfine.eventually_ge_atTop 2)).mono
    (fun n h => lattice_width h.1 h.2)
  refine ⟨tendsto_nat_floor_atTop.comp (ht.atTop_div_const (by norm_num : (0:ℝ) < 4)),?_⟩
  exact squeeze_zero' (bounds.mono fun n h => h.1.le) (bounds.mono fun n h => h.2.1)
    (ht.const_div_atTop 1)

/-- The same block works for every sufficiently large sample size,
with any prescribed positive upper bound on the spacing. -/
theorem lln_geometry {G : ℕ → ℝ}
    (hfine : Tendsto (fun n => G n / cubeTime n) atTop atTop) {ζ : ℝ} (hζ : 0 < ζ) :
    ∀ᶠ n in atTop, ∃ m : ℕ, 0 < m ∧ ∃ d : ℝ, 0 < d ∧ d ≤ ζ ∧ 1/16 ≤ (m : ℝ)*d ∧
      ∃ w : Fin m → CountWindow (cubeTime n) (G n / cubeTime n) 1,
        (∀ i, (w i).x ∈ Icc (1/4) (1-1/4)) ∧
        (∀ i j, i ≠ j → d ≤ |(w i).x - (w j).x|) ∧
        LatticeBlock (cubeTime n) (G n) d w := by
  have ht : Tendsto cubeTime atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 8,hfine.eventually_ge_atTop 2,
    (ht.const_div_atTop 1).eventually (gt_mem_nhds hζ)] with n hT hΛ hζ'
  let T := cubeTime n
  let g := G n
  let m := ⌊T/4⌋₊
  let k := ⌊g/T⌋₊
  let d := (k : ℝ)/g
  let a := (⌈g/4⌉₊ : ℝ)/g
  let l := fun i : Fin m => a + i.val*d
  change 8 ≤ T at hT
  change 2 ≤ g/T at hΛ
  have htp : 0 < T := by linarith
  have hg : 2*T ≤ g := (le_div_iff₀ htp).mp hΛ
  have hgp : 0 < g := by linarith
  have hm : 0 < m := Nat.floor_pos.mpr (by linarith)
  have hk : 0 < k := Nat.floor_pos.mpr (by linarith)
  obtain ⟨hd,hdt,hlo,hhi⟩ := lattice_width hT hΛ
  have ha : 1/4 ≤ a := (le_div_iff₀ hgp).mpr (by linarith [Nat.le_ceil (g/4)])
  have ha' : a ≤ 1/2 := (div_le_iff₀ hgp).mpr (by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ g/4)])
  have hl (i) : 1/4 ≤ l i := ha.trans (le_add_of_nonneg_right (by unfold d; positivity))
  have hr (i) : l i + d ≤ 1-1/4 := by
    have hi : (i.val : ℝ) + 1 ≤ m := by exact_mod_cast i.isLt
    have hi' : ((i.val : ℝ) + 1)*d ≤ 1/4 :=
      (mul_le_mul_of_nonneg_right hi hd.le).trans hhi
    unfold l
    linarith
  choose w hwk hwl hwr hwx hwt using fun i =>
    lattice_window htp hgp hk (show 0 ≤ l i by linarith [hl i])
      (by change l i + d ≤ 1; linarith [hr i]) hdt
  refine ⟨m,hm,d,hd,hdt.trans hζ'.le,hlo,w,?_,?_,?_⟩
  · intro i
    rw [hwx]
    change l i + d/2 ∈ _
    change 0 < d at hd
    exact ⟨by linarith [hl i],by linarith [hr i]⟩
  · have hstep (i j : Fin m) (hij : i < j) : d ≤ (w j).x - (w i).x := by
      have hij' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
      rw [hwx,hwx]
      unfold l
      linarith only [mul_le_mul_of_nonneg_right hij' hd.le]
    intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · rw [abs_sub_comm]
      exact (hstep i j h).trans (le_abs_self _)
    · exact (hstep j i h).trans (le_abs_self _)
  · refine ⟨rfl,rfl,hwk,hwl,?_,?_,?_⟩
    · intro i
      rw [hwr,hwl]
    · intro i
      rw [hwx,hwl]
    · intro i j
      rw [hwt]
      change a + i.val*d + j.val/g = ((⌈g/4⌉₊ + i.val*k + j.val : ℕ) : ℝ)/g
      unfold a d
      push_cast
      ring

end OracleCount.GridCone
