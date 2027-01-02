module
public import Patterns.WindowPatch
import Mathlib.Tactic

/-! # Cheap replacements on a flat path

See oracle/notes/split-patterns.md, section 7.2. Divide horizontal
coordinates by the root length and path heights by its square. The
total cost scales cubically. One fixed fine tree therefore works for
all roots meeting the central window, even arbitrarily long ones.
-/
noncomputable section
@[expose] public section
namespace OracleCount.Patterns.Window
open MeasureTheory ProbabilityTheory Filter Set Grouping Real
open OracleCount.Penalised.Local
open scoped NNReal Topology

variable {ι κ : Type} {S : ι → Pattern} {T : κ → Pattern} {u : PTree T}
    {l r L c η ε g a s : ℝ} {w v : ℝ → ℝ} {n : ℕ}

theorem raw (w : ℝ → ℝ) (h : l < r) :
    bill 1 w l r = (r-l)^3/12 + (w r-w l)^2/(r-l) := by
  simp [bill,abs_of_pos (sub_pos.mpr h)]

theorem change_root (t : PTree S) (f : Cost) (a s l r : ℝ) :
    t.fold f (a+s*l) (a+s*r) =
      t.fold (fun x y => f (a+s*x) (a+s*y)) l r := by
  induction t generalizing l r with
  | leaf => rfl
  | node i d ih => simp only [PTree.fold,affine_knot,ih]

theorem fold_mul (t : PTree S) (f : Cost) (k l r : ℝ) :
    t.fold (fun x y => k * f x y) l r = k * t.fold f l r := by
  induction t generalizing l r with
  | leaf => rfl
  | node i d ih => simp only [PTree.fold,ih,Finset.mul_sum]

theorem normalized (t : PTree S) (w : ℝ → ℝ) (a z : ℝ) (hs : 0 < s) :
    t.fold (bill 1 w) a (a+s) =
      t.fold (cost s (fun x => w (a+s*x)-z)) 0 1 := by
  have e := change_root t (bill 1 w) a s 0 1
  simp only [mul_zero,add_zero,mul_one] at e
  rw [e]
  have eq (p : ℝ × ℝ) (hp : p ∈ t.bins 0 1) :
      bill 1 w (a+s*p.1) (a+s*p.2) =
        cost s (fun x => w (a+s*x)-z) p.1 p.2 := by
    have h := (t.inside zero_lt_one hp).2.1
    rw [raw w (by gcongr),cost,cube,sub_sub_sub_cancel_right,
      show a+s*p.2-(a+s*p.1) = s*(p.2-p.1) by ring]
    ring
  exact le_antisymm (t.fold_order fun p hp => (eq p hp).le)
    (t.fold_order fun p hp => (eq p hp).ge)

private theorem normalized_sq (t : PTree S) (w : ℝ → ℝ) (a z : ℝ) (hs : 0 < s) :
    t.fold (bill 1 w) a (a+s) =
      s^3 * t.fold (cost 1 (fun x => (w (a+s*x)-z)/s^2)) 0 1 := by
  rw [normalized t w a z hs,← fold_mul]
  have eq (p : ℝ × ℝ) (hp : p ∈ t.bins 0 1) :
      cost s (fun x => w (a+s*x)-z) p.1 p.2 =
        s^3 * cost 1 (fun x => (w (a+s*x)-z)/s^2) p.1 p.2 := by
    have h := sub_pos.mpr (t.inside zero_lt_one hp).2.1
    unfold cost
    field_simp
  exact le_antisymm (t.fold_order fun p hp => (eq p hp).le)
    (t.fold_order fun p hp => (eq p hp).ge)

theorem cube_total (t : PTree S) {b : ℝ} (h : ∀ e ∈ t.bins 0 1, e.2-e.1 ≤ b) :
    t.fold cube 0 1 ≤ b^2 := by
  have h₀ : b^2 = b^2*1-b^2*0 := by ring
  refine le_trans ?_ h₀.ge
  apply t.charge_le (fun x => b^2*x)
  intro e he
  have hw := sub_pos.mpr (t.inside zero_lt_one he).2.1
  unfold cube
  rw [← mul_sub,pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.le (h e he) 2) hw.le

private theorem fine_tree [Nonempty ι] (hf : Fine S η) (hη : η ≤ 1) (k : ℕ) :
    ∃ t : PTree S, ∀ x y : ℝ, x < y → ∀ e ∈ t.bins x y, e.2-e.1 ≤ (1-η)^k * (y-x) := by
  induction k with
  | zero =>
    refine ⟨.leaf,?_⟩
    intro x y h e he
    rw [PTree.bins,Finset.mem_singleton] at he
    simp [he]
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih
    let i := Classical.arbitrary ι
    refine ⟨.node i (fun _ => t),?_⟩
    intro x y h e he
    rw [PTree.bins] at he
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp he
    obtain ⟨j',_,hle⟩ := (S i).other j
    have hp : (S i).p j ≤ 1-η := by linarith [hf.le i j']
    refine (ht _ _ ((S i).knot_lt h j) _ hj).trans ?_
    rw [Pattern.knot_diff,pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp (sub_pos.mpr h).le)
      (pow_nonneg (sub_nonneg.mpr hη) _)

def Cheap (S : ι → Pattern) (u : PTree T) (n : ℕ) (η k : ℝ) (w : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, η ≤ y-x → x ≤ center n + 1 → center n - 1 ≤ y →
    stage S u n w x y ≤ k*(y-x)^3

theorem cheap [Nonempty ι] (hf : Fine S η) (hη : η ≤ 1) (u : PTree T)
    {k : ℝ} (hk : 0 < k) :
    ∃ ε > (0:ℝ), ∀ n w, Flat ε (center n) w → Cheap S u n η k w := by
  have hη' := hf.pos
  obtain ⟨N,hN⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr hη) (by linarith : 1-η < 1)).eventually
    (gt_mem_nhds (show 0 < min 1 k from lt_min one_pos hk))).exists
  obtain ⟨t,ht⟩ := fine_tree hf hη N
  have hcube : t.fold cube 0 1 ≤ k := by
    refine (cube_total (b := (1-η)^N) t (fun e he =>
      by simpa using ht 0 1 zero_lt_one e he)).trans ?_
    have hpow := pow_nonneg (sub_nonneg.mpr hη) N
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hN
    nlinarith
  obtain ⟨m,hm,hw⟩ := t.min_width
  obtain ⟨δ,hδ,hsmall⟩ := exists_between
    (lt_min zero_lt_one (by positivity : 0 < k/2*m^2/4))
  have hsq : 4*δ^2 ≤ k/2*1*m^2 := by
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hsmall
    nlinarith
  refine ⟨δ*η^2/3,by positivity,?_⟩
  intro n w hflat x y hxy hx hy
  have hd : 0 < y-x := hη'.trans_le hxy
  let v := fun z => (w (x+(y-x)*z) - w (center n))/(y-x)^2
  have near (z) (hz : z ∈ t.marks 0 1) : |v z| ≤ δ := by
    obtain ⟨hz₁,hz₂⟩ := t.marks_in hz
    have pos : x ≤ x+(y-x)*z := le_add_of_nonneg_right (mul_nonneg hd.le hz₁)
    have top : x+(y-x)*z ≤ y := by linarith [mul_le_of_le_one_right hd.le hz₂]
    have b : |x+(y-x)*z-center n| ≤ (y-x)+1 := abs_le.mpr ⟨by linarith,by linarith⟩
    unfold v
    rw [abs_div,abs_of_pos (pow_pos hd 2),div_le_iff₀ (pow_pos hd 2)]
    refine (hflat _).trans ?_
    have hl : η^2 ≤ y-x := by nlinarith
    have hb : η^2 * (1+|x+(y-x)*z-center n|) ≤ 3*(y-x)^2 := by
      linarith only [mul_le_mul_of_nonneg_left b (sq_nonneg η),
        mul_le_mul_of_nonneg_right hl hd.le,pow_le_pow_left₀ hη'.le hxy 2]
    linarith only [mul_le_mul_of_nonneg_left hb hδ.le]
  have hc : t.fold (cost 1 v) 0 1 ≤ k := by
    have h := target_le (half_pos hk) one_pos le_rfl hm hw hsq near
    linarith
  have eq := normalized_sq t w x (w (center n)) hd
  rw [add_sub_cancel] at eq
  refine (stage_le t).trans ((t.fold_order (g := bill 1 w) (fun _ _ => offer_le)).trans ?_)
  rw [eq,mul_comm k]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

#print axioms cheap

end OracleCount.Patterns.Window
