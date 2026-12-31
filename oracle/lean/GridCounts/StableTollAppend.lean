module
public import GridCounts.StableTollFloor
public import GridCounts.StableTollSwitch
import Mathlib.Tactic

/-! # Extending prefixes to later reference knots

For oracle/notes/ratio-one-general.md §8, the zero-price test for (J).
The suffix costs exactly its reference cost. Record all knots copied
onto the extension, and preserve avoidance of every earlier omitted site.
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

variable {F : ℝ → ℝ → ℝ} {k : ℕ}

theorem Route.toll_append (hx : Route S l r x j) (hy : Route S l (x i) y m)
    (hik : i ≤ k) (hk : k ≤ j) (F : ℝ → ℝ → ℝ) :
    ∃ w, Route S l (x k) w (m+(k-i)) ∧
      (∀ n ≤ m, w n = y n) ∧ (∀ n ≤ k-i, w (m+n) = x (i+n)) ∧
      pathCost F w 0 (m+(k-i)) = pathCost F y 0 m + pathCost F x i k := by
  let w := fun n => if n ≤ m then y n else x (i+(n-m))
  have hl (n) (hn : n ≤ m) : w n = y n := by simp [w,hn]
  have hr (n) : w (m+n) = x (i+n) := by
    cases n with
    | zero => simpa using (hl m le_rfl).trans hy.right
    | succ n => simp [w]
  refine ⟨w,⟨(hl 0 (Nat.zero_le _)).trans hy.left,by rw [hr,Nat.add_sub_of_le hik],?_,?_⟩,
    hl,fun n _ => hr n,?_⟩
  · intro n hn
    by_cases h : n ≤ m
    · rw [hl n h]
      exact hy.mem n h
    rw [show n = m+(n-m) by omega,hr]
    exact hx.mem _ (by omega)
  · intro n hn
    by_cases h : n < m
    · rw [hl n h.le,hl _ h]
      exact hy.inc n h
    rw [show n = m+(n-m) by omega,add_assoc,hr,hr,← add_assoc]
    exact hx.inc _ (by omega)
  have h₁ : pathCost F w 0 m = pathCost F y 0 m := by
    simpa using pathCost_shift F (x:=w) (y:=y) (a:=0) (b:=0) (m:=m)
      (fun n hn => by simpa using hl n hn)
  have h₂ : pathCost F w m (m+(k-i)) = pathCost F x i k := by
    simpa only [Nat.add_sub_of_le hik] using
      pathCost_shift F (x:=w) (y:=x) (a:=m) (b:=i) (m:=k-i) (fun n _ => hr n)
  rw [← pathCost_add F w (Nat.zero_le m) (by omega),h₁,h₂]

/-- Savings of the unrestricted optimum on the prefix to knot i. -/
def tollGain (S : Set ℝ) (l : ℝ) (x : ℕ → ℝ) (F : ℝ → ℝ → ℝ) (i : ℕ) :=
  pathCost F x 0 i - segmentValue S l (x i) F

theorem Route.toll_gain_mono (hx : Route S l r x j) (hs : (S ∩ Icc l r).Finite)
    (hik : i ≤ k) (hk : k ≤ j) (F : ℝ → ℝ → ℝ) :
    tollGain S l x F i ≤ tollGain S l x F k := by
  simpa only [tollGain,tollPrefix_empty] using
    hx.tollPrefix_compare (P:=∅) hs (by simp [viaSites]) hik hk F

theorem Route.toll_avoid_later (hx : Route S l r x j) (hz : z < x i)
    (hik : i ≤ k) (hk : k ≤ j) (ha : visitAvoid S l (x i) z v a W)
    (hg : a + (tollGain S l x (fee W id v) k - tollGain S l x (fee W id v) i) ≤ γ) :
    visitAvoid S l (x k) z v γ W := by
  obtain ⟨y,m,hy,hn,hc⟩ := ha
  obtain ⟨w,hw,hl,hr,he⟩ := hx.toll_append hy hik hk (fee W id v)
  refine ⟨w,_,hw,?_,?_⟩
  · rintro ⟨p,hp,rfl⟩
    rcases le_or_gt p m with h|h
    · exact hn ⟨p,h,(hl p h).symm⟩
    have hd := hw.mono (show m ≤ _ by omega) hp h
    rw [hl m le_rfl,hy.right] at hd
    exact hd.not_ge hz.le
  change pathCost _ _ _ _ ≤ segmentValue S l (x k) _ + γ
  change pathCost _ _ _ _ ≤ segmentValue S l (x i) _ + a at hc
  unfold tollGain at hg
  linarith only [he,hc,hg,pathCost_add (fee W id v) x (Nat.zero_le i) hik]

end OracleCount.GridCone
