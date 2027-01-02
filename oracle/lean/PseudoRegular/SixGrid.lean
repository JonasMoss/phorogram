module

public import PseudoRegular.RunFine
public import PseudoRegular.RunOrder
import Mathlib.Tactic

/-! # Comparing grid optima using disjoint groups of six packets -/
open MeasureTheory Set
noncomputable section
@[expose] public section
namespace OracleCount.PseudoRegular
open SharpRisk Budget

/-- For each spacing, choose a packet size d. A full group uses only
the increment of the cumulative exceptional cost M. Each shorter tail
has a single allowance of 5s. -/
def PacketBounds (c : ℕ → ℕ → ℝ) (s : ℝ) (M : ℕ → ℝ) (m : ℕ) : Prop :=
  ∀ w : ℕ, 0 < w → ∃ d : ℕ, 0 < d ∧ ∀ i q : ℕ, q ≤ 6*d → i+q*w ≤ m →
    opt (fun a b => c a b + s) (i+q*w) ≤ opt (fun a b => c a b + s) i +
      stretch c i w q + (M (i+q*w) - M i) + (if q = 6*d then 0 else 5*s)

theorem packet_stretch {c : ℕ → ℕ → ℝ} {s : ℝ} {M : ℕ → ℝ} {m : ℕ}
    (h : PacketBounds c s M m) (i w q : ℕ) (hw : 0 < w) (hm : i+q*w ≤ m) :
    opt (fun a b => c a b + s) (i+q*w) ≤ opt (fun a b => c a b + s) i +
      stretch c i w q + (M (i+q*w) - M i) + 5*s := by
  obtain ⟨d,hd,hb⟩ := h w hw
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases hq : q < 6*d
    · simpa only [ite_eq_right hq.ne] using hb i q hq.le hm
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hq)
    have he : q = r + 6*d := by omega
    have he' : i+q*w = i+r*w+6*d*w := by rw [he,add_mul,add_assoc]
    have hh := hb (i+r*w) (6*d) le_rfl (he' ▸ hm)
    rw [ite_eq_left rfl, ← he'] at hh
    have hp := ih r (by omega) (by omega)
    have ha : stretch c i w q = stretch c i w r + stretch c (i+r*w) w (6*d) := by
      unfold stretch
      rw [he,Finset.sum_range_add]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      simp only [add_mul,add_assoc]
    rw [ha]
    linarith

theorem packet_opt {c : ℕ → ℕ → ℝ} {s : ℝ} {M : ℕ → ℝ} {m : ℕ}
    (h : PacketBounds c s M m) :
    opt (fun a b => c a b + s) m ≤ opt (fun a b => runEdge c a b + 5*s) m + (M m - M 0) := by
  suffices ∀ j ≤ m, opt (fun a b => c a b + s) j ≤
      opt (fun a b => runEdge c a b + 5*s) j + (M j - M 0) from this m le_rfl
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    by_cases hz : j = 0
    · simp [hz,opt_zero]
    obtain ⟨i,hi,e⟩ := opt_eq (fun a b => runEdge c a b + 5*s) (Nat.pos_of_ne_zero hz)
    obtain ⟨w,q,hw,_,he,hc⟩ := runEdge_eq c hi
    have hh := packet_stretch h i w q hw (he.trans_le hj)
    rw [he] at hh
    rw [e,hc]
    linarith [ih i hi (hi.le.trans hj)]


/-- It suffices to control the total error on long grids. The intermediate
potentials need no measurability in the path. -/
def PacketEstimate : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ s : ℝ, 0 < s → s ≤ 1 → ∀ δ : ℝ, 0 < δ →
    ∀ m : ℕ, 1 ≤ m*δ → ∃ Z : (ℕ → ℝ) → ℝ, Integrable Z gaussLaw ∧
      (∫ g, Z g ∂gaussLaw) ≤ A*s*(m*δ) ∧
      ∀ᵐ g ∂gaussLaw, ∃ M, PacketBounds (modelCost 1 1 δ g) s M m ∧ M m - M 0 ≤ Z g

theorem six_of_packets (hp : PacketEstimate) : SixComparison := by
  obtain ⟨A,ha,hp⟩ := hp
  refine ⟨A,ha,fun s hs hs1 => le_of_forall_pos_le_add fun ε he => ?_⟩
  obtain ⟨δ,L,hd,_,hu⟩ := runRisk_upper (show 0 ≤ 5*s by positivity)
    (zero_le_one : (0:ℝ) ≤ 1) zero_le_one he
  obtain ⟨m,hm⟩ := exists_nat_gt (max 1 L / δ)
  rw [div_lt_iff₀ hd] at hm
  have h1 := (le_max_left _ _).trans_lt hm
  have hm' : 0 < m := Nat.pos_of_ne_zero (by intro hz; norm_num [hz] at h1)
  obtain ⟨Z,hz,hb,hg⟩ := hp s hs hs1 δ hd m h1.le
  have hcmp : priceRisk s 1 1 δ m ≤ runRisk (5*s) 1 1 δ m + ∫ g, Z g ∂gaussLaw := by
    rw [runRisk_def,← integral_add (optU_integrable _ _ _ _ _) hz]
    refine integral_mono_ae (optP_integrable _ _ _ _ _) ((optU_integrable _ _ _ _ _).add hz) ?_
    filter_upwards [hg] with g h
    obtain ⟨M,hM,hZ⟩ := h
    exact (packet_opt hM).trans (add_le_add le_rfl hZ)
  have hh := hu δ m hd le_rfl ((le_max_right _ _).trans hm.le)
  simp only [one_mul,Real.one_rpow,div_one] at hh
  refine le_of_mul_le_mul_right ?_ (show 0 < (m:ℝ)*δ by positivity)
  linarith [priceP_mul_le hs.le hd hm']

end OracleCount.PseudoRegular
