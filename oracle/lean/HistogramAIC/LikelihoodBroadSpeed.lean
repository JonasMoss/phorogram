module
public import HistogramAIC.LikelihoodBroadRanks
import Mathlib.Tactic

/-! Velocity increments for the broad motion on consecutive ranks.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad

variable {n N m c k t : ℕ} {X : Sample n} {l r d : ℝ}

def pos (X : Sample n) (l r : ℝ) (N t : ℕ) := atNode l r X (vertex n N t)

theorem pos_mono (hlr : l ≤ r) (h : Monotone X) (N : ℕ) :
    Monotone (pos X l r N) := by
  intro a b hab
  cases a with
  | zero => exact (node_mem hlr X _).1
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      unfold pos
      rw [vertex,vertex]
      split
      · next ha =>
          split
          next hb =>
            exact max_le_max le_rfl (min_le_min le_rfl
              (h (show (⟨a,ha.1⟩ : Fin n) ≤ ⟨b,hb.1⟩ from Nat.le_of_succ_le_succ hab)))
          exact (node_mem hlr X _).2
      next ha =>
        rw [dite_eq_right (by omega)]

theorem enable_mem (p : Plan n k) (X : Sample n) (l r d : ℝ) :
    enable p l r d X ∈ Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun _ _ => smoothTransition.nonneg _),
   Finset.prod_le_one₀ (fun _ _ => smoothTransition.nonneg _) (fun _ _ => smoothTransition.le_one _)⟩

def velocity (p : Plan n k) (X : Sample n) (l r d : ℝ) (t : ℕ) :=
  field p l r d (X,pos X l r p.count t)

variable [NeZero n]

theorem ramp_diff (hlr : l ≤ r) (h : Monotone X) (N t u : ℕ) :
    let e := edge n N u
    weight l r X e * ramp l r (X,pos X l r N (t+1)) e -
      weight l r X e * ramp l r (X,pos X l r N t) e =
      if u = t then weight l r X e else 0 := by
  let e := edge n N u
  have ho := pos_mono hlr h N
  by_cases hw : weight l r X e = 0
  · simp only [show weight l r X (edge n N u) = 0 from hw,zero_mul,sub_zero,ite_self]
  dsimp only
  rcases lt_trichotomy u t with hlt|rfl|hgt
  · rw [ite_eq_right hlt.ne,ramp_right _ hw (ho (by omega : u+1 ≤ t+1)),
      ramp_right _ hw (ho (by omega : u+1 ≤ t)),sub_self]
  · rw [ite_eq_left rfl,ramp_right _ hw (ho (le_refl (u+1))),ramp_left _ (ho (le_refl u)),mul_one,mul_zero,sub_zero]
  rw [ite_eq_right hgt.ne',ramp_left _ (ho (by omega : t+1 ≤ u)),
    ramp_left _ (ho hgt.le),sub_self]

theorem share_diff (hn : N ≤ n) (hlr : l ≤ r) (h : Monotone X)
    (a : Fin (splits N m c+1)) (d : ℝ) (t : ℕ) :
    let p := plan n N m c
    share p l r d (X,pos X l r N (t+1)) a - share p l r d (X,pos X l r N t) a =
      (if t ∈ slots N m c a then weight l r X (edge n N t) else 0) /
        max d (mass p l r X a) := by
  dsimp only [share]
  rw [← sub_div,← Finset.sum_sub_distrib]
  congr 1
  unfold plan
  dsimp only
  rw [Finset.sum_image ((edge_inj hn).mono
    (show ↑(slots N m c a) ⊆ ↑(Finset.range (N+1)) from fun _ h => (Finset.mem_filter.mp h).1))]
  simp only [ramp_diff hlr h,Finset.sum_ite_eq']


theorem velocity_diff (hn : N ≤ n) (hlr : l ≤ r) (h : Monotone X)
    {a : Fin (splits N m c+1)} (ht : t ∈ slots N m c a) (d : ℝ) :
    let p := plan n N m c
    velocity p X l r d (t+1) - velocity p X l r d t =
      enable p l r d X * (delta p X l r a *
        (weight l r X (edge n N t) / max d (mass p l r X a))) := by
  have ht' : t ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)
  unfold velocity
  dsimp only
  rw [show (plan n N m c).count = N from rfl]
  rw [field_eq,field_eq,← mul_sub,← Finset.sum_sub_distrib,Finset.sum_eq_single a]
  · rw [← mul_sub,share_diff hn hlr h a d t,ite_eq_left ht]
  · intro b _ hb
    have he : t ∉ slots N m c b := fun hu => hb ((slot_unique m c ht').unique hu ht)
    rw [← mul_sub,share_diff hn hlr h b d t,ite_eq_right he,zero_div,mul_zero]
  simp

theorem step_bound (hn : N ≤ n) (hlr : l ≤ r) (h : Monotone X)
    (hd : 0 < d) {a : Fin (splits N m c+1)} (ht : t ∈ slots N m c a)
    {D : ℝ} (hD : |delta (plan n N m c) X l r a| ≤ D) :
    let p := plan n N m c
    |velocity p X l r d (t+1) - velocity p X l r d t| ≤
      D/d * weight l r X (edge n N t) := by
  let p := plan n N m c
  have he := enable_mem p X l r d
  have hw : 0 ≤ weight l r X (edge n N t) := smoothTransition.nonneg _
  have hq : 0 < max d (mass p l r X a) := lt_of_lt_of_le hd (le_max_left _ _)
  dsimp only
  rw [velocity_diff hn hlr h ht,abs_mul,abs_mul,abs_of_nonneg he.1,
    abs_of_nonneg (div_nonneg hw hq.le),div_mul_eq_mul_div,mul_div_assoc]
  exact (mul_le_of_le_one_left (by positivity) he.2).trans
    (mul_le_mul hD (div_le_div_of_nonneg_left hw hd (le_max_left _ _))
      (div_nonneg hw hq.le) ((abs_nonneg _).trans hD))

theorem rank_bound (hn : N ≤ n) (hlr : l ≤ r) (h : Monotone X)
    (hd : 0 < d) {D : ℝ} (hD : ∀ a, |delta (plan n N m c) X l r a| ≤ D)
    (ht : t ≤ N) :
    let p := plan n N m c
    |velocity p X l r d (t+1) - velocity p X l r d t| ≤ D/d ∧
    |velocity p X l r d (t+1) - velocity p X l r d t| ≤
      D/d*(n/2)*(pos X l r N (t+1)-pos X l r N t) := by
  obtain ⟨a,ha,_⟩ := slot_unique m c ht
  have hs := step_bound hn hlr h hd ha (hD a)
  have hq : 0 ≤ D/d := div_nonneg ((abs_nonneg _).trans (hD a)) hd.le
  have hw : weight l r X (edge n N t) ≤ 1 := smoothTransition.le_one _
  refine ⟨hs.trans (mul_le_of_le_one_right hq hw),hs.trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hq
  by_cases he : weight l r X (edge n N t) = 0
  · rw [he]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (pos_mono hlr h N (by omega)))
  have hn' : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hp := (div_lt_iff₀ hn').mp (weight_pos_width he)
  change _ ≤ _ * width l r X (edge n N t)
  linarith


theorem ranks_bound (hn : N ≤ n) (hlr : l ≤ r) (h : Monotone X)
    (hd : 0 < d) {D : ℝ} (hD : ∀ a, |delta (plan n N m c) X l r a| ≤ D)
    {u v : ℕ} (hu : u ≤ v) (hv : v ≤ N+1) :
    let p := plan n N m c
    |velocity p X l r d v - velocity p X l r d u| ≤
      D/d*(n/2)*(pos X l r N v-pos X l r N u) := by
  let V := velocity (plan n N m c) X l r d
  let P := pos X l r N
  change |V v-V u| ≤ D/d*(n/2)*(P v-P u)
  induction v,hu using Nat.le_induction with
  | base => simp
  | succ v hu ih =>
    have hstep := (rank_bound hn hlr h hd hD (show v ≤ N by omega)).2
    rw [show P (v+1)-P u = (P (v+1)-P v)+(P v-P u) by ring,mul_add]
    exact (abs_sub_le _ (V v) _).trans (add_le_add hstep (ih (by omega)))

variable {D τ s : ℝ}

def Controlled (p : Plan n k) (X : Sample n) (hlr : l ≤ r) (hd : 0 < d) (D τ : ℝ) :=
  ∀ u ∈ Icc (-τ) τ, ∀ a, |delta p ((transport p hlr hd).points X u) l r a| ≤ D

theorem node_motion (p : Plan n k) (X : Sample n) (hlr : l ≤ r) (hd : 0 < d)
    (a : Node n) (s : ℝ) :
    atNode l r ((transport p hlr hd).points X s) a =
      (transport p hlr hd).motion X s (atNode l r X a) := by
  rw [← Transport.sample_eq]
  exact atNode_map (Transport.mono _ _ _) (fixed p hlr hd X (.inl le_rfl) s)
    (fixed p hlr hd X (.inr le_rfl) s) X a

theorem node_deriv (p : Plan n k) (X : Sample n) (hlr : l ≤ r) (hd : 0 < d)
    (t : ℕ) (s : ℝ) :
    let T := transport p hlr hd
    HasDerivAt (fun u => pos (T.points X u) l r p.count t)
      (velocity p (T.points X s) l r d t) s := by
  dsimp only [velocity,pos]
  simp only [node_motion]
  exact (transport p hlr hd).deriv X _ s

theorem width_change (hn : N ≤ n) (h : Monotone X) (hlr : l ≤ r) (hd : 0 < d)
    (ctrl : Controlled (plan n N m c) X hlr hd D τ) (hs : s ∈ Icc (-τ) τ) (ht : t ≤ N) :
    let p := plan n N m c
    let Y := (transport p hlr hd).points X s
    |width l r Y (edge n N t) - width l r X (edge n N t)| ≤ D/d*τ := by
  let p := plan n N m c
  let T := transport p hlr hd
  have df (u : ℝ) (_hu : u ∈ Icc (-τ) τ) :=
    ((node_deriv p X hlr hd (t+1) u).fun_sub (node_deriv p X hlr hd t u)).hasDerivWithinAt
      (s:=Icc (-τ) τ)
  have bd (u : ℝ) (hu : u ∈ Icc (-τ) τ) :
      ‖velocity p (T.points X u) l r d (t+1) - velocity p (T.points X u) l r d t‖ ≤ D/d := by
    rw [Real.norm_eq_abs]
    have hm : Monotone (T.points X u) := by
      rw [← T.sample_eq]
      exact (T.mono X u).monotone.comp h
    exact (rank_bound hn hlr hm hd (ctrl u hu) ht).1
  have h0 : (0:ℝ) ∈ Icc (-τ) τ := by constructor <;> linarith [hs.1,hs.2]
  have hv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le df bd (convex_Icc _ _) h0 hs
  have hz : T.points X 0 = X := by rw [← T.sample_eq]; exact funext fun _ => T.zero X _
  change |width l r (T.points X s) (edge n N t) - width l r X (edge n N t)| ≤ _
  have hD := (abs_nonneg _).trans (ctrl 0 h0 0)
  have hv' : |width l r (T.points X s) (edge n N t) -
      width l r (T.points X 0) (edge n N t)| ≤ D/d*|s| := by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero] at hv
    exact hv
  rw [hz] at hv'
  exact hv'.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hs) (div_nonneg hD hd.le))


/-- The six-unit trials in the note witness spacings at least four units long. -/
def Witnesses (p : Plan n k) (X : Sample n) (l r d : ℝ) :=
  ∀ a, 3*d ≤ (((p.group a).filter fun e => 4/(n:ℝ) ≤ width l r X e).card : ℝ)

theorem active (hn : N ≤ n) (h : Monotone X) (hlr : l ≤ r) (hd : 0 < d)
    (ctrl : Controlled (plan n N m c) X hlr hd D τ) (hs : s ∈ Icc (-τ) τ)
    (hw : Witnesses (plan n N m c) X l r d) (small : D/d*τ ≤ 1/(n:ℝ)) :
    let p := plan n N m c
    let Y := (transport p hlr hd).points X s
    enable p l r d Y = 1 := by
  let p := plan n N m c
  let Y := (transport p hlr hd).points X s
  have hn' : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  apply enable_one _ hd
  intro a
  let S := (p.group a).filter fun e => 4/(n:ℝ) ≤ width l r X e
  have he (e : Edge n) (he : e ∈ S) : weight l r Y e = 1 := by
    obtain ⟨ha,hx⟩ := Finset.mem_filter.mp he
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    have ht : u ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hu).1)
    have hb : |width l r Y (edge n N u) - width l r X (edge n N u)| ≤ 1/(n:ℝ) :=
      (width_change hn h hlr hd ctrl hs ht).trans small
    have hm : 3/(n:ℝ) ≤ width l r Y (edge n N u) := by
      rw [show (3:ℝ)/n = 4/n-1/n by ring]
      linarith [(abs_le.mp hb).1]
    exact smoothTransition.one_of_one_le (by linarith [(div_le_iff₀ hn').mp hm] :
      1 ≤ (n:ℝ)*width l r Y (edge n N u)-2)
  refine (hw a).trans ?_
  calc
    (S.card : ℝ) = ∑ e ∈ S, weight l r Y e := by
      rw [Finset.sum_congr rfl he]; simp
    _ ≤ mass p l r Y a := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun _ _ _ => smoothTransition.nonneg _)

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad
