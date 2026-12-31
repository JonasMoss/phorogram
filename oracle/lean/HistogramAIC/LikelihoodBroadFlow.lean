module
public import HistogramAIC.LikelihoodCellExtension
import Mathlib.Tactic

/-! Broad residual bridge with spacing weights in fixed rank groups.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad

open Rule Rule.Lip

abbrev Node (n : ℕ) := Fin n ⊕ Bool
abbrev Edge (n : ℕ) := Node n × Node n

/-- k internal group boundaries and k+1 spacing groups. -/
structure Plan (n k : ℕ) where
  group : Fin (k+1) → Finset (Edge n)
  boundary : Fin k → Node n
  rank : Fin k → ℕ
  count : ℕ

variable {n k : ℕ} (p : Plan n k) (l r d : ℝ)

def clamp (l r x : ℝ) := max l (min r x)

def atNode (X : Sample n) : Node n → ℝ
  | .inl i => clamp l r (X i)
  | .inr false => l
  | .inr true => r

def width (X : Sample n) (e : Edge n) := atNode l r X e.2 - atNode l r X e.1

def ramp (s : State n) (e : Edge n) :=
  max 0 (min 1 ((s.2-atNode l r s.1 e.1) / max (1/(n:ℝ)) (width l r s.1 e)))

def weight (X : Sample n) (e : Edge n) := spacingWeight n (width l r X e)

def mass (X : Sample n) (i : Fin (k+1)) := ∑ e ∈ p.group i, weight l r X e

def share (s : State n) (i : Fin (k+1)) :=
  (∑ e ∈ p.group i, weight l r s.1 e * ramp l r s e) / max d (mass p l r s.1 i)

def enable (X : Sample n) :=
  ∏ i, smoothTransition ((mass p l r X i-2*d)/d)

def residual (n a : ℕ) (x : ℝ) :=
  ((cdf x - cdf l) - (a:ℝ)/n) / max (1/2) (density x)

def bridge (X : Sample n) (j : Fin k) :=
  let x := atNode l r X (p.boundary j)
  residual l n (p.rank j) x - (x-l)/(r-l) * residual l n p.count r

def field (s : State n) :=
  enable p l r d s.1 * ∑ j, bridge p l r s.1 j *
    (share p l r d s j.castSucc - share p l r d s j.succ)

private theorem node_lip (a : Node n) :
    LocallyLipschitz (fun s : State n => atNode l r s.1 a) := by
  rcases a with i|(_|_)
  · exact (const _).max ((const _).min
      (show ContDiff ℝ 1 (fun s : State n => s.1 i) by fun_prop).locallyLipschitz)
  · exact const _
  exact const _

private theorem width_lip (e : Edge n) :
    LocallyLipschitz (fun s : State n => width l r s.1 e) :=
  (node_lip l r e.2).sub (node_lip l r e.1)

private theorem weight_lip (e : Edge n) :
    LocallyLipschitz (fun s : State n => weight l r s.1 e) :=
  switch ((Lip.mul (const _) (width_lip l r e)).sub (const _))

private theorem mass_lip (i : Fin (k+1)) :
    LocallyLipschitz (fun s : State n => mass p l r s.1 i) := by
  unfold mass
  apply Lip.sum
  exact weight_lip l r

private theorem ramp_lip [NeZero n] (e : Edge n) :
    LocallyLipschitz (fun s : State n => ramp l r s e) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hx := (show ContDiff ℝ 1 (fun s : State n => s.2) by fun_prop).locallyLipschitz
  unfold ramp
  simp only [div_eq_mul_inv]
  exact (const _).max ((const _).min (Lip.mul (hx.sub (node_lip l r e.1))
    (Lip.inv ((const _).max (width_lip l r e)) fun _ => by positivity)))

private theorem share_lip [NeZero n] (hd : 0 < d) (i : Fin (k+1)) :
    LocallyLipschitz (fun s : State n => share p l r d s i) := by
  unfold share
  simp only [div_eq_mul_inv]
  refine Lip.mul ?_ (Lip.inv ((const d).max (mass_lip p l r i)) fun _ => by positivity)
  apply Lip.sum
  exact fun e => Lip.mul (weight_lip l r e) (ramp_lip l r e)

private theorem bridge_lip (j : Fin k) :
    LocallyLipschitz (fun s : State n => bridge p l r s.1 j) := by
  have hx := node_lip l r (p.boundary j)
  have hf := (show ContDiff ℝ 1 cdf by unfold cdf; fun_prop).locallyLipschitz.comp hx
  have hv := (show ContDiff ℝ 1 density by unfold density; fun_prop).locallyLipschitz.comp hx
  unfold bridge
  dsimp only
  refine LocallyLipschitz.sub ?_ (Lip.mul (divConst (hx.sub (const _)) _) (const _))
  unfold residual
  simp only [div_eq_mul_inv]
  exact Lip.mul ((hf.sub (const _)).sub (const _))
    (Lip.inv ((const _).max hv) fun _ => by positivity)

theorem field_lip [NeZero n] (hd : 0 < d) : LocallyLipschitz (field p l r d) := by
  unfold field enable
  apply Lip.mul
  · apply Lip.prod
    exact fun i => switch (divConst ((mass_lip p l r i).sub (const _)) _)
  apply Lip.sum
  exact fun j => Lip.mul (bridge_lip p l r j)
    ((share_lip p l r d hd _).sub (share_lip p l r d hd _))


variable {l r d} {X : Sample n} {x y : ℝ}

theorem node_mem (hlr : l ≤ r) (X : Sample n) (a : Node n) : atNode l r X a ∈ Icc l r := by
  rcases a with i|(_|_)
  · exact ⟨le_max_left _ _,max_le hlr (min_le_left _ _)⟩
  · exact ⟨le_rfl,hlr⟩
  exact ⟨hlr,le_rfl⟩

theorem ramp_left (e : Edge n) (hx : x ≤ atNode l r X e.1) :
    ramp l r (X,x) e = 0 := by
  apply max_eq_left
  exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hx) (le_max_of_le_left (by positivity)))

theorem weight_pos_width [NeZero n] {e : Edge n} (h : weight l r X e ≠ 0) :
    2/(n:ℝ) < width l r X e := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  rw [div_lt_iff₀ hn]
  by_contra! he
  exact h (smoothTransition.zero_of_nonpos (by linarith : (n:ℝ)*width l r X e-2 ≤ 0))

theorem ramp_right [NeZero n] (e : Edge n) (h : weight l r X e ≠ 0)
    (hx : atNode l r X e.2 ≤ x) : ramp l r (X,x) e = 1 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hw : 1/(n:ℝ) ≤ width l r X e :=
    (div_le_div_of_nonneg_right (by norm_num) hn.le).trans (weight_pos_width h).le
  have hp : 0 < width l r X e := lt_of_lt_of_le (by positivity) hw
  change max 0 (min 1 ((x-atNode l r X e.1)/max _ (width l r X e))) = 1
  rw [max_eq_right hw,min_eq_left ((one_le_div hp).mpr (sub_le_sub hx le_rfl)),
    max_eq_right zero_le_one]

theorem enabled (hd : 0 < d) (h : enable p l r d X ≠ 0) (i : Fin (k+1)) :
    2*d < mass p l r X i := by
  by_contra! he
  apply h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) hd.le)

theorem field_outside [NeZero n] (hlr : l ≤ r) (hd : 0 < d) (X : Sample n)
    (hx : x ≤ l ∨ r ≤ x) : field p l r d (X,x) = 0 := by
  by_cases h : enable p l r d X = 0
  · simp [field,h]
  have hs (i : Fin (k+1)) : share p l r d (X,x) i = if x ≤ l then 0 else 1 := by
    unfold share
    dsimp only
    split
    next he =>
      rw [Finset.sum_eq_zero,zero_div]
      exact fun e _ => mul_eq_zero_of_right _ (ramp_left e (he.trans (node_mem hlr X _).1))
    next he =>
      have hr := hx.resolve_left he
      have hm := enabled p hd h i
      rw [max_eq_right (by linarith : d ≤ mass p l r X i),div_eq_iff (by linarith),one_mul]
      apply Finset.sum_congr rfl
      intro e _
      by_cases hw : weight l r X e = 0
      · simp [hw]
      rw [ramp_right e hw ((node_mem hlr X _).2.trans hr),mul_one]
  simp [field,hs]

theorem field_clamp (hlr : l ≤ r) (X : Sample n) (x : ℝ) (d : ℝ) :
    field p l r d (clamp l r ∘ X,x) = field p l r d (X,x) := by
  have he : atNode l r (clamp l r ∘ X) = atNode l r X := by
    funext a
    rcases a with i|(_|_)
    · have h := node_mem hlr X (.inl i)
      change max l (min r (atNode l r X (.inl i))) = atNode l r X (.inl i)
      rw [min_eq_right h.2,max_eq_right h.1]
    · rfl
    rfl
  simp only [field,enable,mass,share,ramp,weight,width,bridge,he]

def transport [NeZero n] (hlr : l ≤ r) (hd : 0 < d) : Transport n where
  velocity := field p l r d
  lip := field_lip p l r d hd
  bounded := by
    let a : State n := (fun _ => l,l)
    let b : State n := (fun _ => r,r)
    obtain ⟨M,hM⟩ := (isCompact_Icc (a:=a) (b:=b)).exists_bound_of_continuousOn
      (field_lip p l r d hd).continuous.continuousOn
    refine ⟨⟨max 0 M,le_max_left _ _⟩,?_⟩
    rintro ⟨X,x⟩
    change ‖field p l r d (X,x)‖ ≤ max 0 M
    by_cases hx : x ≤ l ∨ r ≤ x
    · rw [field_outside p hlr hd X hx,norm_zero]; exact le_max_left _ _
    push Not at hx
    rw [← field_clamp p hlr X x d]
    exact (hM _ ⟨⟨fun i => le_max_left _ _,hx.1.le⟩,
      ⟨fun i => max_le hlr (min_le_left _ _),hx.2.le⟩⟩).trans (le_max_right _ _)


variable [NeZero n]

def Consecutive (X : Sample n) (l r : ℝ) :=
  ∀ i, ∀ e ∈ p.group i, ∀ x ∈ cuts X l r,
    x ≤ atNode l r X e.1 ∨ atNode l r X e.2 ≤ x

omit [NeZero n] in
theorem atNode_map {f : ℝ → ℝ} (hm : StrictMono f) (hl : f l = l) (hr : f r = r)
    (X : Sample n) (a : Node n) : atNode l r (f ∘ X) a = f (atNode l r X a) := by
  rcases a with i|(_|_)
  · simp only [atNode,clamp,Function.comp_apply,hm.monotone.map_max,hm.monotone.map_min,hl,hr]
  · exact hl.symm
  exact hr.symm

theorem share_frozen {f : ℝ → ℝ} (h : Consecutive p X l r)
    (hm : StrictMono f) (hl : f l = l) (hr : f r = r)
    (hx : x ∈ cuts X l r) (hy : y ∈ cuts X l r) (hxy : x < y)
    (hs : f y-f x ≤ 2/(n:ℝ)) (d : ℝ) (i : Fin (k+1)) :
    share p l r d (f ∘ X,f y) i = share p l r d (f ∘ X,f x) i := by
  unfold share
  congr 1
  apply Finset.sum_congr rfl
  intro e he
  dsimp only
  by_cases hw : weight l r (f ∘ X) e = 0
  · simp [hw]
  have ha := atNode_map hm hl hr X e.1
  have hb := atNode_map hm hl hr X e.2
  rcases h i e he x hx with h₁|h₁
  · rcases h i e he y hy with h₂|h₂
    · rw [ramp_left e ((hm.monotone h₂).trans_eq ha.symm),
        ramp_left e ((hm.monotone h₁).trans_eq ha.symm)]
    have hu := weight_pos_width hw
    rw [width,ha,hb] at hu
    exact (hu.not_ge ((sub_le_sub (hm.monotone h₂) (hm.monotone h₁)).trans hs)).elim
  rw [ramp_right e hw (hb.trans_le (hm.monotone (h₁.trans hxy.le))),
      ramp_right e hw (hb.trans_le (hm.monotone h₁))]

theorem fixed (hlr : l ≤ r) (hd : 0 < d) (X : Sample n) (hx : x ≤ l ∨ r ≤ x) (t : ℝ) :
    (transport p hlr hd).motion X t x = x :=
  Transport.fixed _ _ _ _ fun Y => field_outside p hlr hd Y hx

theorem motion_stable (hlr : l ≤ r) (hd : 0 < d) (h : Consecutive p X l r) (t : ℝ) :
    Stable X l r ((transport p hlr hd).motion X t) := by
  let D := transport p hlr hd
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  refine Width.stable (τ:=|t|) (φ:=D.motion X)
    (v:=fun u x => D.velocity (D.points X u,D.motion X u x))
    (δ:=1/(n:ℝ)) (by positivity) ⟨neg_abs_le t,le_abs_self t⟩ (D.zero X)
    (fun u _ x _ => D.deriv X x u) ?_
  intro u _ x hx y hy hxy hs
  have he : D.motion X u y-D.motion X u x ≤ 2/(n:ℝ) := by
    rw [show (2:ℝ)/n = 1/n+1/n by ring]
    linarith [(abs_le.mp hs).2]
  have same := share_frozen p h (D.mono X u)
    (fixed p hlr hd X (.inl le_rfl) u) (fixed p hlr hd X (.inr le_rfl) u)
    hx hy hxy he d
  rw [← D.sample_eq X u]
  change field p l r d (D.motion X u ∘ X,D.motion X u y) =
    field p l r d (D.motion X u ∘ X,D.motion X u x)
  simp only [field,same]

open PoissonGrid

theorem stops {j : ℕ} (i : Fin (j+1)) (hd : 0 < d) :
    (transport p ((equal_blocks j).2 i).le hd).Stops i := by
  have hr : stop i ≤ 1 := by
    unfold stop
    rw [div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast i.isLt
  intro X
  have H (z : ℝ) := field_outside p ((equal_blocks j).2 i).le hd X (x:=z)
  exact ⟨H _ (.inl le_rfl),H _ (.inr le_rfl),H 2 (.inr (by linarith))⟩


def delta (X : Sample n) (l r : ℝ) (i : Fin (k+1)) :=
  Fin.snoc (α:=fun _ : Fin (k+1) => ℝ) (bridge p l r X) 0 i -
  Fin.cons (α:=fun _ : Fin (k+1) => ℝ) 0 (bridge p l r X) i

omit [NeZero n] in
theorem field_eq (X : Sample n) (x l r d : ℝ) :
    field p l r d (X,x) = enable p l r d X *
      ∑ i, delta p X l r i * share p l r d (X,x) i := by
  unfold field delta
  dsimp only
  simp only [sub_mul,mul_sub,Finset.sum_sub_distrib]
  congr 1
  congr 1
  · rw [Fin.sum_univ_castSucc (fun i => Fin.snoc (α:=fun _ : Fin (k+1) => ℝ)
        (bridge p l r X) 0 i * share p l r d (X,x) i)]
    simp only [Fin.snoc_castSucc,Fin.snoc_last,zero_mul,add_zero]
  rw [Fin.sum_univ_succ (fun i => Fin.cons (α:=fun _ : Fin (k+1) => ℝ)
        0 (bridge p l r X) i * share p l r d (X,x) i)]
  simp only [Fin.cons_succ,Fin.cons_zero,zero_mul,zero_add]

omit [NeZero n] in
theorem enable_one (hd : 0 < d) (h : ∀ i, 3*d ≤ mass p l r X i) :
    enable p l r d X = 1 := by
  apply Finset.prod_eq_one
  intro i _
  exact smoothTransition.one_of_one_le ((one_le_div hd).mpr (by linarith [h i]))

theorem at_cut (hd : 0 < d) (h : Consecutive p X l r) (hx : x ∈ cuts X l r)
    (hm : ∀ i, 3*d ≤ mass p l r X i) :
    field p l r d (X,x) = ∑ i, delta p X l r i *
      ((∑ e ∈ p.group i, if atNode l r X e.2 ≤ x then weight l r X e else 0) /
        mass p l r X i) := by
  rw [field_eq,enable_one p hd hm,one_mul]
  apply Finset.sum_congr rfl
  intro i _
  unfold share
  dsimp only
  rw [max_eq_right (by linarith [hm i] : d ≤ mass p l r X i)]
  congr 2
  apply Finset.sum_congr rfl
  intro e he
  split
  next hr =>
    by_cases hw : weight l r X e = 0
    · simp [hw]
    rw [ramp_right e hw hr,mul_one]
  next hr => rw [ramp_left e ((h i e he x hx).resolve_right hr),mul_zero]

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad
