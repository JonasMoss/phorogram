module

public import LinearZero.RampGapProbe

/-!
# Force separation and the finite-difference test

Separated forces of two competitors imply a negative second
difference of the optimal value. The competitors may include the two
histograms formed by exchanging tails at an observed common cut.
-/

open Set Filter Topology MeasureTheory
noncomputable section
@[expose] public section
namespace LinearZero.GapIntegral
open FreeCuts Rigid GapMove

variable {n : ℕ} {X : Fin n → ℝ} {P Q u v u' v' : List Knot} {z : Knot}
  {a s e τ : ℝ}

/-- The coefficient of a unit move of observation `i`, zero when it is
absent from the inner knots. -/
def slope (X : Fin n → ℝ) (i : Fin n) (P : List Knot) :=
  work n (fun t => if t = X i then 1 else 0) P

/-- The only conditions needed of a competitor before transport. -/
structure Candidate (X : Fin n → ℝ) (e : ℝ) (P : List Knot) : Prop where
  feasible : IsPartition X P
  stationary : StationaryOff X P
  cost : loss ramp n P ≤ value X + e

private theorem splice_partition (h : IsPartition X (u ++ z :: v))
    (h' : IsPartition X (u' ++ z :: v')) : IsPartition X (u ++ z :: v') := by
  refine ⟨List.isChain_split.mpr ⟨(List.isChain_split.mp h.chain).1,
    (List.isChain_split.mp h'.chain).2⟩,?_,?_,?_⟩
  · have h0 := h.first
    cases u <;> simpa using h0
  · simpa [List.getLast?_append,List.getLast?_cons] using h'.last
  · intro p hp
    rcases List.mem_append.mp hp with h₁|h₂
    · exact h.count p (List.mem_append_left _ h₁)
    · exact h'.count p (List.mem_append_right _ h₂)

private theorem splice_stationary (h : StationaryOff X (u ++ z :: v))
    (h' : StationaryOff X (u' ++ z :: v')) (hz : ∃ i, X i = z.1) :
    StationaryOff X (u ++ z :: v') := by
  intro w p q r t eq hf
  rcases List.append_eq_append_iff.mp eq with ⟨l,_,e⟩ | ⟨l,hu,e⟩
  · exact h' (u' ++ l) p q r t (by rw [List.append_assoc,e]) hf
  · match l with
    | [] =>
      simp only [List.nil_append] at e
      exact h' u' p q r t (by rw [e]) hf
    | [_] =>
      obtain ⟨i,hi⟩ := hz
      have hq : q = z := (List.cons.inj (List.cons.inj e).2).1
      exact False.elim (hf i (hq.symm ▸ hi))
    | [x,y] =>
      simp only [List.cons_append,List.nil_append,List.cons.injEq] at e
      obtain ⟨rfl,rfl,rfl,rfl⟩ := e
      exact h w p q r v (by simp [hu]) hf
    | x :: y :: k :: l =>
      simp only [List.cons_append,List.cons.injEq] at e
      obtain ⟨rfl,rfl,rfl,rfl⟩ := e
      exact h w p q r (l ++ z :: v) (by simp [hu]) hf

/-- The loss of the complementary splice is at least the optimum.
There is no stationarity or minimizing-sign requirement at the splice itself. -/
theorem Candidate.splice (hn : 0 < n) (hinj : Function.Injective X)
    (hx : ∀ i, X i ∈ Ioo (0:ℝ) 1)
    (h : Candidate X e (u ++ z :: v)) (h' : Candidate X e (u' ++ z :: v'))
    (hz : ∃ i, X i = z.1) : Candidate X (2*e) (u ++ z :: v') := by
  refine ⟨splice_partition h.feasible h'.feasible,
    splice_stationary h.stationary h'.stationary hz,?_⟩
  obtain ⟨R,hr⟩ := exists_optimal ramp_density hn (fun i => Ioo_subset_Icc_self (hx i))
  have hc := hr.2 _ (splice_partition h'.feasible h.feasible)
  rw [← value_eq hinj hr,loss_append u' z v] at hc
  have hp := h.cost
  have hq := h'.cost
  rw [loss_append u z v] at hp
  rw [loss_append u' z v'] at hq
  rw [loss_append u z v']
  linarith only [hp,hq,hc]

private theorem centre (hx : Room X s) (hs : 0 < s) :
    (∀ i, X i ∈ Ioo (0:ℝ) 1) ∧ Function.Injective X := by
  refine ⟨fun i => ⟨hs.trans (hx i).1,by linarith [(hx i).2.1]⟩,?_⟩
  intro i j hij
  by_contra h
  have hgap := (hx i).2.2 j (Ne.symm h)
  rw [hij,sub_self,abs_zero] at hgap
  linarith

theorem Candidate.probe_bound (h : Candidate X e P) (hx : Room X s)
    (hs : 0 < s) (hsmall : s ≤ 1/(16*(n:ℝ)^2)) (he : e ≤ 1)
    (i : Fin n) {t : ℝ} (ht : |t| ≤ s) :
    value (shiftAt X i t) ≤ value X + e + t*slope X i P + 4096*(n:ℝ)^5*s^2 := by
  have hn : 0 < n := i.pos
  obtain ⟨hi,hij⟩ := centre hx hs
  obtain ⟨hy,inj,ord⟩ := shifted hx hs i ht
  obtain ⟨R,hr⟩ := exists_optimal ramp_density hn (fun i => Ioo_subset_Icc_self (hi i))
  have hl : loss ramp n P ≤ 0 := by
    linarith [h.cost,value_eq hij hr,uniform_bound hn hr]
  obtain ⟨S,ho⟩ := exists_optimal ramp_density hn (fun i => Ioo_subset_Icc_self (hy i))
  let g := fun x : ℝ => if x = X i then (1:ℝ) else 0
  have disp (j : Fin n) : t * g (X j) = shiftAt X i t j - X j := by
    by_cases hji : j = i
    · subst j; simp [g,shiftAt]
    · simp [g,shiftAt,hji,hij.ne hji]
  have b (j : Fin n) : |shiftAt X i t j - X j| ≤ s := by
    rw [← disp]
    unfold g
    split <;> simp [ht,hs.le]
  have hq := quadratic (g := fun x => t*g x) hn h.feasible hl h.stationary ho
    hi hy ord b hsmall disp
  rw [work_smul] at hq
  rw [value_eq inj ho]
  change _ ≤ value X + e + t*work n g P + _
  linarith only [hq,h.cost]

/-- Transport the smaller slope to the right and the larger one to the left.
The total slack is `4e + 2Cs²`, while the linear improvement is at least `as`. -/
theorem separated_diff (hx : Room X s) (hs : 0 < s) (he : 2*e ≤ 1)
    (hsmall : s ≤ 1/(16*(n:ℝ)^2)) (hscale : a*s = 16*e)
    (hcurv : 8*(4096*(n:ℝ)^5)*s ≤ a)
    (hp : Candidate X (2*e) P) (hq : Candidate X (2*e) Q)
    (i : Fin n) (hsep : a ≤ slope X i Q - slope X i P) :
    diff (fun t => value (Function.update X i t)) s (X i) ≤ -8*e := by
  have p := hp.probe_bound hx hs hsmall he i (le_of_eq (abs_of_pos hs))
  have q := hq.probe_bound hx hs hsmall he i (show |-s| ≤ s by simp [abs_of_pos hs])
  simp only [diff,shiftAt,Function.update_eq_self,sub_eq_add_neg] at p q ⊢
  linarith only [p,q,hscale,mul_le_mul_of_nonneg_right hcurv hs.le,
    mul_le_mul_of_nonneg_right hsep hs.le]

/-- Passing the numerical tests excludes all such pairs simultaneously.
The tolerance penalty in `Pass` makes the implication valid for any
certified tolerance, including `τ ≤ e/8`. -/
theorem pass_slopes (hs : 0 < s) (he : 2*e ≤ 1)
    (hsmall : s ≤ 1/(16*(n:ℝ)^2)) (hscale : a*s = 16*e)
    (hcurv : 8*(4096*(n:ℝ)^5)*s ≤ a)
    {U : (Fin n → ℝ) → ℝ} (hu : Accurate X s τ U) (ht : Pass X s e τ U)
    (hp : Candidate X (2*e) P) (hq : Candidate X (2*e) Q) (i : Fin n) :
    |slope X i Q - slope X i P| < a := by
  have h := pass_implies hu ht i
  rw [abs_lt]
  constructor
  · by_contra! hle
    exact h.not_ge (separated_diff ht.1 hs he hsmall hscale hcurv hq hp i (by linarith))
  · exact lt_of_not_ge fun hle =>
      h.not_ge (separated_diff ht.1 hs he hsmall hscale hcurv hp hq i hle)


/-- Fixed-composition minima have the necessary stationarity. It suffices
to optimize with every cumulative count fixed. -/
theorem candidate_of_fixed (hn : 0 < n) (hp : IsPartition X P)
    (hm : ∀ Q, IsPartition X Q → Q.map Prod.snd = P.map Prod.snd →
      loss ramp n P ≤ loss ramp n Q)
    (hl : loss ramp n P ≤ value X + e) : Candidate X e P := by
  refine ⟨hp,?_,hl⟩
  rintro u p z q v rfl hz
  obtain ⟨hlt,hgt⟩ := LinearZero.order hp
  have hi := inner_mem hp
  have hd := hasDerivAt_cutLoss ramp_density hn
    (ramp_continuousOn.continuousAt (Icc_mem_nhds hi.1 hi.2)) hlt hgt
  apply IsLocalMin.hasDerivAt_eq_zero _ hd
  have near : ∀ᶠ t in 𝓝 z.1, (p.1 < t ∧ t < q.1) ∧
      below X t = below X z.1 ∧ upto X t = upto X z.1 :=
    ((lt_mem_nhds hlt).and (gt_mem_nhds hgt)).and (count_near hz)
  filter_upwards [near] with t ht
  have hq := hp.remove.insert (z := (t,z.2)) ht.1.1 ht.1.2 (by
    rw [ht.2.1,ht.2.2]
    exact hp.count z (by simp))
  have hc := hm _ hq (by simp)
  rw [loss_move u v p z q t] at hc
  linarith only [hc]

/-- Apply the exact test at any round of the adaptive schedule. -/
theorem probe_pass_slopes (hn : 0 < n) (ha : 0 < a) (ha' : a ≤ 1)
    (j : ℕ) (hs : s = probe n a j) (he : e = a*s/16)
    {U : (Fin n → ℝ) → ℝ} (hu : Accurate X s τ U) (ht : Pass X s e τ U)
    (hp : Candidate X (2*e) P) (hq : Candidate X (2*e) Q) (i : Fin n) :
    |slope X i Q - slope X i P| < a := by
  subst s
  have pos := probe_pos hn ha j
  have sm := probe_small hn ha ha' j
  refine pass_slopes pos ?_ sm (by linarith) ?_ hu ht hp hq i
  · have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h2 : probe n a j ≤ 1 := by
      apply sm.trans
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith [mul_le_mul_of_nonneg_right ha' pos.le]
  · unfold probe
    rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)]
    exact mul_le_of_le_one_right ha.le (pow_le_one₀ (by norm_num) (by norm_num))

private theorem work_after (i : Fin n) {p : Knot} (h : IsPartition X (u ++ p :: v))
    (hl : X i ≤ p.1) :
    work n (fun t => if t = X i then 1 else 0) (p :: v) = 0 := by
  induction v generalizing p u with
  | nil => rfl
  | cons a v ih =>
    obtain ⟨_,lt,_,_⟩ := step h
    have ha := hl.trans_lt lt
    have he := ih (u := u ++ [p]) (p := a) (by simpa using h) ha.le
    cases v with
    | nil => rfl
    | cons b v => simp only [work,ite_eq_right ha.ne',mul_zero,zero_add,he]

private theorem work_at (i : Fin n) {p q : Knot} (w : List Knot)
    (h : IsPartition X (w ++ (u ++ p :: z :: q :: v))) (hz : X i = z.1) :
    work n (fun t => if t = X i then 1 else 0) (u ++ p :: z :: q :: v) =
      force ramp n p z q := by
  induction u generalizing w with
  | nil =>
    have he := work_after (u := w ++ [p]) (p := z) (v := q :: v) i (by simpa using h) hz.le
    rw [List.nil_append,work,ite_eq_left hz.symm,he]
    ring
  | cons a u ih =>
    have he := ih (w ++ [a]) (by simpa using h)
    have h' : IsPartition X ((w ++ [a]) ++ (u ++ p :: z :: q :: v)) := by simpa using h
    have hr := Notch.pairwise h'
    rw [List.pairwise_append] at hr
    have hpw := hr.2.1
    cases u with
    | nil =>
      have ne : p.1 ≠ X i := by
        rw [hz]
        exact ((List.pairwise_cons.mp hpw).1 z (by simp)).1.ne
      simp only [List.nil_append] at he ⊢
      rw [List.singleton_append,work,ite_eq_right ne,mul_zero,zero_add,he]
    | cons b u =>
      have ne : b.1 ≠ X i := by
        rw [hz]
        exact ((List.pairwise_cons.mp hpw).1 z (by simp)).1.ne
      cases u <;> simp only [List.cons_append,List.nil_append] at he ⊢ <;>
        rw [work,ite_eq_right ne,mul_zero,zero_add,he]

/-- At an observed inner knot the coefficient of moving the label is
exactly the signed force in the project definitions. -/
theorem slope_at (i : Fin n) {p q : Knot} (h : IsPartition X (u ++ p :: z :: q :: v))
    (hz : X i = z.1) :
    slope X i (u ++ p :: z :: q :: v) = force ramp n p z q :=
  work_at i [] h hz

theorem Candidate.weaken (h : Candidate X e P) (he : 0 ≤ e) : Candidate X (2*e) P :=
  ⟨h.feasible,h.stationary,by linarith [h.cost]⟩

/-- Passing controls the two adjacent levels separately. Compare each
original placement to a mixed one, which keeps one side unchanged. -/
theorem pass_edges (hs : 0 < s) (he : 2*e ≤ 1) (ha : 0 < a)
    (hsmall : s ≤ 1/(16*(n:ℝ)^2)) (hscale : a*s = 16*e)
    (hcurv : 8*(4096*(n:ℝ)^5)*s ≤ a)
    {U : (Fin n → ℝ) → ℝ} (hu : Accurate X s τ U) (ht : Pass X s e τ U)
    {p q p' q' : Knot}
    (hp : Candidate X e (u ++ p :: z :: q :: v))
    (hq : Candidate X e (u' ++ p' :: z :: q' :: v'))
    (i : Fin n) (hz : X i = z.1) :
    |edge ramp n p z z.1 - edge ramp n p' z z.1| < a ∧
    |edge ramp n z q z.1 - edge ramp n z q' z.1| < a := by
  have he0 : 0 ≤ e := by linarith [mul_pos ha hs]
  obtain ⟨hx,hi⟩ := centre ht.1 hs
  have hm : Candidate X (2*e) (u ++ p :: z :: q' :: v') := by
    have h := Candidate.splice (u := u ++ [p]) (u' := u' ++ [p'])
      (v := q :: v) (v' := q' :: v') (e := e) i.pos hi hx
      (by simpa using hp) (by simpa using hq) ⟨i,hz⟩
    simpa using h
  have l := pass_slopes hs he hsmall hscale hcurv hu ht hm (hq.weaken he0) i
  have r := pass_slopes hs he hsmall hscale hcurv hu ht hm (hp.weaken he0) i
  rw [slope_at i hm.feasible hz,slope_at i hq.feasible hz,force,force] at l
  rw [slope_at i hm.feasible hz,slope_at i hp.feasible hz,force,force] at r
  constructor
  · convert l using 2
    ring
  · convert r using 2
    ring

/-- The event captured by separated forces. A composition gap bound
would additionally need a theorem that a near tie implies this event. -/
def separated (n : ℕ) (e a : ℝ) : Set (Fin n → ℝ) :=
  {X | ∃ P Q i, Candidate X (2*e) P ∧ Candidate X (2*e) Q ∧
      a ≤ slope X i Q - slope X i P}

theorem separated_subset (hs : 0 < s) (he : 2*e ≤ 1) (ha : 0 < a)
    (hsmall : s ≤ 1/(16*(n:ℝ)^2)) (hscale : a*s = 16*e)
    (hcurv : 8*(4096*(n:ℝ)^5)*s ≤ a) :
    separated n e a ⊆ ⋃ i, bad value s a s i := by
  rintro X ⟨P,Q,i,hp,hq,hsep⟩
  by_contra hn
  have good (j : Fin n) : X ∉ bad value s a s j := fun h => hn (mem_iUnion.mpr ⟨j,h⟩)
  have hx : Room X s := by
    intro j
    refine ⟨lt_of_not_ge (fun h => good j (.inl h)),
      lt_of_not_ge (fun h => good j (.inr (.inl h))), ?_⟩
    intro k hk
    exact lt_of_not_ge fun h => good j (.inr (.inr (.inl ⟨k,hk,h⟩)))
  have hd := separated_diff hx hs he hsmall hscale hcurv hp hq i hsep
  exact good i (.inr (.inr (.inr (hd.trans (by linarith [mul_pos ha hs])))))

/-- An outer probability estimate for separated near-optima. This also
applies to any event shown to imply separation, without enumerating
the compositions. -/
theorem separated_probability {p : ℝ → ℝ} {M : ℝ} (hp : IsDensity p) (hM : 0 ≤ M)
    (hden : ∀ᵐ x ∂volume, p x ≤ M)
    (hs : 0 < s) (he : 2*e ≤ 1) (ha : 0 < a)
    (hsmall : s ≤ 1/(16*(n:ℝ)^2)) (hscale : a*s = 16*e)
    (hcurv : 8*(4096*(n:ℝ)^5)*s ≤ a) :
    sampleLaw p n (separated n e a) ≤ ENNReal.ofReal
      ((n:ℝ) * M * (2 * n * s + 8 * (4096*(n:ℝ)^5 + n*(256*(n:ℝ)^3)) * s / a)) :=
  (measure_mono (separated_subset hs he ha hsmall hscale hcurv)).trans
    (test_probability hp hM hden hs ha le_rfl hsmall)

/-- At the draft's error scale `e ≤ a²/(128C)` we may take `s=16e/a`.
All size and remainder hypotheses of the test follow. -/
theorem scale (hn : 0 < n) (ha : 0 < a) (ha' : a ≤ 1)
    (he : 0 < e) (he' : e ≤ a^2 / (128*(4096*(n:ℝ)^5))) (h : s = 16*e/a) :
    0 < s ∧ 2*e ≤ 1 ∧ s ≤ 1/(16*(n:ℝ)^2) ∧ a*s = 16*e ∧
      8*(4096*(n:ℝ)^5)*s ≤ a := by
  have hpos : 0 < s := h.symm ▸ (by positivity : 0 < 16*e/a)
  have hscale : a*s = 16*e := by rw [h,mul_div_cancel₀ _ ha.ne']
  have hcurv : 8*(4096*(n:ℝ)^5)*s ≤ a := by
    rw [le_div_iff₀ (by positivity)] at he'
    apply le_of_mul_le_mul_right _ ha
    linarith only [he',congrArg (fun x => (128*(4096*(n:ℝ)^5))*x) hscale]
  have hsmall : s ≤ 1/(16*(n:ℝ)^2) := by
    apply le_trans _ (probe_small hn ha ha' 0)
    rw [probe,pow_zero,mul_one,le_div_iff₀ (by positivity),mul_comm s]
    exact hcurv
  have h1 : s ≤ 1 := by
    apply hsmall.trans
    rw [div_le_iff₀ (by positivity)]
    have h2 : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  exact ⟨hpos,by linarith [mul_le_mul_of_nonneg_right ha' hpos.le],
    hsmall,hscale,hcurv⟩

private theorem at_observation (i : Fin n) (h : slope X i P ≠ 0) :
    ∃ u p z q v, P = u ++ p :: z :: q :: v ∧ X i = z.1 := by
  induction P with
  | nil => exact False.elim (h rfl)
  | cons p P ih =>
    match P with
    | [] | [_] => exact False.elim (h rfl)
    | z :: q :: v =>
      by_cases he : z.1 = X i
      · exact ⟨[],p,z,q,v,rfl,he.symm⟩
      have hl : slope X i (z :: q :: v) ≠ 0 := by
        unfold slope at *
        rw [work,ite_eq_right he,mul_zero,zero_add] at h
        exact h
      obtain ⟨w,r,y,b,t,eq,hy⟩ := ih hl
      exact ⟨p :: w,r,y,b,t,by rw [eq];rfl,hy⟩

/-- A strong force determines the knot, including the side of an observation
assigned to that cut, at a fixed-composition minimum. -/
theorem slope_knot (hinj : Function.Injective X) (hp : IsPartition X P)
    (hm : ∀ Q, IsPartition X Q → Q.map Prod.snd = P.map Prod.snd →
      loss ramp n P ≤ loss ramp n Q)
    (i : Fin n) (hne : slope X i P ≠ 0) :
    ∃ u p q v, P = u ++ p ::
      (X i, if 0 < slope X i P then upto X (X i) else below X (X i)) :: q :: v := by
  obtain ⟨w,p,y,q,t,eq,hy⟩ := at_observation i hne
  subst P
  have hk := hp.count y (by simp)
  have hu := upto_le_succ hinj y.1
  obtain ⟨h1,h2⟩ := LinearZero.order hp
  have hi := inner_mem hp
  have hd := hasDerivAt_cutLoss ramp_density i.pos
    (ramp_continuousOn.continuousAt (Icc_mem_nhds hi.1 hi.2)) h1 h2
  have near : ∀ᶠ r in 𝓝 y.1, p.1 < r ∧ r < q.1 := (lt_mem_nhds h1).and (gt_mem_nhds h2)
  have alone {r : ℝ} (hr : p.1 < r ∧ r < q.1)
      (hc : below X r ≤ y.2 ∧ y.2 ≤ upto X r)
      (hl : cutLoss ramp n p q y r < cutLoss ramp n p q y y.1) : False := by
    have h := hm _ (hp.remove.insert (z := (r,y.2)) hr.1 hr.2 hc) (by simp)
    rw [loss_move w t p y q r] at h
    linarith
  refine ⟨w,p,q,t,?_⟩
  rw [slope_at i hp hy,hy]
  rw [slope_at i hp hy] at hne
  split
  · rename_i h
    obtain ⟨r,hlt,hr,hb⟩ := ((lt_left hd h).and
      ((near.filter_mono nhdsWithin_le_nhds).and (below_left X y.1))).exists
    have ne : y.2 ≠ below X y.1 :=
      fun he => alone hr (by have := below_le_upto X r;omega) hlt
    rw [show upto X y.1 = y.2 by omega]
  · rename_i h
    obtain ⟨r,hlt,hr,hb⟩ := ((lt_right hd (lt_of_le_of_ne (not_lt.mp h) hne)).and
      ((near.filter_mono nhdsWithin_le_nhds).and (upto_right X y.1))).exists
    have ne : y.2 ≠ upto X y.1 :=
      fun he => alone hr (by have := below_le_upto X r;omega) hlt
    rw [show below X y.1 = y.2 by omega]

/-- A marked label is a common knot if the two slopes are close. -/
theorem marked_common (hinj : Function.Injective X) (hp : IsPartition X P)
    (hq : IsPartition X Q)
    (hmp : ∀ R, IsPartition X R → R.map Prod.snd = P.map Prod.snd →
      loss ramp n P ≤ loss ramp n R)
    (hmq : ∀ R, IsPartition X R → R.map Prod.snd = Q.map Prod.snd →
      loss ramp n Q ≤ loss ramp n R)
    (i : Fin n) (hmark : 2*a ≤ |slope X i P|)
    (hclose : |slope X i Q - slope X i P| < a) :
    ∃ z u p q v u' p' q' v', z.1 = X i ∧ P = u ++ p :: z :: q :: v ∧
      Q = u' ++ p' :: z :: q' :: v' := by
  have ha := (abs_nonneg _).trans_lt hclose
  have hsep := abs_lt.mp hclose
  have same : (0 < slope X i P ∧ 0 < slope X i Q) ∨
      (slope X i P < 0 ∧ slope X i Q < 0) := by
    rcases le_abs.mp hmark with h|h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  obtain ⟨u,p,q,v,eq⟩ := slope_knot hinj hp hmp i (by rcases same with h|h <;> linarith)
  obtain ⟨u',p',q',v',eq'⟩ := slope_knot hinj hq hmq i (by rcases same with h|h <;> linarith)
  have iff : (0 < slope X i Q) ↔ (0 < slope X i P) := by
    rcases same with h|h
    · exact iff_of_true h.2 h.1
    · exact iff_of_false h.2.not_gt h.1.not_gt
  simp only [iff] at eq'
  exact ⟨_,u,p,q,v,u',p',q',v',rfl,eq,eq'⟩

end LinearZero.GapIntegral
