module
public import HistogramAIC.LikelihoodBroadSchedule
import Mathlib.Tactic

/-! Approximation of the residual bridge along the motion.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad

variable {n N m c k : ℕ} {X : Sample n} {l r d x J B D τ s : ℝ}

private theorem interpolate (b : Fin k → ℝ) (f : Fin (k+1) → ℝ) (a : Fin (k+1))
    (prev : ∀ i, i < a → f i = 1) (later : ∀ i, a < i → f i = 0) :
    ∑ j, b j * (f j.castSucc-f j.succ) =
      Fin.cons (α:=fun _ : Fin (k+1) => ℝ) 0 b a * (1-f a) +
      Fin.snoc (α:=fun _ : Fin (k+1) => ℝ) b 0 a * f a := by
  let L := Fin.cons (α:=fun _ : Fin (k+1) => ℝ) 0 b
  let R := Fin.snoc (α:=fun _ : Fin (k+1) => ℝ) b 0
  let g := fun i => if i = a then L i * (1-f i) else 0
  let h := fun i => if i = a then R i * f i else 0
  calc
    _ = ∑ j : Fin k, (g j.succ + h j.castSucc) := by
      apply Finset.sum_congr rfl
      intro j _
      simp only [g,h,L,R,Fin.cons_succ,Fin.snoc_castSucc]
      have hj : j.castSucc < j.succ := by exact Nat.lt_succ_self _
      rcases lt_trichotomy j.succ a with ht|ht|ht
      · simp [ht.ne,(hj.trans ht).ne,prev _ ht,prev _ (hj.trans ht)]
      · subst a
        simp [hj.ne,prev _ hj]
      rcases lt_trichotomy j.castSucc a with hu|hu|hu
      · change a.val < j.val+1 at ht
        change j.val < a.val at hu
        omega
      · subst a
        simp [hj.ne',later _ hj]
      simp [ht.ne',hu.ne',later _ ht,later _ hu]
    _ = (∑ i, g i) + ∑ i, h i := by
      rw [Finset.sum_add_distrib,Fin.sum_univ_succ g,Fin.sum_univ_castSucc h]
      simp [g,h,L,R]
    _ = _ := by simp [g,h,L,R]

variable [NeZero n]

theorem field_group (hlr : l ≤ r) (h : Monotone X) (hd : 0 < d) (hm : 0 < m)
    (he : enable (plan n N m c) l r d X = 1) (a : Fin (splits N m c+1))
    (lo : pos X l r N (a.val*m) ≤ x)
    (hi : ∀ i : Fin (splits N m c+1), a < i → x ≤ pos X l r N (i.val*m)) :
    let p := plan n N m c
    let q := share p l r d (X,x) a
    field p l r d (X,x) =
      Fin.cons (α:=fun _ : Fin (splits N m c+1) => ℝ) 0 (bridge p l r X) a * (1-q) +
      Fin.snoc (α:=fun _ : Fin (splits N m c+1) => ℝ) (bridge p l r X) 0 a * q := by
  let p := plan n N m c
  dsimp only [field]
  rw [he,one_mul]
  apply interpolate
  · intro i hi'
    have ha := enabled p hd (ne_zero_of_eq_one he) i
    unfold share
    dsimp only
    rw [max_eq_right (by change 2*d < mass (plan n N m c) l r X i at ha; linarith),
      div_eq_iff (by change 2*d < mass (plan n N m c) l r X i at ha; linarith),one_mul]
    apply Finset.sum_congr rfl
    intro e hu
    by_cases hw : weight l r X e = 0
    · simp [hw]
    obtain ⟨u,hu',rfl⟩ := Finset.mem_image.mp hu
    have hs := (Finset.mem_filter.mp hu').2
    have ht : u < a.val*m := (Nat.div_lt_iff_lt_mul hm).mp (by omega)
    rw [ramp_right _ hw ((pos_mono hlr h N ht).trans lo),mul_one]
  intro i hi'
  unfold share
  rw [Finset.sum_eq_zero,zero_div]
  intro e hu
  obtain ⟨u,hu',rfl⟩ := Finset.mem_image.mp hu
  have hs := (Finset.mem_filter.mp hu').2
  have ht : i.val*m ≤ u := (Nat.le_div_iff_mul_le hm).mp (by omega)
  exact mul_eq_zero_of_right _ (ramp_left _ ((hi i hi').trans (pos_mono hlr h N ht)))

private theorem mix {b b' : Fin k → ℝ} {q z C E : ℝ} (a : Fin (k+1))
    (hq : q ∈ Icc (0:ℝ) 1) (he : 0 ≤ E) (h : ∀ j, |b' j-b j| ≤ E)
    (hl : |Fin.cons (α:=fun _ : Fin (k+1) => ℝ) 0 b a-z| ≤ C)
    (hr : |Fin.snoc (α:=fun _ : Fin (k+1) => ℝ) b 0 a-z| ≤ C) :
    |Fin.cons (α:=fun _ : Fin (k+1) => ℝ) 0 b' a * (1-q) +
      Fin.snoc (α:=fun _ : Fin (k+1) => ℝ) b' 0 a * q-z| ≤ C+E := by
  let L := fun (f : Fin k → ℝ) => Fin.cons (α:=fun _ : Fin (k+1) => ℝ) 0 f a
  let R := fun (f : Fin k → ℝ) => Fin.snoc (α:=fun _ : Fin (k+1) => ℝ) f 0 a
  have dl : |L b'-L b| ≤ E := by
    unfold L
    induction a using Fin.cases <;> simp [he,h]
  have dr : |R b'-R b| ≤ E := by
    unfold R
    induction a using Fin.lastCases <;> simp [he,h]
  have ul := (abs_sub_le (L b') (L b) z).trans (add_le_add dl hl)
  have ur := (abs_sub_le (R b') (R b) z).trans (add_le_add dr hr)
  change |L b' * (1-q) + R b' * q-z| ≤ _
  rw [show L b' * (1-q) + R b' * q-z = (L b'-z)*(1-q)+(R b'-z)*q by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hq.2),abs_of_nonneg hq.1]
  exact (add_le_add (mul_le_mul_of_nonneg_right ul (sub_nonneg.mpr hq.2))
    (mul_le_mul_of_nonneg_right ur hq.1)).trans_eq (by ring)

theorem Window.approx (w : Window X l r J) (ord : Ordered X l) (hm : 0 < m)
    (strict : ∀ a b, a < b → X b ≤ r → X a < X b)
    (hc : binCount X l r ≤ c) (hd : 0 < d)
    (init : Initial (plan n (binCount X l r) m c) X l r B D)
    (small : 18*τ ≤ 1) (hs : s ∈ Icc (-τ) τ) (hx : x ∈ Icc l r) :
    let p := plan n (binCount X l r) m c
    let T := transport p w.lt.le hd
    enable p l r d (T.points X s) = 1 →
    |field p l r d (T.points X s,T.motion X s x)-centered X l r x| ≤
      bridgeBudget n c (2*m) J (r-l) + 18*B*τ := by
  intro p T he
  let N := binCount X l r
  let U := Finset.univ.filter fun i : Fin (splits N m c+1) => pos X l r N (i.val*m) ≤ x
  have hu : U.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    simpa [pos,vertex,atNode] using hx.1⟩⟩
  let a := U.max' hu
  have lo : pos X l r N (a.val*m) ≤ x := (Finset.mem_filter.mp (U.max'_mem hu)).2
  have hi (i : Fin (splits N m c+1)) (h : a < i) : x ≤ pos X l r N (i.val*m) := by
    by_contra! hh
    exact h.not_ge (U.le_max' i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh.le⟩))
  have hp : Monotone (T.points X s) := by
    rw [← T.sample_eq]
    exact (T.mono X s).monotone.comp ord.mono
  have hpos (t : ℕ) : pos (T.points X s) l r N t = T.motion X s (pos X l r N t) :=
    node_motion p X w.lt.le hd _ s
  rw [field_group w.lt.le hp hd hm he a (by rw [hpos]; exact (T.mono X s).monotone lo)
    (fun i h => by rw [hpos]; exact (T.mono X s).monotone (hi i h))]
  obtain ⟨hn,hl⟩ := lower_boundary ord hm strict a
  obtain ⟨y,hxy,hy,hk,hr⟩ := group_right ord hm strict w.lt hc hx.2 a hi
  have ll : l ≤ pos X l r N (a.val*m) := (node_mem w.lt.le X _).1
  change binCount X l (pos X l r N (a.val*m)) = a.val*m at hn
  rw [count_add X hx.1 hxy,count_add X ll lo,hn] at hk
  apply mix (b:=bridge p l r X) a (share_mem p _ _ _ _ hd a)
  · have := init.nonneg
    have : 0 ≤ τ := by linarith [hs.1,hs.2]
    positivity
  · intro j
    have hf := init.displacement ord.mono w.lt.le hd small hs
    exact (init.change w.lt.le _ j).trans ((mul_le_mul_of_nonneg_left
      ((node_diff _ _ _ _ _).trans hf) (by norm_num : (0:ℝ) ≤ 9)).trans_eq (by ring))
  · rw [hl,abs_sub_comm]
    exact w.increment ll hx.2 lo hc (by change binCount X (pos X l r N (a.val*m)) x ≤ 2*m; omega)
  · rw [hr]
    exact w.increment hx.1 hy hxy hc (by omega)

open PoissonGrid Rate MeasureTheory

omit [NeZero n] in
theorem approximation_event : ∀ᶠ n : ℕ in atTop, ∃ h : Sizes n,
    ∀ [NeZero n], ∃ E : Set (Sample n), MeasurableSet E ∧ (iid n).real E ≤ 2/(n:ℝ)^4 ∧
      ∀ X ∉ E, Regular X ∧ Scan X n (scanLevel n) ∧ Ready n h.floor_pos X ∧
      ∀ i : Fin (Pair.joins n+1),
        let Y := decode n (record i (draw n X))
        let p := plan n (binCount Y (start i) (stop i)) (groupSize n) (cutoff n)
        let T := choose (groupSize n) (cutoff n) ((equal_blocks _).2 i).le h.floor_pos Y
        ∀ s ∈ Icc (-(duration n)) (duration n), ∀ x ∈ Icc (start i) (stop i),
          |field p (start i) (stop i) (floorWeight n) (T.points Y s,T.motion Y s x) -
            centered Y (start i) (stop i) x| ≤ increment n + 18*amplitude n*duration n := by
  filter_upwards [scheduled_event] with n h
  obtain ⟨hs,he⟩ := h
  refine ⟨hs,?_⟩
  intro hn
  obtain ⟨E,hE,hp,ha⟩ := he
  refine ⟨E,hE,hp,?_⟩
  intro X hx
  obtain ⟨reg,scan,ready⟩ := ha X hx
  refine ⟨reg,scan,ready,?_⟩
  intro i Y p T s ht x hxx
  have hw : stop i-start i = block n := Pair.block_width i
  have w := decode_window scan (scanLevel_pos (NeZero.pos n)).le
    (show 1/(n:ℝ) ≤ stop i-start i by rw [hw]; exact hs.wide)
  have hc := w.block_cap (c:=cutoff n) (by rw [hw]; exact hs.cutoff_bound)
  obtain ⟨init,_,active⟩ := ready i
  have bound := w.approx (decoded n i _) (show 0 < groupSize n by linarith [hs.four])
    (decode_strict reg i) hc hs.floor_pos init hs.short ht hxx (active s ht)
  rw [hw] at bound
  exact bound
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Broad
