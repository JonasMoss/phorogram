module
public import Penalised.FastMatch
public import Penalised.FastGroup
import Mathlib.Tactic

/-! Replace matching bins by adjacent patches, moving each interior knot
to the start of a selected short bin. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.Bias
open Set
open scoped Classical

variable {P : Bins} {w l : ℝ}

private theorem peel {l : ℝ} {B : Bins} (h : Patch (fun _ => True) l 1 B)
    (hne : B.Nonempty) :
    ∃ t, (l,t) ∈ B ∧ l < t ∧ Patch (fun _ => True) t 1 (B.erase (l,t)) := by
  obtain ⟨e,he⟩ := hne
  obtain ⟨a,b,c⟩ := h.proper e he
  obtain ⟨⟨u,t⟩,ht,hl⟩ := h.covers l ⟨le_rfl,by linarith⟩
  have hu : u = l := le_antisymm hl.1 (h.proper _ ht).1
  subst u
  refine ⟨t,ht,hl.2,?_,fun _ _ => ⟨trivial,trivial⟩,?_,?_⟩
  · intro f hf
    obtain ⟨hne,hf'⟩ := Finset.mem_erase.mp hf
    obtain ⟨a,b,c⟩ := h.proper f hf'
    refine ⟨?_,b,c⟩
    rcases (h.sep f hf' _ ht).resolve_left hne with h'|h'
    · exact False.elim ((a.trans_lt b).not_ge h')
    exact h'
  · exact fun e he f hf => h.sep e (Finset.mem_of_mem_erase he) f (Finset.mem_of_mem_erase hf)
  intro x hx
  obtain ⟨f,hf,hx'⟩ := h.covers x ⟨(show l < t from hl.2).le.trans hx.1,hx.2⟩
  refine ⟨f,Finset.mem_erase.mpr ⟨?_,hf⟩,hx'⟩
  rintro rfl
  exact hx'.2.not_ge hx.1

private theorem move_patch (hP : Patch (fun _ => True) l 1 P) (hl : l ≤ 1)
    (a : ℝ → ℝ) (C : Cell → Bins)
    (hc : ∀ e ∈ P, a e.1 ≤ a e.2 ∧ Patch (fun _ => True) (a e.1) (a e.2) (C e) ∧
      ∀ b ∈ C e, w ≤ b.2-b.1) :
    ∃ D, a l ≤ a 1 ∧ Patch (fun _ => True) (a l) (a 1) D ∧
      (∀ b ∈ D, w ≤ b.2-b.1) ∧ ∀ F : Cell → ℝ, total D F = ∑ e ∈ P, total (C e) F := by
  induction P using Finset.strongInductionOn generalizing l with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with rfl|hne
    · have he : l = 1 := hl.eq_or_lt.resolve_right fun h => by
        obtain ⟨e,he,_⟩ := hP.covers l ⟨le_rfl,h⟩
        simp at he
      subst l
      refine ⟨∅, le_rfl, ⟨by simp, by simp, by simp, ?_⟩, by simp, by simp [total]⟩
      simp
    obtain ⟨t,ht,_,h⟩ := peel hP hne
    obtain ⟨hlt,hs,hw⟩ := hc _ ht
    obtain ⟨D,htr,hd,hv,hsum⟩ := ih _ (Finset.erase_ssubset ht)
      h (hP.proper _ ht).2.2 (fun e he => hc e (Finset.mem_of_mem_erase he))
    refine ⟨_, hlt.trans htr, hs.append hd hlt htr, ?_, ?_⟩
    · intro e he
      exact (Finset.mem_union.mp he).elim (hw e) (hv e)
    intro F
    rw [← Finset.add_sum_erase P (fun e => total (C e) F) ht, ← hsum]
    exact Finset.sum_union (hs.disjoint hd)

/-- Each knot x moves to a(x), optionally starting a short bin that ends at
b(x). Equality of the endpoints omits the insertion and preserves the count. -/
theorem insert_shorts (hP : FreePartition P) (hw : 0 < w) (a b : ℝ → ℝ)
    (ha : a 0 = 0) (hb : a 1 = 1)
    (hs : ∀ e ∈ P, a e.1 = b e.1 ∨ w ≤ b e.1-a e.1)
    (hl : ∀ e ∈ P, w ≤ a e.2-b e.1) :
    ∃ D, Valid w D ∧ ∀ F : Cell → ℝ, total D F =
      ∑ e ∈ P, ((if a e.1 = b e.1 then 0 else F (a e.1,b e.1)) + F (b e.1,a e.2)) := by
  let C := fun e : Cell => if a e.1 = b e.1 then {(b e.1,a e.2)} else
    ({(a e.1,b e.1)} ∪ {(b e.1,a e.2)} : Bins)
  have hpatch : Patch (fun _ => True) 0 1 P := ⟨hP.proper,hP.knots,hP.sep,hP.covers⟩
  have hc (e) (he : e ∈ P) :
      a e.1 ≤ a e.2 ∧ Patch (fun _ => True) (a e.1) (a e.2) (C e) ∧
      ∀ f ∈ C e, w ≤ f.2-f.1 := by
    have ht := hl e he
    have hlt := sub_pos.mp (hw.trans_le ht)
    have hL : Patch (fun _ => True) (b e.1) (a e.2) {(b e.1,a e.2)} :=
      Patch.singleton hlt trivial trivial
    unfold C
    split_ifs with h
    · rw [h]
      exact ⟨hlt.le,hL,by simpa using ht⟩
    have hu := (hs e he).resolve_left h
    have hlt' := sub_pos.mp (hw.trans_le hu)
    have hS : Patch (fun _ => True) (a e.1) (b e.1) {(a e.1,b e.1)} :=
      Patch.singleton hlt' trivial trivial
    refine ⟨(hlt'.trans hlt).le,hS.append hL hlt'.le hlt.le,?_⟩
    intro f hf
    rcases Finset.mem_union.mp hf with h'|h'
    · obtain rfl := Finset.mem_singleton.mp h'
      exact hu
    obtain rfl := Finset.mem_singleton.mp h'
    exact ht
  obtain ⟨D,_,hD,hv,hsum⟩ := move_patch hpatch zero_le_one a C hc
  rw [ha,hb] at hD
  refine ⟨D,⟨⟨hD.proper,hD.knots,hD.sep,hD.covers⟩,hv⟩,fun F => ?_⟩
  rw [hsum]
  apply Finset.sum_congr rfl
  intro e he
  unfold C
  split_ifs with h
  · simp [total]
  unfold total
  rw [Finset.sum_union (show Disjoint ({(a e.1,b e.1)} : Bins) {(b e.1,a e.2)} by simp [h])]
  simp

variable {H R : ℝ} {K : Finset ℝ} {x : ℝ → ℝ}

/-- Windows at selected interior knots. The bound R applies only to
bins whose right endpoints can move. -/
structure Windows (P : Bins) (K : Finset ℝ) (x : ℝ → ℝ) (w H R : ℝ) : Prop where
  base : Valid (w+H) P
  pos : 0 < w
  nn : 0 ≤ H
  left : 0 ∉ K
  right : 1 ∉ K
  place : ∀ t ∈ K, t ≤ x t ∧ x t + w ≤ t + H
  length : ∀ e ∈ P, e.2 ∈ K → e.2-e.1 ≤ R

def start (K : Finset ℝ) (x : ℝ → ℝ) (t : ℝ) := if t ∈ K then x t else t
def stop (K : Finset ℝ) (x : ℝ → ℝ) (w t : ℝ) := if t ∈ K then x t+w else t
def rest (K : Finset ℝ) (x : ℝ → ℝ) (w : ℝ) (e : Cell) :=
  (stop K x w e.1, start K x e.2)
def placed (x : ℝ → ℝ) (w : ℝ) (e : Cell) := (x e.1, x e.1 + w)

theorem Windows.bounds (h : Windows P K x w H R) (t : ℝ) :
    t ≤ start K x t ∧ start K x t ≤ stop K x w t ∧ stop K x w t ≤ t+H := by
  by_cases ht : t ∈ K
  · obtain ⟨h1,h2⟩ := h.place t ht
    simp [start,stop,ht,h1,h2,h.pos.le]
  simp [start,stop,ht,h.nn]

theorem Windows.width (h : Windows P K x w H R) (e : Cell) (he : e ∈ P) :
    w ≤ start K x e.2 - stop K x w e.1 := by
  linarith [(h.bounds e.1).2.2,(h.bounds e.2).1,h.base.2 e he]

theorem Windows.insert (h : Windows P K x w H R) :
    ∃ D, Valid w D ∧ ∀ F : Cell → ℝ, total D F =
      ∑ e ∈ P, ((if e.1 ∈ K then F (placed x w e) else 0) + F (rest K x w e)) := by
  have hs (e : Cell) (_ : e ∈ P) :
      start K x e.1 = stop K x w e.1 ∨ w ≤ stop K x w e.1 - start K x e.1 := by
    by_cases ht : e.1 ∈ K <;> simp [start,stop,ht]
  obtain ⟨D,hd,hsum⟩ := insert_shorts h.base.1 h.pos (start K x) (stop K x w)
    (by simp [start,h.left]) (by simp [start,h.right]) hs h.width
  refine ⟨D,hd,fun F => ?_⟩
  rw [hsum]
  apply Finset.sum_congr rfl
  intro e he
  by_cases ht : e.1 ∈ K <;> simp [start,stop,rest,placed,ht,h.pos.ne']

variable {f φ ψ : ℝ → ℝ} {B : ℝ}

theorem Windows.inside (h : Windows P K x w H R) (e : Cell) (he : e ∈ P) :
    Inside (start K x e.1,start K x e.2) := by
  have hi : Inside e := h.base.1.proper _ he
  let u := start K x e.1
  let v := start K x e.2
  have hl : e.1 ≤ u := (h.bounds e.1).1
  have hr : e.2 ≤ v := (h.bounds e.2).1
  have hu : u < v := (h.bounds e.1).2.1.trans_lt (sub_pos.mp (h.pos.trans_le (h.width e he)))
  have hv : v ≤ 1 := by
    by_cases ht : e.2 = 1
    · simp [v,start,ht,h.right]
    obtain ⟨b,hb',ht'⟩ := h.base.1.covers e.2 ⟨hi.1.trans hi.2.1.le,hi.2.2.lt_of_ne ht⟩
    have hb₁ : b.1 = e.2 := by
      rcases h.base.1.sep e he b hb' with hh|hh|hh
      · exact (ht'.2.ne (congrArg Prod.snd hh)).elim
      · exact le_antisymm ht'.1 hh
      exact (ht'.2.not_ge (hh.trans hi.2.1.le)).elim
    have hw := h.base.2 _ hb'
    have he' := (h.base.1.proper _ hb').2.2
    have hr' : v ≤ e.2+H := (h.bounds e.2).2.1.trans (h.bounds e.2).2.2
    linarith [h.pos]
  exact ⟨hi.1.trans hl,hu,hv⟩

/-- Extending a cell by a sliver of width H costs only the loss of its
original average on the sliver. The bound R is needed only for extensions. -/
theorem Windows.gap_bound (h : Windows P K x w H R) (hf : Continuous f)
    (hp : Continuous (φ ∘ f)) (hs : Supports f φ ψ) (hb : 0 ≤ B)
    (hc : ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, y ≤ t →
      residual φ ψ (f t) (f y) ≤ B*(t-y)^2)
    (e : Cell) (he : e ∈ P) :
    gap f φ (start K x e.1,start K x e.2) ≤ gap f φ e + H*(B*(R+H)^2) := by
  have hi : Inside e := h.base.1.proper _ he
  let u := start K x e.1
  let v := start K x e.2
  have hl : e.1 ≤ u := (h.bounds e.1).1
  have hr : e.2 ≤ v := (h.bounds e.2).1
  have hu : u < v := (h.bounds e.1).2.1.trans_lt (sub_pos.mp (h.pos.trans_le (h.width e he)))
  have hv : v ≤ 1 := (h.inside e he).2.2
  have hi' : Inside (u,v) := ⟨hi.1.trans hl,hu,hv⟩
  let c := avg f e
  let F := fun t => residual φ ψ (f t) c
  have hF : Continuous F :=
    (hp.sub continuous_const).sub (continuous_const.mul (hf.sub continuous_const))
  obtain ⟨y,hy,hy'⟩ := avg_attained hf hi
  have hy₁ := Icc_subset_Icc hi.1 hi.2.2 (Ioo_subset_Icc_self hy)
  have nn (t) (ht : t ∈ Icc (0:ℝ) 1) : 0 ≤ residual φ ψ (f t) c := by
    unfold c
    rw [← hy']
    exact hs t ht _ hy₁
  have h0 : 0 ≤ ∫ t in e.1..u, F t := intervalIntegral.integral_nonneg hl fun t ht =>
    nn t (Icc_subset_Icc hi.1 (hu.le.trans hv) ht)
  have h1 : gap f φ (u,v) ≤ ∫ t in u..v, F t := by
    change _ ≤ ∫ t in u..v, residual φ ψ (f t) c
    rw [decomposition hf hp hi']
    obtain ⟨z,hz,hz'⟩ := avg_attained hf hi'
    rw [← hz']
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hu.le)
      (nn z (Icc_subset_Icc hi'.1 hi'.2.2 (Ioo_subset_Icc_self hz))))
  have h2 : (∫ t in e.2..v, F t) ≤ H*(B*(R+H)^2) := by
    by_cases ht : e.2 ∈ K
    · have hr' : v ≤ e.2+H := (h.bounds e.2).2.1.trans (h.bounds e.2).2.2
      calc
        _ ≤ ∫ _ in e.2..v, B*(R+H)^2 := by
          apply intervalIntegral.integral_mono_on hr (hF.intervalIntegrable _ _)
            intervalIntegrable_const
          intro t hte
          have hy₀ := hy.2.le.trans hte.1
          unfold F c
          rw [← hy']
          refine (hc t (Icc_subset_Icc (hi.1.trans hi.2.1.le) hv hte) y hy₁ hy₀).trans ?_
          apply mul_le_mul_of_nonneg_left _ hb
          exact pow_le_pow_left₀ (sub_nonneg.mpr hy₀)
            (by linarith [h.length e he ht,hy.1,hte.2]) 2
        _ ≤ _ := by
          rw [intervalIntegral.integral_const,smul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hb (sq_nonneg _))
    have hv' : v = e.2 := by simp [v,start,ht]
    rw [hv',intervalIntegral.integral_same]
    exact mul_nonneg h.nn (mul_nonneg hb (sq_nonneg _))
  have h3 : (∫ t in e.1..u, F t) + (∫ t in u..v, F t) =
      gap f φ e + ∫ t in e.2..v, F t := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _)
      (hF.intervalIntegrable _ _),← centered hf hp hi ψ]
    exact (intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _)
      (hF.intervalIntegrable _ _)).symm
  change gap f φ (u,v) ≤ _
  linarith only [h0,h1,h2,h3]


def Inserted (P D : Bins) (K : Finset ℝ) (x : ℝ → ℝ) (w : ℝ) :=
  ∀ F : Cell → ℝ, total D F =
    ∑ e ∈ P, ((if e.1 ∈ K then F (placed x w e) else 0) + F (rest K x w e))

theorem Windows.bias {D : Bins} (h : Windows P K x w H R) (hi : Inserted P D K x w)
    (hf : Continuous f) (hp : Continuous (φ ∘ f)) (hs : Supports f φ ψ) (hb : 0 ≤ B)
    (hc : ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, y ≤ t →
      residual φ ψ (f t) (f y) ≤ B*(t-y)^2) :
    total D (gap f φ) ≤ total P (gap f φ) + P.card*(H*(B*(R+H)^2)) := by
  rw [hi,show total P (gap f φ) = ∑ e ∈ P, gap f φ e from rfl,
    ← nsmul_eq_mul, ← Finset.sum_const,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro e he
  refine le_trans ?_ (h.gap_bound hf hp hs hb hc e he)
  by_cases ht : e.1 ∈ K
  · have h1 : start K x e.1 < stop K x w e.1 := by simp [start,stop,ht,h.pos]
    have h2 := sub_pos.mp (h.pos.trans_le (h.width e he))
    simpa only [ht,↓reduceIte,placed,rest,start,stop] using
      gap_split hf hp hs _ _ _ (h.inside e he) h1 h2
  simp [ht,rest,start,stop]

open Real Filter

private theorem join_bounds (Z : Finset ℝ) (l r : ℝ) (hm : l < r)
    (hloc : ∀ u v : ℝ, l ≤ u → u < v → v ≤ r →
      (∀ z ∈ Z, v ≤ z ∨ z ≤ u) → |f v - f u| ≤ B*(v-u)) :
    |f r - f l| ≤ B*(r-l) := by
  induction Z using Finset.induction_on generalizing l r with
  | empty => exact hloc _ _ le_rfl hm le_rfl (by simp)
  | @insert z Z _ ih =>
    have aux (a b : ℝ) (ha : l ≤ a) (hab : a < b) (hb : b ≤ r) (hz : b ≤ z ∨ z ≤ a) :
        |f b - f a| ≤ B*(b-a) := by
      apply ih _ _ hab
      intro u v hu huv hv h
      apply hloc _ _ (ha.trans hu) huv (hv.trans hb)
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact hz.imp (fun h => hv.trans h) (fun h => h.trans hu)
      exact h t ht
    by_cases hz : r ≤ z ∨ z ≤ l
    · exact aux _ _ le_rfl hm le_rfl hz
    push Not at hz
    linarith only [abs_sub_le (f r) (f z) (f l),
      aux l z le_rfl hz.2 hz.1.le (.inl le_rfl),
      aux z r hz.2.le hz.1 le_rfl (.inr le_rfl)]

variable {g : ℝ → ℝ} {a V C : ℝ} {Z : Finset ℝ} {p : ℕ}

/-- Under the regularity inputs already used in the fast-width bias
theorem, the loss incurred across a displaced cut is at most quadratic. -/
theorem Regular.residual_bound (h : Regular f g a V C) (ha : 0 ≤ a)
    (hm : Modulus f g a Z p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, y ≤ t →
      residual (phi a) (psi a) (f t) (f y) ≤ B*(t-y)^2 := by
  have hc (s : ℝ) := h.cont.continuousOn.rpow_const
    (s := Icc (0:ℝ) 1) (p := s) (fun x hx => Or.inl (h.pos x hx).ne')
  let A := fun x => (f x^a)^2 * f x^(a-1)
  have hpos (x) (hx : x ∈ Icc (0:ℝ) 1) : 0 < A x := by
    have := h.pos _ hx
    unfold A
    positivity
  have hcA : ContinuousOn A (Icc 0 1) := ((hc a).pow 2).mul (hc (a-1))
  obtain ⟨u,hu,hu'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    ((continuousOn_const (c := C^3)).div hcA fun t ht => (hpos t ht).ne')
  obtain ⟨v,hv,hv'⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    (hc (a-1))
  let G := √(C^3/A u)
  have hg (t) (ht : t ∈ Icc (0:ℝ) 1) : |g t| ≤ G := by
    have h1 : g t ^ 2 ≤ C^3/A t := by
      rw [le_div_iff₀ (hpos t ht),mul_comm]
      change (f t ^ a)^2 * f t^(a-1)*g t^2 ≤ C^3
      rw [← profile_cube g a (h.pos _ ht)]
      exact pow_le_pow_left₀ (h.nn _ ht) (h.bound _ ht) 3
    exact (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt (h1.trans (hu' ht)))
  obtain ⟨L,hL,hder⟩ := ((eventually_gt_atTop (0:ℝ)).and hm).exists
  have hk := rpow_pos_of_pos (h.pos _ hv) (a-1)
  refine ⟨f v^(a-1)*G^2,mul_nonneg hk.le (sq_nonneg _),?_⟩
  intro t ht y hy hyt
  have hb : |f t - f y| ≤ G*(t-y) := by
    rcases hyt.eq_or_lt with rfl|hlt
    · simp
    apply join_bounds (Z ∪ grid (L^p)) _ _ hlt
    intro l r hl hlr hr hz
    have hi : Inside (l,r) := ⟨hy.1.trans hl,hlr,hr.trans ht.2⟩
    have hd := (hder _ hi (fun z hz' => hz z (Finset.mem_union_left _ hz'))
      (small (pow_pos hL _) hi (fun z hz' => hz z (Finset.mem_union_right _ hz')))).1
    obtain ⟨z,hz',he⟩ := exists_hasDerivAt_eq_slope f g hlr h.cont.continuousOn hd
    have hbound := hg z (Icc_subset_Icc hi.1 hi.2.2 (Ioo_subset_Icc_self hz'))
    rw [he,abs_div,abs_of_pos (sub_pos.mpr hlr)] at hbound
    exact (div_le_iff₀ (sub_pos.mpr hlr)).mp hbound
  refine (upper_curvature ha (h.pos _ ht) (h.pos _ hy) (k := f v^(a-1)) ?_).trans ?_
  · intro z hz
    obtain ⟨s,hs,rfl⟩ := intermediate_value_uIcc (a := t) (b := y) h.cont.continuousOn hz
    exact hv' (uIcc_subset_Icc ht hy hs)
  rw [mul_assoc,← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hk.le
  simpa using pow_le_pow_left₀ (abs_nonneg _) hb 2

variable {D : Bins} {J : ℝ}

/-- Average heights on nearby cells can be compared at intermediate points. -/
private theorem compare_weight (hf : Continuous f) (hj : 0 ≤ J)
    (hl : ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 1 → |f l ^ a - f r ^ a| ≤ J*(r-l))
    (e b : Cell) (he : Inside e) (hb : Inside b)
    (h1 : e.1 ≤ b.1) (h2 : b.2 ≤ e.2 + (e.2-e.1)) :
    |powerWeight f a b - powerWeight f a e| ≤ 2*J*(e.2-e.1) := by
  obtain ⟨u,hu,hu'⟩ := avg_attained hf hb
  obtain ⟨v,hv,hv'⟩ := avg_attained hf he
  change |avg f b ^ a - avg f e ^ a| ≤ _
  rw [← hu',← hv',mul_comm 2,mul_assoc]
  rcases le_total u v with h|h
  · exact (hl u v (hb.1.trans hu.1.le) h (hv.2.le.trans he.2.2)).trans
      (mul_le_mul_of_nonneg_left (by linarith [hu.1,hv.2,he.2.1]) hj)
  rw [abs_sub_comm]
  exact (hl v u (he.1.trans hv.1.le) h (hu.2.le.trans hb.2.2)).trans
    (mul_le_mul_of_nonneg_left (by linarith [hu.2,hv.1]) hj)

private theorem Windows.rest_inside (h : Windows P K x w H R) (e : Cell) (he : e ∈ P) :
    Inside (rest K x w e) ∧
    (e.1 ∈ K → Inside (placed x w e)) := by
  have hi := h.inside e he
  have hu := sub_pos.mp (h.pos.trans_le (h.width e he))
  refine ⟨⟨hi.1.trans (h.bounds e.1).2.1,hu,hi.2.2⟩,?_⟩
  intro ht
  have hi' : Inside (start K x e.1,stop K x w e.1) :=
    ⟨hi.1,by simp [start,stop,ht,h.pos],hu.le.trans hi.2.2⟩
  simpa [start,stop,placed,ht] using hi'

theorem Windows.weight (h : Windows P K x w H R) (hi : Inserted P D K x w)
    (hf : Continuous f) (hj : 0 ≤ J)
    (hl : ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 1 → |f l ^ a - f r ^ a| ≤ J*(r-l))
    (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 < f t) :
    total D (powerWeight f a) ≤ 2*total P (powerWeight f a) + 4*J := by
  have hlen : ∑ e ∈ P, (e.2-e.1) = 1 := by
    simpa using sum_integral_eq h.base.1 (intervalIntegrable_const (c := (1:ℝ)))
  rw [hi]
  calc
    _ ≤ ∑ e ∈ P, (2*powerWeight f a e + 4*J*(e.2-e.1)) := by
      apply Finset.sum_le_sum
      intro e he
      have he' : Inside e := h.base.1.proper _ he
      obtain ⟨hb,hb'⟩ := h.rest_inside e he
      have ht := (h.bounds e.2).2.1.trans (h.bounds e.2).2.2
      have hw : H ≤ e.2-e.1 := by linarith [h.base.2 _ he,h.pos]
      have hc := (abs_le.mp (compare_weight hf hj hl e _ he' hb
        ((h.bounds e.1).1.trans (h.bounds e.1).2.1) (ht.trans (by linarith)))).2
      by_cases hx : e.1 ∈ K
      · rw [ite_eq_left hx]
        have hr : (placed x w e).2 ≤ e.2 + (e.2-e.1) := by
          unfold placed
          dsimp
          linarith [(h.place _ hx).2,he'.2.1]
        have hc' := (abs_le.mp (compare_weight hf hj hl e _ he' (hb' hx)
          (h.place _ hx).1 hr)).2
        linarith only [hc,hc']
      rw [ite_eq_right hx]
      obtain ⟨y,hy,hy'⟩ := avg_attained hf he'
      have hn : 0 ≤ powerWeight f a e := by
        change 0 ≤ avg f e ^ a
        rw [← hy']
        exact rpow_nonneg (hp _ (Icc_subset_Icc he'.1 he'.2.2 (Ioo_subset_Icc_self hy))).le _
      linarith only [hc,hn,mul_nonneg hj (sub_nonneg.mpr he'.2.1.le)]
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,hlen,mul_one]
      rfl

open MeasureTheory

theorem Windows.noise_lower {Q : Measure ℝ} {n : ℕ} {X : Fin n → ℝ} {T : ℝ}
    (h : Windows P K x w H R) (hi : Inserted P D K x w)
    (hf : Continuous f) (hj : 0 ≤ J)
    (hl : ∀ l r : ℝ, 0 ≤ l → l ≤ r → r ≤ 1 → |f l ^ a - f r ^ a| ≤ J*(r-l))
    (hp : ∀ t ∈ Icc (0:ℝ) 1, 0 < f t) (hv : ∀ t ∈ Icc (0:ℝ) 1, f t ^ a ≤ V)
    (ht : 0 ≤ T) (hs : ∀ t ∈ K, T ≤ score Q (Ico (x t) (x t+w)) X ^ 2) :
    T * (total P (powerWeight f a) - 2*J - (P.filter fun e => e.1 ∉ K).card * V) ≤
      noise Q X D (powerWeight f a) := by
  have hlen : ∑ e ∈ P, (e.2-e.1) = 1 := by
    simpa using sum_integral_eq h.base.1 (intervalIntegrable_const (c := (1:ℝ)))
  let N := fun e : Cell => powerWeight f a e * score Q (Ico e.1 e.2) X ^ 2
  have hW (e : Cell) (he : Inside e) : 0 ≤ powerWeight f a e ∧ powerWeight f a e ≤ V := by
    obtain ⟨y,hy,hy'⟩ := avg_attained hf he
    have hy'' := Icc_subset_Icc he.1 he.2.2 (Ioo_subset_Icc_self hy)
    change 0 ≤ avg f e ^ a ∧ avg f e ^ a ≤ V
    rw [← hy']
    exact ⟨rpow_nonneg (hp _ hy'').le _,hv _ hy''⟩
  change _ ≤ total D N
  rw [hi]
  calc
    _ = ∑ e ∈ P, T*(powerWeight f a e - 2*J*(e.2-e.1) - (if e.1 ∉ K then V else 0)) := by
      rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hlen,
        mul_one,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      rfl
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro e he
      have he' : Inside e := h.base.1.proper _ he
      obtain ⟨hb,hb'⟩ := h.rest_inside e he
      have hn : 0 ≤ N (rest K x w e) := mul_nonneg (hW _ hb).1 (sq_nonneg _)
      apply le_add_of_le_of_nonneg _ hn
      by_cases hx : e.1 ∈ K
      · rw [ite_eq_left hx,ite_eq_right (not_not.mpr hx),sub_zero]
        have hr : (placed x w e).2 ≤ e.2 + (e.2-e.1) := by
          unfold placed
          dsimp
          linarith [(h.place _ hx).2,he'.2.1,h.base.2 _ he,h.pos]
        have hc := (abs_le.mp (compare_weight hf hj hl e _ he' (hb' hx)
          (h.place _ hx).1 hr)).1
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right (by linarith only [hc] :
            powerWeight f a e - 2*J*(e.2-e.1) ≤ powerWeight f a (placed x w e)) ht).trans
          (mul_le_mul_of_nonneg_left (hs _ hx) (hW _ (hb' hx)).1)
      rw [ite_eq_right hx,ite_eq_left hx]
      apply mul_nonpos_of_nonneg_of_nonpos ht
      linarith only [(hW _ he').2,mul_nonneg hj (sub_nonneg.mpr he'.2.1.le)]

end OracleCount.Penalised.Extreme.Fast.Bias
