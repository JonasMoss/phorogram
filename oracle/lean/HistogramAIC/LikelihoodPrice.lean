module
public import HistogramAIC.LikelihoodTrial
import Mathlib.Tactic

/-! Price comparison on a finite mesh. See oracle/notes/likelihood-count.md,
"Consistency of the random correction", display (32). -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean

/-- Each block offers finitely many (count, reward) pairs. -/
structure Menu (b : ℕ) where
  paths : Fin b → Finset (ℝ × ℝ)
  nonempty : ∀ i, (paths i).Nonempty

namespace Menu
variable {b : ℕ} (A : Menu b)
abbrev Path (b : ℕ) := Fin b → ℝ × ℝ
def total (x : Path b) := ∑ i, (x i).1
def net (p : ℝ) (v : ℝ × ℝ) := v.2 - p*v.1
def value (p : ℝ) (x : Path b) := ∑ i, net p (x i)
def best (p : ℝ) : Path b := fun i =>
  ((A.paths i).exists_max_image (net p) (A.nonempty i)).choose
def W (p : ℝ) := value p (A.best p)

theorem wins (p : ℝ) (i : Fin b) :
    A.best p i ∈ A.paths i ∧ ∀ v ∈ A.paths i, net p v ≤ net p (A.best p i) :=
  ((A.paths i).exists_max_image (net p) (A.nonempty i)).choose_spec

theorem monotone_count {p q : ℝ} (hpq : p < q) (i : Fin b) :
    (A.best q i).1 ≤ (A.best p i).1 := by
  have h := (A.wins p i).2 _ (A.wins q i).1
  have g := (A.wins q i).2 _ (A.wins p i).1
  unfold net at *
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hpq)
  linarith

/-- Round a target sum from below, missing by at most one summand. -/
theorem partial_sum (s : Finset (Fin b)) (d : Fin b → ℝ) {B t : ℝ}
    (hB : 0 ≤ B) (hd : ∀ i, d i ≤ B) (ht : 0 ≤ t) (hs : t ≤ ∑ i ∈ s, d i) :
    ∃ u ⊆ s, (∑ i ∈ u, d i) ≤ t ∧ t ≤ (∑ i ∈ u, d i)+B := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty] at hs
    exact ⟨∅,Finset.Subset.refl _,by simpa,by simpa using hs.trans hB⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi] at hs
    by_cases h : t ≤ ∑ j ∈ s, d j
    · obtain ⟨u,hu,h1,h2⟩ := ih h
      exact ⟨u,hu.trans (Finset.subset_insert _ _),h1,h2⟩
    exact ⟨s,Finset.subset_insert _ _,le_of_not_ge h,by linarith [hd i]⟩

/-- A mixture of winning paths at adjacent prices. -/
theorem mix {p q k B : ℝ} (hpq : p < q)
    (hk : k ≤ total (A.best p)) (hl : total (A.best q) ≤ k)
    (hB : 0 ≤ B) (hu : ∀ i, (A.best p i).1 ≤ B)
    (hn : ∀ i, 0 ≤ (A.best q i).1) :
    ∃ x : Path b, (∀ i, x i = A.best p i ∨ x i = A.best q i) ∧
      k ≤ total x ∧ total x ≤ k+B ∧
      A.W p ≤ value p x + (q-p)*total (A.best p) := by
  let d := fun i => (A.best p i).1 - (A.best q i).1
  have hsum : total (A.best p)-k ≤ ∑ i, d i := by
    unfold d
    rw [Finset.sum_sub_distrib]
    unfold total at *
    linarith
  obtain ⟨u,_,h1,h2⟩ := partial_sum _ d hB
    (fun i => (sub_le_self _ (hn i)).trans (hu i)) (sub_nonneg.mpr hk) hsum
  let x : Path b := fun i => if i ∈ u then A.best q i else A.best p i
  have hx (i) : x i = A.best p i ∨ x i = A.best q i := by unfold x; split <;> simp
  have he : total (A.best p) - total x = ∑ i ∈ u, d i := by
    unfold total
    rw [← Finset.sum_sub_distrib,← Finset.sum_filter_of_ne (s:=Finset.univ) (p:=fun i => i ∈ u)
      (by intro i _ h; by_contra h'; simp [x,h'] at h)]
    simp [x,d]
    exact Finset.sum_congr rfl (fun i hi => by simp [hi])
  refine ⟨x,hx,by linarith,by linarith,?_⟩
  unfold W value total
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hh := (A.wins q i).2 _ (A.wins p i).1
  have ht := mul_nonneg (sub_nonneg.mpr hpq.le) (hn i)
  have hm := A.monotone_count hpq i
  rcases hx i with h|h
  · rw [h]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hpq.le) ((hn i).trans hm))
  rw [h]
  unfold net at *
  linarith

/-- Endpoint counts bracket the target. The step bound only needs
to hold for consecutive prices in the finite mesh. -/
structure Bracket (s : Finset ℝ) (k B h : ℝ) : Prop where
  left : ∃ p ∈ s, k ≤ total (A.best p)
  right : ∃ p ∈ s, total (A.best p) ≤ k
  spacing : ∀ p ∈ s, ∀ q ∈ s, p < q → (∀ r ∈ s, p < r → q ≤ r) → q-p ≤ h
  cap : ∀ p ∈ s, ∀ i, 0 ≤ (A.best p i).1 ∧ (A.best p i).1 ≤ B
  nonneg : 0 ≤ B
  step : 0 ≤ h

variable {A} {s : Finset ℝ} {k B h : ℝ}

theorem Bracket.round (H : A.Bracket s k B h) :
    ∃ p ∈ s, ∃ x : Path b, (∀ i, ∃ q ∈ s, x i = A.best q i) ∧
      k ≤ total x ∧ total x ≤ k+B ∧
      A.W p ≤ value p x + h*(b*B) := by
  classical
  obtain ⟨l,hl,hl'⟩ := H.left
  obtain ⟨r,hr,hr'⟩ := H.right
  let f := fun p => total (A.best p)
  let u := s.filter fun p => k ≤ f p
  have hu : u.Nonempty := ⟨l,Finset.mem_filter.mpr ⟨hl,hl'⟩⟩
  let p := u.max' hu
  obtain ⟨hp,hk⟩ := Finset.mem_filter.mp (u.max'_mem hu)
  change p ∈ s at hp
  change k ≤ total (A.best p) at hk
  refine ⟨p,hp,?_⟩
  rcases hk.eq_or_lt with he|ht
  · exact ⟨A.best p,fun i => ⟨p,hp,rfl⟩,he.le,he.ge.trans
      (le_add_of_nonneg_right H.nonneg),le_add_of_nonneg_right
        (mul_nonneg H.step (mul_nonneg (Nat.cast_nonneg _) H.nonneg))⟩
  have hpr : p < r := by
    by_contra! hn
    rcases hn.eq_or_lt with e|e
    · rw [e] at hr'
      exact ht.not_ge hr'
    have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => A.monotone_count e i)
    exact ht.not_ge (hh.trans hr')
  let v := s.filter fun q => p < q
  have hv : v.Nonempty := ⟨r,Finset.mem_filter.mpr ⟨hr,hpr⟩⟩
  let q := v.min' hv
  have hq : q ∈ s ∧ p < q := Finset.mem_filter.mp (v.min'_mem hv)
  have hgap := H.spacing p hp q hq.1 hq.2 fun t h1 h2 =>
    v.min'_le t (Finset.mem_filter.mpr ⟨h1,h2⟩)
  have hlow : total (A.best q) ≤ k := by
    by_contra! he
    exact hq.2.not_ge (u.le_max' q (Finset.mem_filter.mpr ⟨hq.1,he.le⟩))
  obtain ⟨x,hx,h1,h2,h3⟩ := A.mix hq.2 hk hlow H.nonneg
    (fun i => (H.cap p hp i).2) (fun i => (H.cap q hq.1 i).1)
  refine ⟨x,?_,h1,h2,h3.trans (add_le_add le_rfl ?_)⟩
  · intro i
    rcases hx i with a|a
    · exact ⟨p,hp,a⟩
    exact ⟨q,hq.1,a⟩
  have hmax := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (H.cap p hp i).2)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hmax
  exact mul_le_mul hgap hmax (Finset.sum_nonneg fun i _ => (H.cap p hp i).1) H.step

/-- Compare against a split global fit. A join need only be supplied
for mixtures of winners, within one block of the desired count. -/
theorem Bracket.compare (H : A.Bracket s k B h)
    {T F k' J S : ℝ}
    (join : ∀ p ∈ s, ∀ x : Path b, (∀ i, ∃ q ∈ s, x i = A.best q i) →
       k ≤ total x → total x ≤ k+B → value p x ≤ T-p*k+J)
    (split : ∀ p ∈ s, T-p*k ≤ F-p*k'+S) :
    ∃ p ∈ s, A.W p ≤ F-p*k'+(J+S+h*(b*B)) := by
  obtain ⟨p,hp,x,hx,h1,h2,h3⟩ := H.round
  exact ⟨p,hp,by linarith [join p hp x hx h1 h2,split p hp]⟩

end Menu

open Set
variable {n : ℕ} [NeZero n]

/-- Signed tests of the fixed split path. Only its reward, summed over
the two motions, needs a derivative. No derivative of the maximiser. -/
theorem moved {t z e : ℝ} (ht : 0 < t) (f d : ℝ → ℝ)
    (hd : ∀ s ∈ Icc (-t) t, HasDerivAt f (d s) s)
    (herr : ∀ s ∈ Icc (-t) t, |d s-z| ≤ e) :
    f 0+t*z ≤ f t+t*e ∧ f 0-t*z ≤ f (-t)+t*e := by
  have hc : ContinuousOn f (Icc (-t) t) :=
    fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have hl : Icc (-t) 0 ⊆ Icc (-t) t := Icc_subset_Icc le_rfl ht.le
  have hr : Icc 0 t ⊆ Icc (-t) t := Icc_subset_Icc (by linarith) le_rfl
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope f d ht (hc.mono hr)
    (fun s hs => hd s (hr (Ioo_subset_Icc_self hs)))
  obtain ⟨v,hv,hg⟩ := exists_hasDerivAt_eq_slope f d (neg_lt_zero.mpr ht) (hc.mono hl)
    (fun s hs => hd s (hl (Ioo_subset_Icc_self hs)))
  rw [sub_zero,eq_div_iff ht.ne'] at he
  rw [zero_sub,neg_neg,eq_div_iff ht.ne'] at hg
  have hu' := (abs_le.mp (herr u (hr (Ioo_subset_Icc_self hu)))).1
  have hv' := (abs_le.mp (herr v (hl (Ioo_subset_Icc_self hv)))).2
  constructor
  · linarith [mul_le_mul_of_nonneg_left hu' ht.le]
  linarith [mul_le_mul_of_nonneg_left hv' ht.le]

/-- Mean increments obtained by integrating bounded changes in the
expected active derivative. This works through switches of the maximiser. -/
def SmoothAt (t e w wp wm : ℝ) : Prop :=
  ∃ (g : ℝ → ℝ) (a : ℝ), IntervalIntegrable g volume 0 t ∧
    IntervalIntegrable g volume (-t) 0 ∧
    wp-2*w = ∫ s in (0:ℝ)..t, g s ∧
    2*w-wm = ∫ s in (-t)..0, g s ∧
    ∀ s ∈ Icc (-t) t, |g s-a| ≤ e/2

theorem SmoothAt.second {t e w wp wm : ℝ} (h : SmoothAt t e w wp wm)
    (ht : 0 < t) : wp+wm-4*w ≤ t*e := by
  obtain ⟨g,a,hg,hg',he,he',ha⟩ := h
  have hr := intervalIntegral.integral_mono_on ht.le hg
    (intervalIntegrable_const (c:=a+e/2)) fun s hs =>
      sub_le_iff_le_add'.mp (abs_le.mp (ha s ⟨by linarith [hs.1],hs.2⟩)).2
  have hl := intervalIntegral.integral_mono_on (neg_nonpos.mpr ht.le)
    (intervalIntegrable_const (c:=a-e/2)) hg' fun s hs => by
      linarith [(abs_le.mp (ha s ⟨hs.1,by linarith [hs.2]⟩)).1]
  rw [intervalIntegral.integral_const,smul_eq_mul,← he] at hr
  rw [intervalIntegral.integral_const,smul_eq_mul,← he'] at hl
  linarith

namespace BlocksAt

/-- Local costs to verify at one count. J allows joining and restoring
the count, S bounds lost reward from splitting, L bounds extra cuts. -/
def Local (D : BlocksAt n) (X : Sample n) (j : ℕ) (e : ℝ) : Prop :=
  let p := D.price j
  let k : ℝ := (j+1:ℕ)
  let t := D.step
  ∃ (b : ℕ) (A : Menu b) (B h P J S L F k' : ℝ) (f d : ℝ → ℝ),
    A.Bracket D.mesh k B h ∧
    (∀ q ∈ D.mesh, D.base X q = A.W q ∧ 0 ≤ q ∧ q ≤ P) ∧
    (∀ x : Menu.Path b, (∀ i, ∃ q ∈ D.mesh, x i = A.best q i) →
      k ≤ Menu.total x → Menu.total x ≤ k+B →
        (∑ i, (x i).2) ≤ train j X+J) ∧
    train j X ≤ F+S ∧ |k'-k| ≤ L ∧
    J+S+P*L+h*(b*B) ≤ t*e ∧ P*L ≤ t*e ∧
    f 0 = 2*F ∧ f t-2*p*k' ≤ D.plus X p ∧ f (-t)-2*p*k' ≤ D.minus X p ∧
    (∀ s ∈ Icc (-t) t, HasDerivAt f (d s) s) ∧
    (∀ s ∈ Icc (-t) t, |d s-gap j X| ≤ e)

theorem local_tests {D : BlocksAt n} {X : Sample n} {j : ℕ} {e : ℝ}
    (h : D.Local X j e)
    (h0 : ∀ r ∈ D.mesh, |D.base X r-D.w r| ≤ D.step*e)
    (h1 : ∀ r ∈ D.mesh, D.plus X r ≤ D.wp r+D.step*e)
    (h2 : ∀ r ∈ D.mesh, D.minus X r ≤ D.wm r+D.step*e)
    (h3 : ∀ r ∈ D.mesh, SmoothAt D.step e (D.w r) (D.wp r) (D.wm r)) :
    D.tests X j e := by
  obtain ⟨b,A,B,h,P,J,S,L,F,k',f,d,H,hu,hj,hs,hk,hcost,hcount,hf,hp,hm,hd,he⟩ := h
  have hP := (hu _ (D.mem j)).2
  have hL := (abs_nonneg _).trans hk
  have hjoin : ∀ q ∈ D.mesh, ∀ x : Menu.Path b, (∀ i, ∃ r ∈ D.mesh, x i = A.best r i) →
      ((j+1:ℕ):ℝ) ≤ Menu.total x → Menu.total x ≤ (j+1:ℕ)+B →
      Menu.value q x ≤ train j X-q*(j+1:ℕ)+J := by
    intro q hq x hx ha hb
    unfold Menu.value Menu.net
    rw [Finset.sum_sub_distrib,← Finset.mul_sum]
    have ht := mul_le_mul_of_nonneg_left ha (hu q hq).2.1
    unfold Menu.total at ht
    linarith [hj x hx ha hb]
  have hsplit : ∀ q ∈ D.mesh, train j X-q*(j+1:ℕ) ≤ F-q*k'+(S+P*L) := by
    intro q hq
    obtain ⟨_,hlo,hhi⟩ := hu q hq
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp hk).2 hlo,mul_le_mul_of_nonneg_right hhi hL]
  obtain ⟨q,hq,hq'⟩ := H.compare hjoin hsplit
  obtain ⟨hu',hlo,hhi⟩ := hu q hq
  obtain ⟨ha,hb⟩ := moved D.pos f d hd he
  refine ⟨h0,h1 _ (D.mem j),h2 _ (D.mem j),(h3 _ (D.mem j)).second D.pos,
    q,hq,F,k',?_,?_,?_,?_⟩
  · rw [hu']
    linarith
  · apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact (mul_le_mul (abs_le.mpr ⟨by linarith [hP.1], by linarith [hP.2]⟩)
      hk (abs_nonneg _) (hlo.trans hhi)).trans hcount
  · linarith
  · linarith

end BlocksAt

/-- Two failure scales. On A we only have the deterministic bound
2nH. On B outside A the ordinary scan still bounds the gap by U. -/
def PriceEvents (c M : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, let n := m+1
    ∃ (D : BlocksAt n) (e U : ℝ) (A B : Set (Sample n)),
    0 ≤ e ∧ 0 ≤ U ∧ MeasurableSet A ∧ MeasurableSet B ∧
    (iid n).real A + (iid n).real B < 1 ∧
    e + (2*n*H n+U+13*e)*(iid n).real A + (2*U+13*e)*(iid n).real B ≤ ε*root n ∧
    (∀ r ∈ D.mesh, SmoothAt D.step e (D.w r) (D.wp r) (D.wm r)) ∧
    ∀ᵐ X ∂iid n, X ∉ A →
      (∀ j, windowAt c M n j → |gap j X| ≤ U) ∧
      (X ∉ B →
        (∀ r ∈ D.mesh, |D.base X r-D.w r| ≤ D.step*e) ∧
        (∀ r ∈ D.mesh, D.plus X r ≤ D.wp r+D.step*e) ∧
        (∀ r ∈ D.mesh, D.minus X r ≤ D.wm r+D.step*e) ∧
        ∀ j, windowAt c M n j → D.Local X j e)

variable {c M : ℝ}

theorem blocks_of_prices (h : PriceEvents c M) : BlockBounds c M := by
  intro ε he
  filter_upwards [h ε he] with m hm
  let n := m+1
  obtain ⟨D,e,U,A,B,he',hu,ha,hb,hprob,hcost,hs,hX⟩ := hm
  have hex : ∃ X ∉ A ∪ B,
      (∀ j, windowAt c M n j → |gap j X| ≤ U) ∧
      ∀ j, windowAt c M n j → D.tests X j e := by
    by_contra hno
    have hfull : (iid n).real univ ≤ (iid n).real (A ∪ B) := by
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono_ae
      filter_upwards [hX] with X hx
      intro _
      by_contra hbad
      obtain ⟨h1,h2⟩ := not_or.mp (show ¬(X ∈ A ∨ X ∈ B) from hbad)
      obtain ⟨hz,hw⟩ := hx h1
      obtain ⟨h0,hp,hm,hl⟩ := hw h2
      exact hno ⟨X,hbad,hz,fun j hj => BlocksAt.local_tests (hl j hj) h0 hp hm hs⟩
    rw [probReal_univ] at hfull
    exact hprob.not_ge (hfull.trans (measureReal_union_le A B))
  obtain ⟨Y,_,hy,ht⟩ := hex
  have hcenter (j) (hj : windowAt c M n j) : |D.center j| ≤ U+13*e := by
    have hl := D.bound he' (ht j hj)
    rw [abs_sub_comm] at hl
    linarith [abs_sub_abs_le_abs_sub (D.center j) (gap j Y),hy j hj]
  let a := 2*n*H n+U+13*e
  let b := 2*U+13*e
  have h1 : 0 ≤ a := by unfold a H; positivity
  have h2 : 0 ≤ b := by unfold b; positivity
  have i0 := integrable_const (μ:=iid n) e
  have ia := ((integrable_const (μ:=iid n) (1:ℝ)).indicator ha).const_mul a
  have ib := ((integrable_const (μ:=iid n) (1:ℝ)).indicator hb).const_mul b
  refine ⟨D,_,(i0.add ia).add ib,?_,?_⟩
  · rw [integral_add' (i0.add ia) ib,integral_add' i0 ia,integral_const,probReal_univ,
      one_smul,integral_const_mul,integral_const_mul,← Pi.one_def,
      integral_indicator_one ha,integral_indicator_one hb]
    exact hcost
  filter_upwards [hX,linearLaw_pi_interior n] with X hx hi
  simp only [Pi.add_apply,← Pi.one_def]
  have hA : 0 ≤ a*A.indicator (1 : Sample n → ℝ) X := by
    by_cases h' : X ∈ A <;> simp [h',h1]
  have hB : 0 ≤ b*B.indicator (1 : Sample n → ℝ) X := by
    by_cases h' : X ∈ B <;> simp [h',h2]
  refine ⟨by linarith,?_⟩
  intro j hj
  have hc := hcenter j hj
  by_cases h' : X ∈ A
  · right
    have hg : |gap j X| ≤ 2*n*H n := by
      unfold gap
      refine (abs_add_le _ _).trans ?_
      have hp : 0 ≤ loss (fitAt n j) X := (fitAt n j X).bins.kl_pos _
      rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hp)]
      linarith [train_bound j (fun i => Ioo_subset_Ioc_self (hi i)),
        mul_le_mul_of_nonneg_left (loss_ceiling j X) (Nat.cast_nonneg (α:=ℝ) n)]
    rw [indicator_of_mem h',Pi.one_apply,mul_one]
    unfold a
    linarith
  obtain ⟨hz,hw⟩ := hx h'
  rw [indicator_of_notMem h',mul_zero,add_zero]
  by_cases h'' : X ∈ B
  · right
    rw [indicator_of_mem h'',Pi.one_apply,mul_one]
    unfold b
    linarith [hz j hj]
  rw [indicator_of_notMem h'',mul_zero,add_zero]
  obtain ⟨h0,hp,hminus,hl⟩ := hw h''
  exact Or.inl (BlocksAt.local_tests (hl j hj) h0 hp hminus hs)

theorem random_of_prices (hc : 0 < c) (hM : 0 < M) (h : PriceEvents c M) :
    Tendsto (fun m : ℕ => ∫ X, worst c M X ∂iid (m+1)) atTop (𝓝 0) :=
  random_of_blocks hc hM (blocks_of_prices h)

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean
