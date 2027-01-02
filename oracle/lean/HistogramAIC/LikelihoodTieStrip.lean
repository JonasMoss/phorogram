module
public import HistogramAIC.LikelihoodWidthTest
import Mathlib.Tactic

/-! Competing score bands for the short motion.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter
open scoped Topology NNReal
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short


open Rate PoissonGrid MeasureTheory Broad

open Rate.Insert


variable {n E D C P K : ℕ} {u M s : ℝ} {i j k : Fin n}

namespace Tie

variable {a b x y r B t v : ℝ}

theorem support (hr : 0 < r) (hx : 0 < x) (hy : 0 < y) :
    (y-x)*(1-r/x) ≤ dev r y-dev r x := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hr.le
  rw [log_div hy.ne' hx.ne'] at h
  unfold dev
  rw [log_div hr.ne' hy.ne',log_div hr.ne' hx.ne']
  have he : (y-x)*(1-r/x) = y-x-r*(y/x-1) := by field_simp
  rw [he]
  linarith

theorem slope (hr : 0 < r) (hx : 0 < x) (hrB : r ≤ B) (hxB : x ≤ B)
    (high : 1 ≤ dev r x) : 1 ≤ B * |1-r/x| := by
  have h := support hr hx hr
  rw [show dev r r = 0 by simp [dev,hr.ne']] at h
  have ha : |x-r| ≤ B := abs_le.mpr ⟨by linarith,by linarith⟩
  calc
    _ ≤ (x-r)*(1-r/x) := by linarith
    _ ≤ |(x-r)*(1-r/x)| := le_abs_self _
    _ ≤ _ := by rw [abs_mul]; gcongr

def Side (c : Bool) (r x : ℝ) : Prop := if c then r ≤ x else x ≤ r

private theorem one_way (hr : 0 < r) (hx : 0 < x) (hy : 0 < y)
    (hrB : r ≤ B) (hxB : x ≤ B) (high : 1 ≤ dev r x)
    (ho : r ≤ x ∧ x ≤ y ∨ y ≤ x ∧ x ≤ r) :
    |x-y| ≤ B*(dev r y-dev r x) := by
  have hb := hr.trans_le hrB
  have he : |x-y| * |1-r/x| = (y-x)*(1-r/x) := by
    rcases ho with ⟨h,h'⟩|⟨h',h⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr h'),abs_of_nonneg
        (sub_nonneg.mpr ((div_le_one hx).mpr h))]
      ring
    rw [abs_of_nonneg (sub_nonneg.mpr h'),abs_of_nonpos
      (sub_nonpos.mpr ((one_le_div hx).mpr h))]
    ring
  calc
    _ ≤ |x-y| *(B*|1-r/x|) := le_mul_of_one_le_right (abs_nonneg _) (slope hr hx hrB hxB high)
    _ = B*((y-x)*(1-r/x)) := by rw [mul_left_comm,he]
    _ ≤ _ := mul_le_mul_of_nonneg_left (support hr hx hy) hb.le

def Band (c : Bool) (r B t v x : ℝ) :=
  0 < x ∧ x ≤ B ∧ Side c r x ∧ 1 ≤ dev r x ∧ |dev r x-t| < v

theorem band_length {c : Bool} (hr : 0 < r) (hrB : r ≤ B)
    (hx : Band c r B t v x) (hy : Band c r B t v y) : |x-y| < B*(2*v) := by
  obtain ⟨px,bx,sx,hx,lx⟩ := hx
  obtain ⟨py,by',sy,hy,ly⟩ := hy
  have h := abs_lt.mp lx
  have g := abs_lt.mp ly
  have hb := hr.trans_le hrB
  by_cases ho : r ≤ x ∧ x ≤ y ∨ y ≤ x ∧ x ≤ r
  · exact (one_way hr px py hrB bx hx ho).trans_lt (mul_lt_mul_of_pos_left (by linarith) hb)
  rw [abs_sub_comm]
  have ho' : r ≤ y ∧ y ≤ x ∨ x ≤ y ∧ y ≤ r := by
    cases c <;> simp [Side] at sx sy <;> grind
  exact (one_way hr py px hrB by' hy ho').trans_lt (mul_lt_mul_of_pos_left (by linarith) hb)



def spanMass (n : ℕ) (o : Bool) (a x : ℝ) :=
  if o then Rate.mass n a x else Rate.mass n x a

theorem distance (n : ℕ) (o : Bool) (a : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (n:ℝ)*|x-y| ≤ 2*|spanMass n o a x - spanMass n o a y| := by
  have he : |spanMass n o a x - spanMass n o a y| = n*|cdf x-cdf y| := by
    rw [← show |(n:ℝ)*(cdf x-cdf y)| = n*|cdf x-cdf y| by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]]
    cases o
    · rw [abs_sub_comm]
      congr 1
      simp only [spanMass,Bool.false_eq_true,↓reduceIte,Rate.mass]
      ring
    congr 1
    simp only [spanMass,↓reduceIte,Rate.mass]
    ring
  rw [he,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have := neg_le_abs (cdf x-cdf y)
    unfold cdf at *
    nlinarith
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  have := le_abs_self (cdf x-cdf y)
  unfold cdf at *
  nlinarith

def sectionSet (n : ℕ) (o c : Bool) (a r B t v : ℝ) :=
  {x | x ∈ Ioo (0:ℝ) 1 ∧ Band c r B t v (spanMass n o a x)}

theorem section_bound (hn : 0 < (n:ℝ)) (o c : Bool) (a t : ℝ)
    (hr : 0 < r) (hrB : r ≤ B) (hv : 0 ≤ v) :
    linearLaw.real (sectionSet n o c a r B t v) ≤ 4*(4*B*v/n) := by
  have hb := hr.trans_le hrB
  rcases (sectionSet n o c a r B t v).eq_empty_or_nonempty with he|⟨x,hx⟩
  · rw [he,measureReal_empty]
    positivity
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (strip_bound x (by positivity))
  intro y hy
  have h := (distance n o a hy.1.1.le hx.1.1.le).trans_lt
    (mul_lt_mul_of_pos_left (band_length hr hrB hy.2 hx.2) (by norm_num : (0:ℝ) < 2))
  have hd : |y-x| < 4*B*v/n := (lt_div_iff₀ hn).mpr (by linarith)
  obtain ⟨hl,hu⟩ := abs_lt.mp hd
  exact ⟨max_lt hy.1.1 (by linarith),le_min hy.1.2.le (by linarith)⟩



theorem section_meas {α : Type} [MeasurableSpace α] {f g h : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (n : ℕ) (o c : Bool) (r B v : ℝ) :
    MeasurableSet {z | f z ∈ sectionSet n o c (g z) r B (h z) v} := by
  have hm : Measurable (fun z => spanMass n o (g z) (f z)) := by
    cases o <;> simp [spanMass,Rate.mass,cdf] <;> fun_prop
  have hd : Measurable (fun z => dev r (spanMass n o (g z) (f z))) := by
    unfold dev
    fun_prop
  have hs : MeasurableSet {z | Side c r (spanMass n o (g z) (f z))} := by
    cases c
    · exact measurableSet_le hm measurable_const
    exact measurableSet_le measurable_const hm
  simp only [sectionSet,Band,ofPred_and]
  exact (measurableSet_Ioo.preimage hf).inter ((measurableSet_lt measurable_const hm).inter
    ((measurableSet_le hm measurable_const).inter (hs.inter
    ((measurableSet_le measurable_const hd).inter
      (measurableSet_lt (continuous_abs.measurable.comp (hd.sub hh)) measurable_const)))))

variable {l : Fin n} {o c : Bool}

def target (i j : Fin n) (b : ℝ) (X : Sample n) := dev b (Rate.mass n (X i) (X j))

def geometry (i j l k : Fin n) (M u B v b r : ℝ) (o c : Bool) :=
  neighborhood i j l u M ∩ {X | X k ∈ sectionSet n o c (X l) r B (target i j b X) v}

theorem geometry_meas (i j l k : Fin n) :
    MeasurableSet (geometry i j l k M u B v b r o c) := by
  apply (neighborhood_meas _ _ _ _ _).inter
  have ht : Measurable (target i j b) := by unfold target dev Rate.mass cdf; fun_prop
  exact section_meas (measurable_pi_apply k) (measurable_pi_apply l) ht _ _ _ _ _ _

theorem geometry_bound (hk : k ∉ ({i,j,l} : Finset (Fin n)))
    (hr : 0 < r) (hrB : r ≤ B) (hv : 0 ≤ v) :
    (iid n).real (geometry i j l k M u B v b r o c) ≤
      (iid n).real (neighborhood i j l u M) * (4*(4*B*v/n)) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast k.pos
  have hb := hr.trans_le hrB
  apply slice (S:={i,j,l}) (geometry_meas _ _ _ _) (neighborhood_meas _ _ _ _ _) (by positivity)
  · intro X Y h
    simpa [neighborhood,near,Insert.window,mix] using h.1
  intro X _
  have eval : MeasurePreserving (Function.eval k) (iid n) linearLaw := measurePreserving_eval _ _
  have h := section_bound hn o c (X l) (target i j b X) hr hrB hv
  have he : MeasurableSet (sectionSet n o c (X l) r B (target i j b X) v) :=
    section_meas measurable_id measurable_const measurable_const _ _ _ _ _ _
  rw [← eval.measureReal_preimage he.nullMeasurableSet] at h
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) h
  intro Y hY
  change Y k ∈ sectionSet n o c (X l) r B (target i j b X) v
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  simpa [target,mix,hk.1,hk.2.1,hk.2.2] using hY.2



abbrev Cases (K : ℕ) := Fin K × Fin K × Bool × Bool

def candidate (i j : Fin n) (K : ℕ) (M s u B v : ℝ) (p : Cases K) (l k : Fin n) :=
  {_X : Sample n | k ∉ ({i,j,l} : Finset (Fin n))} ∩
    geometry i j l k M u B v (p.1.val+1) (p.2.1.val+1) p.2.2.1 p.2.2.2 ∩
      witness i j univ K M s

def event (i j : Fin n) (K : ℕ) (M s u B v : ℝ) :=
  ⋃ p, ⋃ l, ⋃ k, candidate i j K M s u B v p l k

theorem candidate_meas (i j l k : Fin n) (p : Cases K) :
    MeasurableSet (candidate i j K M s u B v p l k) :=
  ((MeasurableSet.const _).inter (geometry_meas _ _ _ _)).inter
    (witness_meas _ _ MeasurableSet.univ)

theorem event_meas (i j : Fin n) : MeasurableSet (event i j K M s u B v) :=
  MeasurableSet.iUnion fun p => MeasurableSet.iUnion fun l =>
    MeasurableSet.iUnion fun k => candidate_meas i j l k p

theorem event_bound (i j : Fin n) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hM : 1 ≤ M) (hK : (K:ℝ) ≤ M) (hB : M ≤ B) (s : ℝ) :
    (iid n).real (event i j K M s u B v) ≤
      (K*(K*(2*2)):ℝ) * ((n*(4*u)+2) * (n * (2*(2*M/n) * (4*(4*B*v/n)) *
        Insert.cost K 4 M s))) := by
  have hb : 0 < B := by linarith
  rw [show (K*(K*(2*2)):ℝ) = Fintype.card (Cases K) by norm_num [Cases],
    ← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  apply (measureReal_iUnion_fintype_le _).trans
  apply Finset.sum_le_sum
  intro p _
  apply others_bound (i:=i) (j:=j) hu (by positivity) hM hK
    (fun l k => candidate_meas i j l k p)
  · intro l k X hX
    exact ⟨ne_of_apply_ne X hX.2.1.2.2.1.ne,hX.1.1,hX.2.2⟩
  intro l k hk
  have hr : (p.2.1.val:ℝ)+1 ≤ K := by exact_mod_cast p.2.1.isLt
  refine ⟨_,geometry_meas i j l k,?_,geometry_bound (b:=p.1.val+1)
    (o:=p.2.2.1) (c:=p.2.2.2) hk (by positivity) (hr.trans (hK.trans hB)) hv⟩
  intro X Y h
  simpa [geometry,neighborhood,near,Insert.window,target,mix] using h.1.2



theorem scheduled_bound (i j : Fin n) {U V : ℝ} (hV : 0 < V)
    (hM : 1 ≤ M) (hK : (K:ℝ) ≤ M) (hU : M ≤ U) (s : ℝ) :
    (iid n).real (event i j K M s (2*U/n) (4*U) (4/V)) ≤
      655360 * U^2 * M^8 * exp (-s) / (V*n) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast i.pos
  have hu : 0 < U := by linarith
  have hm : 0 < M := by linarith
  apply (event_bound i j (by positivity) (by positivity) hM hK (by linarith) s).trans
  have he : (n:ℝ)*(4*(2*U/n))+2 ≤ 10*U := by
    rw [show (n:ℝ)*(4*(2*U/n)) = 8*U by field_simp; ring]
    linarith
  unfold Insert.cost
  calc
    _ ≤ (M*(M*(2*2))) * (10*U * (n * (2*(2*M/n) * (4*(4*(4*U)*(4/V)/n)) *
        (M*(2*M)^4*exp (-s))))) := by
      gcongr (?_ * (?_ * _)) * (?_ * (_ * (_ * (?_ * _ * _))))
    _ = _ := by field_simp; ring

def scheduled (n E D C P : ℕ) (p : Fin n × Fin n) :=
  event p.1 p.2 ⌊size n (D+2)⌋₊ (size n (D+2)) (price n C)
    (2*size n E/n) (4*size n E) (4/size n P)

def count (n E D C P : ℕ) := Insert.total (scheduled n E D C P)

end Tie

theorem Scale.tie_bound (h : Scale n E) (hE : D+2 ≤ E) {q : ℕ}
    (large : C + 2*E + 8*D + 17 + q ≤ P) (t : ℝ) :
    t * (iid n).real {X | t ≤ Tie.count n E D C P X} ≤ ∫ X, Tie.count n E D C P X ∂iid n ∧
    (∫ X, Tie.count n E D C P X ∂iid n) ≤ 655360 * scale n / size n q := by
  have hn := h.base.pos
  have hl : 1 ≤ log n := by linarith [h.base.logLarge]
  have hp (a : ℕ) : 0 < size n a := pow_pos (by linarith : 0 < log n) _
  have hs : 0 ≤ scale n := by
    have : 0 < log n := by linarith
    unfold scale root factor
    positivity
  let M := size n (D+2)
  have hm : 1 ≤ M := one_le_pow₀ hl
  have hm' : 0 < M := hp _
  have hu : M ≤ size n E := pow_le_pow_right₀ hl hE
  have he := hp E
  have hv := hp P
  have hk : (⌊M⌋₊:ℝ) ≤ M := Nat.floor_le hm'.le
  obtain ⟨a,b⟩ := total_bound (A:=Tie.scheduled n E D C P)
    (fun _ => Tie.event_meas _ _) (fun _ => Tie.scheduled_bound _ _ hv hm hk hu (price n C)) t
  refine ⟨a,b.trans ?_⟩
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  calc
    _ = 655360 * (n*exp (-price n C)) * (size n E)^2 * M^8 / size n P := by field_simp
    _ ≤ 655360 * (scale n * log n * size n C) * (size n E)^2 * M^8 / size n P := by
      gcongr 655360 * ?_ * (size n E)^2 * M^8 / size n P
      exact h.price_bound C
    _ ≤ _ := by
      rw [div_le_div_iff₀ hv (hp q)]
      have ht := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hl large)
        (show 0 ≤ 655360*scale n by positivity)
      unfold M size
      convert ht using 1
      rw [show C+2*E+8*D+17+q = 1+C+E*2+(D+2)*8+q by omega]
      simp only [pow_add,pow_mul,pow_one]
      ring

theorem Scale.tie_tail (h : Scale n E) (hE : D+2 ≤ E) (large : C + 2*E + 8*D + 25 ≤ P) :
    (iid n).real {X | scale n / size n 4 ≤ Tie.count n E D C P X} ≤ 655360 / size n 4 := by
  have hl : 0 < log n := by linarith [h.base.logLarge]
  have hn := h.base.pos
  have hs : 0 < scale n := by unfold scale root factor; positivity
  have hp : 0 < size n 4 := pow_pos hl _
  obtain ⟨a,b⟩ := h.tie_bound hE (P:=P) (C:=C) (D:=D) (q:=8) (by omega) (scale n / size n 4)
  apply le_of_mul_le_mul_left _ (div_pos hs hp)
  apply (a.trans b).trans_eq
  rw [show size n 8 = size n 4 * size n 4 by exact pow_add (log n) 4 4]
  ring



variable {X : Sample n} {l : Fin n} {B v : ℝ}

theorem Tie.mem_event {o : Bool} {m : ℕ}
    (hw : X ∈ witness i j univ K M s) (hx : Regular X)
    (hk : k ∉ ({i,j,l} : Finset (Fin n))) (hl : X l ∈ strip (X i) u)
    (hm : 1 ≤ m) (hmK : m ≤ K)
    (pos : 0 < spanMass n o (X l) (X k)) (cap : spanMass n o (X l) (X k) ≤ B)
    (high : 1 ≤ dev m (spanMass n o (X l) (X k)))
    (tie : |dev m (spanMass n o (X l) (X k)) - excess X (X i) (X j)| < v) :
    X ∈ event i j K M s u B v := by
  obtain ⟨_,_,_,_,_,h₁,h₂,_⟩ := hw.2
  let d := binCount X (X i) (X j)
  let a : Fin K := ⟨d-1,by unfold d; omega⟩
  let b : Fin K := ⟨m-1,by omega⟩
  have ha : (a.val:ℝ)+1 = d := by exact_mod_cast (Nat.sub_add_cancel h₁)
  have hb : (b.val:ℝ)+1 = m := by exact_mod_cast (Nat.sub_add_cancel hm)
  obtain ⟨c,hc⟩ : ∃ c, Side c m (spanMass n o (X l) (X k)) := by
    rcases le_total (m:ℝ) (spanMass n o (X l) (X k)) with h|h
    · exact ⟨true,h⟩
    exact ⟨false,h⟩
  refine mem_iUnion.mpr ⟨(a,b,o,c),mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨k,
    ⟨hk,⟨hw.1,mem_univ _,hl⟩,hx.inside k,?_⟩,hw⟩⟩⟩
  change Band c (b.val+1) B (target i j (a.val+1) X) v (spanMass n o (X l) (X k))
  rw [ha,hb]
  exact ⟨pos,cap,hc,high,tie⟩

variable {a : Fin (Pair.joins n+1)} {b : Fin (pieces n E)}

theorem Scale.tie_test [NeZero n] (h : Scale n E) (hD : 1 ≤ D)
    (hx : Regular X) (w : Window X (start a) (stop a) (scanLevel n))
    (e : Bin X (X i) (X j)) (tiny : Rate.mass n (X i) (X j) ≤ size n D)
    (high : price n C ≤ excess X (X i) (X j))
    (left : lower E a b ≤ X i) (right : X j ≤ upper E a b)
    (level : 1 + 4/size n P ≤ price n C)
    (safe : X ∉ Tie.scheduled n E D C P (i,j)) (z : Fin n × Fin n) (hz : z ≠ (i,j))
    (active : (rule h D P (price n C)).eligible X (lower E a b) (upper E a b) z) :
    4/size n P ≤ |Rule.score X z - Rule.score X (i,j)| := by
  obtain ⟨ha,hb⟩ := (layout a).inside b
  have hc := (h.small_pair hD w (ha.trans left) (right.trans hb) e tiny).1
  have hw := mem_witness hx (mem_univ (X i)) e (tiny.trans
    (show size n D ≤ size n (D+2) from pow_le_pow_right₀
      (by linarith [h.base.logLarge] : 1 ≤ log n) (by omega))) hc high
  have hi : X i ∈ Icc (lower E a b) (upper E a b) := ⟨left,e.lt.le.trans right⟩
  obtain ⟨l,k⟩ := z
  obtain ⟨hl,hk,hlt,hwidth,hcount⟩ := active
  simp only at hl hk hlt hwidth hcount
  have hn := h.base.pos
  have pos : 0 < Rate.mass n (X l) (X k) := by
    linarith [Rule.mass_floor hn (hx.inside l).1.le hwidth]
  have cap : Rate.mass n (X l) (X k) ≤ 4*size n E := by
    have hu : cdf (X k)-cdf (X l) ≤ 2*(upper E a b-lower E a b) := by
      unfold cdf
      nlinarith [(hx.inside l).1,(hx.inside k).2]
    rw [length] at hu
    unfold Rate.mass
    linarith [mul_le_mul_of_nonneg_left hu hn.le,h.step_bounds.2,h.size_pos]
  have hm : 1 ≤ binCount X (X l) (X k) :=
    Bin.count ⟨hwidth,⟨k,hlt,le_rfl⟩⟩
  by_contra! hbad
  change |excess X (X l) (X k)-excess X (X i) (X j)| < _ at hbad
  have hh : 1 ≤ excess X (X l) (X k) := by linarith [(abs_lt.mp hbad).1]
  apply safe
  by_cases hki : k ∈ ({i,j} : Finset (Fin n))
  · refine Tie.mem_event (o:=false) (k:=l) (l:=k) hw hx ?_
      (h.same_cell hx ⟨(hl.trans hlt).le,hk.le⟩ hi) hm hcount pos cap hh hbad
    simp only [Finset.mem_insert,Finset.mem_singleton] at hki ⊢
    have := e.lt
    grind
  refine Tie.mem_event (o:=true) (k:=k) (l:=l) hw hx ?_
    (h.same_cell hx ⟨hl.le,(hlt.trans hk).le⟩ hi) hm hcount pos cap hh hbad
  simp only [Finset.mem_insert,Finset.mem_singleton] at hki ⊢
  grind

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Short
