module
public import HistogramAIC.LikelihoodCellWinner
import Mathlib.Tactic

/-! Persistence of a separated winner along the short motion.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Rule
open Rate

variable {n : ℕ} {X : Sample n} {g : Rule} {L R D : ℝ} {f : ℝ → ℝ} {z : Fin n × Fin n}

private theorem mass_floor {x y : ℝ} (hn : 0 < (n:ℝ)) (hx : 0 ≤ x)
    (hw : 1/(n:ℝ) ≤ y-x) : 1/2 ≤ mass n x y := by
  have hp : x ≤ y := by linarith [show 0 < 1/(n:ℝ) by positivity]
  have h : (y-x)/2 ≤ cdf y-cdf x := by unfold cdf; nlinarith
  unfold mass
  linarith [(div_le_iff₀ hn).mp hw,mul_le_mul_of_nonneg_left h hn.le]

private theorem cdf_change {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hd : |y-x| ≤ D) : |cdf y-cdf x| ≤ 2*D := by
  rw [show cdf y-cdf x = (y-x)*((1+y+x)/2) by unfold cdf; ring,abs_mul]
  have h : |(1+y+x)/2| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1,hy.1],by linarith [hx.2,hy.2]⟩
  exact (mul_le_mul hd h (abs_nonneg _) ((abs_nonneg _).trans hd)).trans_eq (mul_comm _ _)

private theorem dev_change {a b k P : ℝ} (ha : 1/2 ≤ a) (hb : 1/2 ≤ b)
    (hk : 0 < k) (hu : k ≤ P) :
    |dev k a-dev k b| ≤ (2*P+1)*|a-b| := by
  have h := log_lip hb ha
  rw [abs_sub_comm b] at h
  have hlog : |log b-log a| ≤ 2*|a-b| :=
    abs_le.mpr ⟨by linarith [log_lip ha hb],h⟩
  rw [dev,dev,log_div hk.ne' (by linarith),log_div hk.ne' (by linarith),
    show k*(log k-log a)+a-k-(k*(log k-log b)+b-k) = k*(log b-log a)+(a-b) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos hk]
  linarith [mul_le_mul hu hlog (abs_nonneg _) (hk.le.trans hu)]

theorem score_change (h : g.eligible X L R z) (hl : 0 ≤ L) (hr : R ≤ 1)
    (hm : StrictMono f) (ha : f L = L) (hb : f R = R)
    (hw : 1/(n:ℝ) ≤ f (X z.2)-f (X z.1))
    (move : ∀ x ∈ Icc L R, |f x-x| ≤ D/n) :
    |score (f ∘ X) z-score X z| ≤ 4*(2*g.cap+1)*D := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast z.1.pos
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  have sub (x) (hx : x ∈ Icc L R) : f x ∈ Icc (0:ℝ) 1 := by
    have a := hm.monotone hx.1
    have b := hm.monotone hx.2
    exact ⟨by linarith,by linarith⟩
  have dc (x) (hx : x ∈ Icc L R) := cdf_change
    ⟨hl.trans hx.1,hx.2.trans hr⟩ (sub x hx) (move x hx)
  have hx : X z.1 ∈ Icc L R := ⟨h1.le,h3.le.trans h2.le⟩
  have hy : X z.2 ∈ Icc L R := ⟨h1.le.trans h3.le,h2.le⟩
  have dx := abs_le.mp (dc _ hx)
  have dy := abs_le.mp (dc _ hy)
  have hd : |mass n (f (X z.1)) (f (X z.2))-mass n (X z.1) (X z.2)| ≤ 4*D := by
    unfold mass
    rw [← mul_sub,abs_mul,abs_of_pos hn,mul_comm,← le_div_iff₀ hn]
    rw [show 4*D/(n:ℝ) = 4*(D/n) by ring]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have e : Bin X (X z.1) (X z.2) := ⟨h4,z.2,h3,le_rfl⟩
  simp only [score,excess,Function.comp_apply,count_eq hm]
  refine (dev_change (mass_floor hn (sub _ hx).1 hw) (mass_floor hn (hl.trans h1.le) h4)
    (by exact_mod_cast (show 0 < binCount X (X z.1) (X z.2) from e.count))
    ((Nat.cast_le.mpr h5).trans g.bounds)).trans ?_
  linarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ 2*g.cap+1 by linarith [g.large])]

/-- Tests made before either signed motion. The score above threshold has
a buffer as well as the gap from every other candidate. -/
structure Initial (g : Rule) (X : Sample n) (L R : ℝ) (z : Fin n × Fin n) : Prop where
  count : binCount X L R ≤ g.limit
  pair : g.eligible X L R z
  gap : ∀ u, u ≠ z → g.eligible X L R u → 4*(n*g.δ) ≤ score X z-score X u
  edges : ∀ i, X i ∈ Icc L R → 4*g.δ ≤ min (X i-L) (R-X i)
  high : g.threshold + n*g.δ ≤ score X z
  left : 7*g.cap ≤ n*(X z.1-L)
  right : 7*g.cap ≤ n*(R-X z.2)
  short : n*(X z.2-X z.1) ≤ g.cap/4
  widths : ∀ a b, L < X a → X a < X b → X b < R →
    4*g.δ ≤ |X b-X a-1/(n:ℝ)|

theorem Initial.persist (h : g.Initial X L R z)
    (hl : 0 ≤ L) (hr : R ≤ 1) (hm : StrictMono f) (ha : f L = L) (hb : f R = R)
    (move : ∀ x ∈ Icc L R, |f x-x| ≤ D/n)
    (small : 4*(2*g.cap+1)*D ≤ n*g.δ) (hd : n*g.δ ≤ 1) :
    g.Isolated (f ∘ X) L R z := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast z.1.pos
  have le (x : ℝ) : L ≤ f x ↔ L ≤ x := by simpa only [ha] using hm.le_iff_le (a:=L) (b:=x)
  have ge (x : ℝ) : f x ≤ R ↔ x ≤ R := by simpa only [hb] using hm.le_iff_le (a:=x) (b:=R)
  have lt (x : ℝ) : L < f x ↔ L < x := by simpa only [ha] using hm.lt_iff_lt (a:=L) (b:=x)
  have gt (x : ℝ) : f x < R ↔ x < R := by simpa only [hb] using hm.lt_iff_lt (a:=x) (b:=R)
  have hD : 12*D ≤ n*g.δ := by
    by_cases hh : 0 ≤ D
    · linarith [mul_le_mul_of_nonneg_right g.large hh]
    linarith [mul_pos hn g.pos]
  have bound (x) (hx : x ∈ Icc L R) : |f x-x| ≤ g.δ := by
    have hh := (le_div_iff₀ hn).mp (move x hx)
    apply le_of_mul_le_mul_right _ hn
    linarith [mul_pos hn g.pos]
  have dist (a b) (a1 : L < X a) (a2 : X a < X b) (a3 : X b < R) :
      2*g.δ ≤ |f (X b)-f (X a)-1/(n:ℝ)| ∧
      (1/(n:ℝ) ≤ f (X b)-f (X a) ↔ 1/(n:ℝ) ≤ X b-X a) := by
    obtain ⟨ax,ay⟩ := abs_le.mp (bound (X a) ⟨a1.le,a2.le.trans a3.le⟩)
    obtain ⟨bx,by'⟩ := abs_le.mp (bound (X b) ⟨a1.le.trans a2.le,a3.le⟩)
    have ht := h.widths a b a1 a2 a3
    have hp := g.pos
    rcases le_abs.mp ht with h'|h'
    · exact ⟨by linarith [le_abs_self (f (X b)-f (X a)-1/(n:ℝ))],
        iff_of_true (by linarith) (by linarith)⟩
    exact ⟨by linarith [neg_le_abs (f (X b)-f (X a)-1/(n:ℝ))],
      iff_of_false (by linarith) (by linarith)⟩
  have iff_pair (u) : g.eligible (f ∘ X) L R u ↔ g.eligible X L R u := by
    simp only [eligible,Function.comp_apply,lt,gt,hm.lt_iff_lt,count_eq hm]
    apply and_congr_right; intro h1
    apply and_congr_right; intro h2
    apply and_congr_right; intro h3
    exact and_congr (dist _ _ h1 h3 h2).2 Iff.rfl
  have score_bound (u) (hu : g.eligible X L R u) :
      |score (f ∘ X) u-score X u| ≤ n*g.δ :=
    (score_change hu hl hr hm ha hb ((iff_pair u).mpr hu).2.2.2.1 move).trans small
  obtain ⟨sz,_⟩ := abs_le.mp (score_bound z h.pair)
  obtain ⟨a,b,c,_⟩ := h.pair
  have dx := (le_div_iff₀ hn).mp (move (X z.1) ⟨a.le,c.le.trans b.le⟩)
  have dy := (le_div_iff₀ hn).mp (move (X z.2) ⟨a.le.trans c.le,b.le⟩)
  have px := mul_le_mul_of_nonneg_right (neg_le_abs (f (X z.1)-X z.1)) hn.le
  have py := mul_le_mul_of_nonneg_right (le_abs_self (f (X z.2)-X z.2)) hn.le
  refine ⟨⟨?_,(iff_pair z).mpr h.pair,?_,?_,by linarith [h.high],?_,?_,?_⟩,?_⟩
  · simpa only [ha,hb,count_eq hm] using
      (show binCount (f ∘ X) (f L) (f R) ≤ g.limit by rw [count_eq hm]; exact h.count)
  · intro u hu he
    linarith [h.gap u hu ((iff_pair u).mp he),(abs_le.mp (score_bound u ((iff_pair u).mp he))).2]
  · intro i hi
    have hi' : X i ∈ Icc L R := ⟨(le _).mp hi.1,(ge _).mp hi.2⟩
    obtain ⟨u,v⟩ := abs_le.mp (bound _ hi')
    obtain ⟨w,y⟩ := le_min_iff.mp (h.edges i hi')
    simp only [Function.comp_apply]
    exact le_min (by linarith [g.pos]) (by linarith [g.pos])
  · simp only [Function.comp_apply]; linarith [h.left,g.large]
  · simp only [Function.comp_apply]; linarith [h.right,g.large]
  · simp only [Function.comp_apply]; linarith [h.short,g.large]
  exact fun i j hi hij hj => (dist i j ((lt _).mp hi) (hm.lt_iff_lt.mp hij) ((gt _).mp hj)).1

variable {m : ℕ} {A B : Fin m → ℝ} {φ : Map} {l r τ t : ℝ} {i : Fin m}

theorem Initial.error (h : g.Initial X (A i) (B i) z)
    (hd : n*g.δ ≤ 1) (small : 4*(2*g.cap+1)*(τ*radius g.cap) ≤ n*g.δ)
    (hl : 0 ≤ l) (hr : r ≤ 1)
    (inside : ∀ j, l ≤ A j ∧ B j ≤ r)
    (sep : ∀ j k, j ≠ k → Disjoint (Ioo (A j) (B j)) (Ioo (A k) (B k)))
    (ht : t ∈ Icc (-τ) τ) (hz : ∀ x, φ 0 x = x)
    (hm : ∀ u ∈ Icc (-τ) τ, StrictMono (φ u))
    (der : ∀ u ∈ Icc (-τ) τ, ∀ x ∈ Icc l r,
      HasDerivAt (fun s => φ s x) (g.field X l r A B φ u x) u) :
    |Variation.slope X φ (g.field X l r A B φ) (X z.1) (X z.2) t - binGap X (X z.1) (X z.2)| ≤
      3*g.cap^2*(1+log (2*g.cap))/n + 6*g.cap^2/n + 16*g.cap^2*log (2*g.cap)*τ := by
  have hcell : A i < B i := h.pair.1.trans (h.pair.2.2.1.trans h.pair.2.1)
  have hlr := (inside i).1.trans (hcell.le.trans (inside i).2)
  have edge (j) : (A i ≤ A j ∨ B j ≤ A i) ∧ (B i ≤ A j ∨ B j ≤ B i) := by
    by_cases he : i = j
    · subst j; exact ⟨.inl le_rfl,.inr le_rfl⟩
    have hdis := Ioo_disjoint_Ioo.mp (sep i j he)
    rcases min_le_iff.mp hdis with hu|hu <;> rcases le_max_iff.mp hu with hu|hu <;>
      constructor <;> first | exact Or.inl (by linarith) | exact Or.inr (by linarith) | grind
  apply Rule.error g hd hl hr hlr inside (fun j hj => sep i j hj.symm) ht hz hm der
  intro u hu
  have ha := fixed (c:=g.candidates X A B φ) g.pos hu (fun j => (edge j).1)
    (hz (A i)) (fun s hs => der s hs (A i) ⟨(inside i).1,hcell.le.trans (inside i).2⟩)
  have hb := fixed (c:=g.candidates X A B φ) g.pos hu (fun j => (edge j).2)
    (hz (B i)) (fun s hs => der s hs (B i) ⟨(inside i).1.trans hcell.le,(inside i).2⟩)
  refine h.persist (hl.trans (inside i).1) ((inside i).2.trans hr) (hm u hu) ha hb ?_ small hd
  intro x hx
  have h0 : (0:ℝ) ∈ Icc (-τ) τ := by constructor <;> linarith [hu.1,hu.2]
  have sub : x ∈ Icc l r := ⟨(inside i).1.trans hx.1,hx.2.trans (inside i).2⟩
  have df (w) (hw : w ∈ Icc (-τ) τ) := (der w hw x sub).hasDerivWithinAt (s:=Icc (-τ) τ)
  have bd (w) (_hw : w ∈ Icc (-τ) τ) : ‖g.field X l r A B φ w x‖ ≤ radius g.cap/n := by
    rw [Real.norm_eq_abs]
    exact cells_le (c:=g.candidates X A B φ) g.pos g.large sep
      (fun j => g.valid _ (hl.trans (inside j).1) ((inside j).2.trans hr)) x
  have hm' := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le df bd (convex_Icc _ _) h0 hu
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,hz] at hm'
  exact (hm'.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hu)
    (div_nonneg (radius_nonneg g.large) (Nat.cast_nonneg _)))).trans_eq (by ring)

open Filter

/-- The score buffer accommodates the displacement even for arbitrarily
large fixed powers of the logarithm in the length cap and inverse tolerance. -/
theorem persistence_budget (D E : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, let P := (log n)^D
      4*(2*P+1)*((1/(n:ℝ)^b)*radius P) ≤ 1/(log n)^E ∧ 1/(log n)^E ≤ 1 := by
  have grow := ((isLittleO_log_rpow_rpow_atTop ((D*3+E:ℕ):ℝ) hb).comp_tendsto
    tendsto_natCast_atTop_atTop).bound (show (0:ℝ) < 1/24 by norm_num)
  have top : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [grow,top.eventually_ge_atTop 1,eventually_gt_atTop 0] with n hg hl hn
  let P := (log n)^D
  have hp : 1 ≤ P := one_le_pow₀ hl
  have hpl : 0 < P := by linarith
  have hq : 0 < (n:ℝ)^b := by positivity
  have hh : 1 ≤ (log n)^E := one_le_pow₀ hl
  have he : 0 < (log n)^E := by linarith
  have ha : (log n)^(D*3+E) ≤ 1/24*(n:ℝ)^b := by
    simpa only [Function.comp_apply,rpow_natCast,Real.norm_of_nonneg hq.le,
      Real.norm_of_nonneg (pow_nonneg (by linarith : 0 ≤ log n) (D*3+E))] using hg
  rw [pow_add,pow_mul] at ha
  have hu : radius P ≤ 2*P^2 := by
    unfold radius
    linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity : 0 < 2*P)) hpl.le]
  have hx : 4*(2*P+1)*radius P ≤ 24*P^3 := by
    linarith [mul_le_mul (show 4*(2*P+1) ≤ 12*P by linarith) hu
      (radius_nonneg hp) (by positivity)]
  refine ⟨?_,(div_le_iff₀ he).mpr (by linarith)⟩
  change 4*(2*P+1)*((1/(n:ℝ)^b)*radius P) ≤ _
  field_simp
  change P^3*(log n)^E ≤ _ at ha
  linarith [mul_le_mul_of_nonneg_right hx he.le]

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation.Width.Rule
