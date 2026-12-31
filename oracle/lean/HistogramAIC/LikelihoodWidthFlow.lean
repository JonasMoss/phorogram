module
public import HistogramAIC.LikelihoodMovedBound
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic

/-! Width barriers for the spacing and cell velocity rules.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real Filter Asymptotics
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation

namespace Width

variable {n : ℕ} {X : Sample n} {l r τ δ w t : ℝ} {φ v : Map}

private def clip (w δ x : ℝ) := max (w-δ) (min w x)

private theorem clip_deriv {f : ℝ → ℝ} {d : ℝ}
    (hd : 0 < δ) (df : HasDerivAt f d t) (freeze : |f t-w| ≤ δ → d = 0) :
    HasDerivAt (fun u => clip w δ (f u)) 0 t := by
  by_cases h : |f t-w| ≤ δ
  · rw [freeze h] at df
    rw [hasDerivAt_iff_isLittleO] at df ⊢
    simp only [smul_zero,sub_zero] at df ⊢
    refine IsBigO.trans_isLittleO (IsBigO.of_bound' ?_) df
    filter_upwards with x
    rw [Real.norm_eq_abs,Real.norm_eq_abs]
    unfold clip
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_
      ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ le_rfl))) <;> simp
  rw [abs_le,not_and_or] at h
  rcases h with h|h
  · apply (hasDerivAt_const t (w-δ)).congr_of_eventuallyEq
    filter_upwards [df.continuousAt.eventually (gt_mem_nhds (by linarith : f t < w-δ))] with u hu
    exact max_eq_left ((min_le_right _ _).trans (le_of_lt hu))
  apply (hasDerivAt_const t (max (w-δ) w)).congr_of_eventuallyEq
  filter_upwards [df.continuousAt.eventually (lt_mem_nhds (by linarith : w < f t))] with u hu
  exact congrArg _ (min_eq_left (le_of_lt hu))

/-- The time derivative need only vanish in a closed band around the threshold. -/
theorem barrier {f d : ℝ → ℝ} (hd : 0 < δ) (ht : t ∈ Icc (-τ) τ)
    (df : ∀ u ∈ Icc (-τ) τ, HasDerivAt f (d u) u)
    (freeze : ∀ u ∈ Icc (-τ) τ, |f u-w| ≤ δ → d u = 0) :
    w ≤ f t ↔ w ≤ f 0 := by
  have h0 : (0:ℝ) ∈ Icc (-τ) τ := by constructor <;> linarith [ht.1,ht.2]
  have hc (u) (hu : u ∈ Icc (-τ) τ) :=
    (clip_deriv hd (df u hu) (freeze u hu)).hasDerivWithinAt (s:=Icc (-τ) τ)
  have he := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hc
    (fun _ _ => le_refl ‖(0:ℝ)‖) (convex_Icc _ _) h0 ht
  rw [norm_zero,zero_mul,Real.norm_eq_abs,abs_nonpos_iff,sub_eq_zero] at he
  have test (x : ℝ) : w ≤ clip w δ x ↔ w ≤ x := by
    simp [clip,le_max_iff,show ¬w ≤ w-δ by linarith]
  rw [← test,he,test]

def cuts (X : Sample n) (l r : ℝ) :=
  insert l (insert r ((Finset.univ.image X).filter (· ∈ Icc l r)))

theorem mem_cuts {x : ℝ} (hx : x ∈ Icc l r) (ha : allowed X l r x) :
    x ∈ cuts X l r := by
  simpa [cuts,hx.1,hx.2,allowed] using ha

theorem stable (hd : 0 < δ) (ht : t ∈ Icc (-τ) τ)
    (hz : ∀ x, φ 0 x = x)
    (der : ∀ u ∈ Icc (-τ) τ, ∀ x ∈ cuts X l r, HasDerivAt (fun s => φ s x) (v u x) u)
    (freeze : ∀ u ∈ Icc (-τ) τ, ∀ x ∈ cuts X l r, ∀ y ∈ cuts X l r, x < y →
      |φ u y-φ u x-1/(n:ℝ)| ≤ δ → v u y = v u x) :
    Stable X l r (φ t) := by
  intro x y hl hxy hr hx hy
  have a : x ∈ Icc l r := ⟨hl,hxy.le.trans hr⟩
  have b : y ∈ Icc l r := ⟨hl.trans hxy.le,hr⟩
  simpa only [hz] using barrier hd ht (fun u hu => (der u hu y (mem_cuts b hy)).fun_sub (der u hu x (mem_cuts a hx)))
    (fun u hu hf => sub_eq_zero.mpr (freeze u hu x (mem_cuts a hx) y (mem_cuts b hy) hxy hf))

def prev (X : Sample n) (l r z : ℝ) :=
  (insert l ((cuts X l r).filter (· < z))).max' (by simp)

theorem prev_ge {x z : ℝ} (hx : x ∈ cuts X l r) (h : x < z) :
    x ≤ prev X l r z :=
  Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hx,h⟩))

/-- The coefficient absorbs the group increment, denominator and block switch. -/
def broad (X : Sample n) (l r : ℝ) (weight : ℝ → ℝ) (coeff : Map) (φ : Map) : Map :=
  fun u x => ∑ z ∈ cuts X l r, if z ≤ x then
    coeff u z * weight (φ u z - φ u (prev X l r z)) else 0

theorem broad_stable [NeZero n] {weight : ℝ → ℝ} {coeff : Map}
    (hw : ∀ s, s ≤ 2/(n:ℝ) → weight s = 0)
    (ht : t ∈ Icc (-τ) τ) (hz : ∀ x, φ 0 x = x)
    (hm : ∀ u ∈ Icc (-τ) τ, StrictMono (φ u))
    (der : ∀ u ∈ Icc (-τ) τ, ∀ x ∈ cuts X l r,
      HasDerivAt (fun s => φ s x) (broad X l r weight coeff φ u x) u) :
    Stable X l r (φ t) := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  apply stable (δ:=1/(n:ℝ)) (by positivity) ht hz der
  intro u hu x hx y _ hxy h
  apply Finset.sum_congr rfl
  intro z _
  by_cases hzx : z ≤ x
  · rw [ite_eq_left hzx,ite_eq_left (hzx.trans hxy.le)]
  by_cases hzy : z ≤ y
  · have h1 := (hm u hu).monotone (prev_ge hx (lt_of_not_ge hzx))
    have h2 := (hm u hu).monotone hzy
    rw [ite_eq_right hzx,ite_eq_left hzy,hw _ (by rw [show (2:ℝ)/n = 1/n+1/n by ring]; linarith [(abs_le.mp h).2]),mul_zero]
  rw [ite_eq_right hzx,ite_eq_right hzy]

/-- Compare each pair inside the cell once, at its current distance. -/
def gate (X : Sample n) (l r a b : ℝ) (switch f : ℝ → ℝ) :=
  ∏ x ∈ cuts X l r, ∏ y ∈ cuts X l r,
    if a < f x ∧ f x < f y ∧ f y < b then switch (f y-f x) else 1

theorem gate_zero {a b x y : ℝ} {switch f : ℝ → ℝ}
    (hx : x ∈ cuts X l r) (hy : y ∈ cuts X l r)
    (ha : a < f x) (hxy : f x < f y) (hb : f y < b)
    (hs : switch (f y-f x) = 0) : gate X l r a b switch f = 0 := by
  apply Finset.prod_eq_zero hx
  apply Finset.prod_eq_zero hy
  rw [ite_eq_left ⟨ha,hxy,hb⟩,hs]

variable {m : ℕ} {L R : Fin m → ℝ} {profile : Fin m → Map} {switch : ℝ → ℝ}

/-- The profile includes the dilation, taper and all non-width switches. -/
def short (X : Sample n) (l r : ℝ) (L R : Fin m → ℝ)
    (switch : ℝ → ℝ) (profile : Fin m → Map) (φ : Map) : Map :=
  fun u x => ∑ i, gate X l r (L i) (R i) switch (φ u) * profile i u (φ u x)

theorem short_stable (hd : 0 < δ) (hs : ∀ s, |s-1/(n:ℝ)| ≤ δ → switch s = 0)
    (ht : t ∈ Icc (-τ) τ) (hz : ∀ x, φ 0 x = x)
    (hm : ∀ u ∈ Icc (-τ) τ, StrictMono (φ u))
    (inside : ∀ i u, u ∈ Icc (-τ) τ → ∀ z, profile i u z ≠ 0 →
      L i + (1/(n:ℝ)+δ) < z ∧ z + (1/(n:ℝ)+δ) < R i)
    (der : ∀ u ∈ Icc (-τ) τ, ∀ x ∈ cuts X l r,
      HasDerivAt (fun s => φ s x) (short X l r L R switch profile φ u x) u) :
    Stable X l r (φ t) := by
  apply stable hd ht hz der
  intro u hu x hx y hy hxy h
  have hlt := hm u hu hxy
  have hle := (abs_le.mp h).2
  apply Finset.sum_congr rfl
  intro i _
  by_cases hg : gate X l r (L i) (R i) switch (φ u) = 0
  · rw [hg,zero_mul,zero_mul]
  have off (z : ℝ) (hz : z ∈ Icc (φ u x) (φ u y)) : profile i u z = 0 := by
    by_contra ha
    obtain ⟨h1,h2⟩ := inside i u hu z ha
    exact hg (gate_zero hx hy (by linarith [hz.2]) hlt (by linarith [hz.1]) (hs _ h))
  rw [off _ ⟨hlt.le,le_rfl⟩,off _ ⟨le_rfl,hlt.le⟩]

def spacingWeight (n : ℕ) (s : ℝ) := smoothTransition (n*s-2)

theorem spacing_stable [NeZero n] {coeff : Map}
    (ht : t ∈ Icc (-τ) τ) (hz : ∀ x, φ 0 x = x)
    (hm : ∀ u ∈ Icc (-τ) τ, StrictMono (φ u))
    (der : ∀ u ∈ Icc (-τ) τ, ∀ x ∈ cuts X l r,
      HasDerivAt (fun s => φ s x) (broad X l r (spacingWeight n) coeff φ u x) u) :
    Stable X l r (φ t) := by
  apply broad_stable _ ht hz hm der
  intro s hs
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  exact smoothTransition.zero_of_nonpos (by linarith [(le_div_iff₀ hn).mp hs])

def pairSwitch (n : ℕ) (δ s : ℝ) := smoothTransition ((|s-1/(n:ℝ)|-δ)/δ)

theorem fully_on {a b : ℝ} {f : ℝ → ℝ} (hd : 0 < δ)
    (clear : ∀ x ∈ cuts X l r, ∀ y ∈ cuts X l r, a < f x → f x < f y → f y < b →
      2*δ ≤ |f y-f x-1/(n:ℝ)|) :
    gate X l r a b (pairSwitch n δ) f = 1 := by
  apply Finset.prod_eq_one
  intro x hx
  apply Finset.prod_eq_one
  intro y hy
  split
  · rename_i h
    apply smoothTransition.one_of_one_le
    rw [le_div_iff₀ hd]
    linarith [clear x hx y hy h.1 h.2.1 h.2.2]
  rfl

/-- A moving candidate, with the remaining score, count and length switches
combined into its amplitude. A zero amplitude also encodes no candidate. -/
structure Candidate where
  left : ℝ
  right : ℝ
  amp : ℝ

def taper (a b z : ℝ) :=
  if z ≤ b then max 0 (z-a)
  else (2*b-a-z) * smoothTransition (2*(2*b-a-z)/(b-a))

def profileAt (X : Sample n) (δ L R : ℝ) (c : Candidate) (z : ℝ) :=
  let a := c.left
  let b := c.right
  let h := 1/(n:ℝ)+δ
  c.amp * smoothTransition ((a-L-h)/h) * smoothTransition ((R-(2*b-a)-h)/h) *
    rate X a b * taper a b z

theorem interior {L R z : ℝ} {c : Candidate} (hd : 0 < δ)
    (h : profileAt X δ L R c z ≠ 0) :
    L + (1/(n:ℝ)+δ) < z ∧ z + (1/(n:ℝ)+δ) < R := by
  let w := 1/(n:ℝ)+δ
  have hw : 0 < w := by unfold w; positivity
  let a := c.left
  let b := c.right
  change c.amp * smoothTransition ((a-L-w)/w) * smoothTransition ((R-(2*b-a)-w)/w) *
    rate X a b * taper a b z ≠ 0 at h
  have ha : L+w < a := by
    by_contra! hn
    rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith : a-L-w ≤ 0) hw.le)] at h
    simp at h
  have hb : 2*b-a+w < R := by
    by_contra! hn
    rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith : R-(2*b-a)-w ≤ 0) hw.le)] at h
    simp at h
  change L+w < z ∧ z+w < R
  have hab : a < b := by
    by_contra! hn
    have he : rate X a b = 0 := by
      have h0 : binCount X a b = 0 := by simp [binCount,Ioc_eq_empty_of_le hn]
      simp [rate,h0]
    simp [he] at h
  unfold taper at h
  split at h
  · rename_i hz
    have hx : a < z := by
      by_contra! hn
      rw [max_eq_left (sub_nonpos.mpr hn)] at h
      simp at h
    constructor <;> linarith
  rename_i hz
  have hx : z < 2*b-a := by
    by_contra! hn
    rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (by linarith : 2*(2*b-a-z) ≤ 0) (sub_nonneg.mpr hab.le))] at h
    simp at h
  constructor <;> linarith

def cells (X : Sample n) (l r δ : ℝ) (L R : Fin m → ℝ)
    (c : Fin m → ℝ → Candidate) (φ : Map) :=
  short X l r L R (pairSwitch n δ)
    (fun i u => profileAt (φ u ∘ X) δ (L i) (R i) (c i u)) φ

theorem cells_stable {c : Fin m → ℝ → Candidate}
    (hd : 0 < δ) (ht : t ∈ Icc (-τ) τ) (hz : ∀ x, φ 0 x = x)
    (hm : ∀ u ∈ Icc (-τ) τ, StrictMono (φ u))
    (der : ∀ u ∈ Icc (-τ) τ, ∀ x ∈ cuts X l r,
      HasDerivAt (fun s => φ s x) (cells X l r δ L R c φ u x) u) :
    Stable X l r (φ t) := by
  refine short_stable (L:=L) (R:=R) (switch:=pairSwitch n δ)
    (profile:=fun i u => profileAt (φ u ∘ X) δ (L i) (R i) (c i u)) hd ?_ ht hz hm
    (fun _ _ _ _ => interior hd) der
  exact fun s hs => smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hd.le)

variable {i : Fin m} {c : Fin m → ℝ → Candidate} {x y : ℝ}

/-- The candidate and geometric conditions at one instant. -/
structure Active (X : Sample n) (l r δ : ℝ) (L R : Fin m → ℝ)
    (c : Fin m → ℝ → Candidate) (φ : Map) (i : Fin m) (x y t : ℝ) : Prop where
  winner : c i t = ⟨φ t x,φ t y,1⟩
  left : L i + 2*(1/(n:ℝ)+δ) ≤ φ t x
  right : 2*φ t y-φ t x + 2*(1/(n:ℝ)+δ) ≤ R i
  clear : ∀ a ∈ cuts X l r, ∀ b ∈ cuts X l r,
    L i < φ t a → φ t a < φ t b → φ t b < R i → 2*δ ≤ |φ t b-φ t a-1/(n:ℝ)|

theorem Active.velocity_eq (active : Active X l r δ L R c φ i x y t)
    (hd : 0 < δ) (hm : StrictMono (φ t))
    (sep : ∀ j, j ≠ i → Disjoint (Ioo (L i) (R i)) (Ioo (L j) (R j)))
    {z : ℝ} (hz : z ∈ Icc x y) :
    cells X l r δ L R c φ t z = velocity (φ t ∘ X) (φ t x) (φ t y) (φ t z) := by
  have hx := hm.monotone hz.1
  have hy := hm.monotone hz.2
  have hw : 0 < 1/(n:ℝ)+δ := by positivity
  have ha := active.left
  have hb := active.right
  have hzi : φ t z ∈ Ioo (L i) (R i) := ⟨by linarith,by linarith⟩
  unfold cells short
  rw [Finset.sum_eq_single i]
  · simp only [fully_on hd active.clear,one_mul,active.winner]
    have h1 := smoothTransition.one_of_one_le
      ((le_div_iff₀ hw).mpr (by linarith : 1*(1/(n:ℝ)+δ) ≤ φ t x-L i-(1/(n:ℝ)+δ)))
    have h2 := smoothTransition.one_of_one_le
      ((le_div_iff₀ hw).mpr (by linarith : 1*(1/(n:ℝ)+δ) ≤ R i-(2*φ t y-φ t x)-(1/(n:ℝ)+δ)))
    simp only [profileAt,taper,ite_eq_left hy,max_eq_right (sub_nonneg.mpr hx),h1,h2,one_mul,velocity]
    ring
  · intro j _ hj
    have zero : profileAt (φ t ∘ X) δ (L j) (R j) (c j t) (φ t z) = 0 := by
      by_contra h
      obtain ⟨a,b⟩ := interior hd h
      exact Set.disjoint_left.mp (sep j hj) hzi ⟨by linarith,by linarith⟩
    exact mul_eq_zero_of_right _ zero
  simp

theorem cells_error (e : Bin X x y) {P : ℝ}
    (hd : 0 < δ) (ht : t ∈ Icc (-τ) τ) (hz : ∀ z, φ 0 z = z)
    (hm : ∀ u ∈ Icc (-τ) τ, StrictMono (φ u))
    (hl : ∀ u ∈ Icc (-τ) τ, 0 ≤ φ u l) (hr : ∀ u ∈ Icc (-τ) τ, φ u r ≤ 1)
    (der : ∀ u ∈ Icc (-τ) τ, ∀ z ∈ Icc l r,
      HasDerivAt (fun s => φ s z) (cells X l r δ L R c φ u z) u)
    (sep : ∀ j, j ≠ i → Disjoint (Ioo (L i) (R i)) (Ioo (L j) (R j)))
    (active : ∀ u ∈ Icc (-τ) τ, Active X l r δ L R c φ i x y u)
    (hx : l ≤ x) (hy : y ≤ r) (ax : allowed X l r x) (ay : allowed X l r y)
    (hk : (binCount X x y:ℝ) ≤ P)
    (hp : ∀ u ∈ Icc (-τ) τ, (n:ℝ)*(φ u y - φ u x) ≤ P) :
    |slope X φ (cells X l r δ L R c φ) x y t - binGap X x y| ≤
      3*P^2*(1+log (2*P))/n + 6*P^2/n + 16*P^2*log (2*P)*τ := by
  have sub (z) (hz' : z ∈ cuts X l r) : z ∈ Icc l r := by
    simp only [cuts,Finset.mem_insert,Finset.mem_filter] at hz'
    rcases hz' with rfl|rfl|h
    · exact ⟨le_rfl,hx.trans (e.lt.le.trans hy)⟩
    · exact ⟨hx.trans (e.lt.le.trans hy),le_rfl⟩
    exact h.2
  refine active_error e hz ht hm (fun u hu => (hl u hu).trans ((hm u hu).monotone hx))
    (fun u hu => ((hm u hu).monotone hy).trans (hr u hu)) ?_
    (fun u hu z h => der u hu z ⟨hx.trans h.1,h.2.trans hy⟩)
    (fun u hu _ h => (active u hu).velocity_eq hd (hm u hu) sep h) hk hp
  intro u hu
  exact (cells_stable (L:=L) (R:=R) (c:=c) hd hu hz hm
    (fun s hs z h => der s hs z (sub z h)) x y hx e.lt hy ax ay).mpr e.width

end Width
end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation
