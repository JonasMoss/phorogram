module
public import HistogramAIC.LikelihoodGapScan
import Mathlib.Tactic

/-! Control the moved block maximum without differentiating the maximizer.
See oracle/notes/likelihood-count.md, "Concentration on the price mesh in Lean". -/
open Set Real
noncomputable section
@[expose] public section
namespace OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation

variable {n K k j : ℕ} {X : Sample n} {l r s τ t U V : ℝ}
  {φ v : Map} {a : List (ℝ × ℝ)}

/-- Allow a shared block term in the derivative, in addition to the charge per bin. -/
structure Speed (X : Sample n) (K : ℕ) (l r τ U V : ℝ) (φ v : Map) : Prop where
  pos : 0 < τ
  unit : 0 ≤ U
  fixed : 0 ≤ V
  zero : ∀ x, φ 0 x = x
  mono : ∀ t ∈ Icc (-τ) τ, StrictMono (φ t)
  left : ∀ t ∈ Icc (-τ) τ, φ t l = l
  right : ∀ t ∈ Icc (-τ) τ, φ t r = r
  deriv : ∀ t ∈ Icc (-τ) τ, ∀ x ∈ Icc l r, HasDerivAt (fun u => φ u x) (v t x) t
  speed : ∀ {k s a}, Chain X K l r k s a → ∀ t ∈ Icc (-τ) τ,
    |sumOn a (slope X φ v) t| ≤ U*k+V

theorem Speed.change (h : Speed X K l r τ U V φ v) (hl : 0 ≤ l) (hr : r ≤ 1)
    (path : Chain X K l r k s a) (ht : t ∈ Icc (-τ) τ) :
    |sumOn a (reward X φ) t - s| ≤ τ*(U*k+V) := by
  have df (u) (hu : u ∈ Icc (-τ) τ) := (path.deriv (h.mono u hu)
    (by rwa [h.left u hu]) (h.deriv u hu)).hasDerivWithinAt (s:=Icc (-τ) τ)
  have bd (u) (hu : u ∈ Icc (-τ) τ) : ‖sumOn a (slope X φ v) u‖ ≤ U*k+V := by
    rw [Real.norm_eq_abs]; exact h.speed path u hu
  have h0 : (0:ℝ) ∈ Icc (-τ) τ := ⟨neg_nonpos.mpr h.pos.le,h.pos.le⟩
  have hx := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le df bd (convex_Icc _ _) h0 ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero,path.zero hl hr h.zero,mul_comm] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right (abs_le.mpr ht)
    (add_nonneg (mul_nonneg h.unit (Nat.cast_nonneg _)) h.fixed))

variable {L R : Fin (j+1) → ℝ} {i : Fin (j+1)}
  {C d N p P B T α β E A q : ℝ}

/-- These inequalities concern a single block and also apply to a padded local record. -/
structure BlockTest (X : Sample n) (K : ℕ) (l r C N p B A : ℝ) : Prop where
  lo : 0 ≤ l
  hi : r ≤ 1
  charge : 0 ≤ (C+p)*N
  cheap : A < p
  trial : ∃ u z, Seg X (cap X (2*K)) (gain X) l r u z ∧ (u:ℝ) ≤ N ∧ -(C*u) ≤ z
  reserve : ∀ {k s a}, Chain X (2*K) l r k s a → s-A*k + (C+p)*N ≤ (p-A)*B
  low : 0 ≤ p
  nonneg : 0 ≤ C

theorem block_test (g : Tests X L R K C d N p P B T α β E A) (i : Fin (j+1)) :
    BlockTest X K (L i) (R i) C N p B A := by
  obtain ⟨u,z,f,hu⟩ := coarse g.pos g.width g.dense
    (fun hx hy => g.small ((g.grid.lo i).trans hx) (hy.trans (g.grid.hi i)))
    (g.grid.lo i) (g.grid.hi i) (g.wide i)
  have hn := hu.trans (g.size i)
  refine ⟨g.grid.lo i,g.grid.hi i,
    mul_nonneg (add_nonneg g.nonneg g.low) ((Nat.cast_nonneg _).trans hn),g.cheap,
    ⟨u,z,f,hn,(abs_le.mp (f.upper g.bd)).1⟩,?_,g.low,g.nonneg⟩
  intro k s a path
  obtain ⟨u,pack,hu⟩ := path.seg.paired (a:=A) (b:=0) (ok:=allowed X (L i) (R i))
    (.inl rfl) (.inr (.inl rfl)) (fun c => .inr (.inr c)) (add_nonneg g.nonneg (abs_nonneg A))
    (fun _ _ e c => by linarith [(abs_le.mp (g.bd e c)).2,neg_le_abs A])
  linarith [g.localScan i u pack]

theorem moved_cap (g : BlockTest X K (L i) (R i) C N p B A)
    (h : Speed X (2*K) (L i) (R i) τ U V φ v)
    (path : Chain X (2*K) (L i) (R i) k s a) (ht : t ∈ Icc (-τ) τ)
    (margin : τ*U ≤ p-A) (hp : p ≤ q) :
    sumOn a (reward X φ) t - q*k ≤ (p-A)*B + τ*V := by
  linarith [g.reserve path,(abs_le.mp (h.change g.lo g.hi path ht)).2,
    mul_le_mul_of_nonneg_right margin (Nat.cast_nonneg (α:=ℝ) k),
    mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg (α:=ℝ) k),
    g.charge]

/-- Only widths between possible cuts need to be preserved. -/
def Stable (X : Sample n) (l r : ℝ) (f : ℝ → ℝ) :=
  ∀ x y, l ≤ x → x < y → y ≤ r → allowed X l r x → allowed X l r y →
    (1/(n:ℝ) ≤ f y-f x ↔ 1/(n:ℝ) ≤ y-x)

theorem Stable.tail {u : ℝ} {f : ℝ → ℝ} (h : Stable X l r f)
    (hu : l < u) (ho : ∃ i, X i = u) : Stable X u r f := by
  have sub {x : ℝ} (hx : allowed X u r x) : allowed X l r x := by
    rcases hx with rfl|h'
    · exact .inr (.inr ho)
    exact .inr h'
  exact fun x y hx hy hr a b => h x y (hu.le.trans hx) hy hr (sub a) (sub b)

theorem Chain.width (path : Chain X K l r k s a) {f : ℝ → ℝ} (h : Stable X l r f) :
    ∀ b ∈ a, 1/(n:ℝ) ≤ f b.2-f b.1 := by
  induction path with
  | single e c =>
    simp only [List.mem_singleton,forall_eq]
    exact (h _ _ le_rfl e.lt le_rfl (.inl rfl) (.inr (.inl rfl))).mpr e.width
  | cons e c o tail ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hb
    · exact (h _ _ le_rfl e.lt tail.lt.le (.inl rfl) (.inr (.inr o))).mpr e.width
    exact ih (h.tail e.lt o) b hb

theorem recover (hm : StrictMono (φ t)) (hl : 0 ≤ φ t l) (hr : φ t r ≤ 1)
    (h : Stable X l r (φ t))
    (path : Seg (φ t ∘ X) (cap (φ t ∘ X) K) (gain (φ t ∘ X)) (φ t l) (φ t r) k s) :
    ∃ a z, Chain X K l r k z a ∧ sumOn a (reward X φ) t = s := by
  induction k generalizing l s with
  | zero => cases path
  | succ k ih =>
    have bin {u : ℝ} (hu : u ≤ r) (ho : allowed X l r u)
        (e : Bin (φ t ∘ X) (φ t l) (φ t u)) : Bin X l u := by
      obtain ⟨i,hi⟩ := e.occ
      exact ⟨(h _ _ le_rfl (hm.lt_iff_lt.mp e.lt) hu (.inl rfl) ho).mp e.width,
        i,hm.lt_iff_lt.mp hi.1,hm.le_iff_le.mp hi.2⟩
    cases path with
    | single e c =>
      have b := bin le_rfl (.inr (.inl rfl)) e
      unfold cap at c
      rw [count_eq hm] at c
      exact ⟨_,_,.single b c,by simp [sumOn,reward_eq b hm hl hr e.width]⟩
    | cons e c o tail =>
      obtain ⟨i,rfl⟩ := o
      have hu := hm.lt_iff_lt.mp tail.lt
      have ho : ∃ j, X j = X i := ⟨i,rfl⟩
      have b := bin hu.le (.inr (.inr ho)) e
      obtain ⟨a,z,ha,hz⟩ := ih (hl.trans e.lt.le) (h.tail b.lt ho) tail
      unfold cap at c
      rw [Function.comp_apply,count_eq hm] at c
      refine ⟨_,_,.cons b c ho ha,?_⟩
      rw [sumOn,List.map_cons,List.sum_cons,← hz]
      exact congrArg (· + _) (reward_eq b hm hl (tail.lt.le.trans hr) e.width)

theorem net_le (path : Chain X K (L i) (R i) k s a) (q : ℝ) :
    s-q*k ≤ Menu.net q ((menu X K L R).best q i) := by
  have hx : ((k:ℝ),s) ∈ choices X K (gain X) (L i) (R i) :=
    mem_choices.mpr ⟨k,rfl,path.seg⟩
  have hn := (show (choices X K (gain X) (L i) (R i)).Nonempty from ⟨_,hx⟩)
  exact ((menu X K L R).wins q i).2 ((k:ℝ),s) (by simpa only [menu,ite_eq_left hn] using hx)

/-- Long paths lose at least the price margin per excess bin. -/
theorem surplus (g : BlockTest X K (L i) (R i) C N p B A)
    (path : Chain X (2*K) (L i) (R i) k s a) (hp : p ≤ q)
    (hk : max B N ≤ (k:ℝ)) :
    s-q*k + (p-A)*(k-max B N) ≤ Menu.net q ((menu X (2*K) L R).best q i) := by
  obtain ⟨u,z,f,hu,hz⟩ := g.trial
  obtain ⟨b,hb⟩ := chain_of_seg f
  have lower := net_le hb q
  have hq := mul_le_mul_of_nonneg_left hu (add_nonneg g.nonneg (g.low.trans hp))
  linarith [g.reserve path,mul_nonneg (sub_nonneg.mpr hp)
    (sub_nonneg.mpr ((le_max_right B N).trans hk)),
    mul_le_mul_of_nonneg_left (le_max_left B N) (sub_nonneg.mpr g.cheap.le)]

theorem moved_le (g : BlockTest X K (L i) (R i) C N p B A)
    (h : Speed X (2*K) (L i) (R i) τ U V φ v)
    (path : Chain X (2*K) (L i) (R i) k s a) (ht : t ∈ Icc (-τ) τ)
    (margin : τ*U ≤ p-A) (hp : p ≤ q) :
    sumOn a (reward X φ) t - q*k ≤
      Menu.net q ((menu X (2*K) L R).best q i) + τ*(U*max B N + V) := by
  have hb := (abs_le.mp (h.change g.lo g.hi path ht)).2
  rcases le_total (k:ℝ) (max B N) with hk|hk
  · linarith [net_le path q,mul_le_mul_of_nonneg_left hk (mul_nonneg h.pos.le h.unit)]
  linarith [surplus g path hp hk,mul_le_mul_of_nonneg_right margin (sub_nonneg.mpr hk)]

theorem maximum_change (g : BlockTest X K (L i) (R i) C N p B A)
    (h : Speed X (2*K) (L i) (R i) τ U V φ v)
    (ht : t ∈ Icc (-τ) τ) (stable : Stable X (L i) (R i) (φ t))
    (margin : τ*U ≤ p-A) (hp : p ≤ q) :
    |Menu.net q ((menu (φ t ∘ X) (2*K) L R).best q i) -
      Menu.net q ((menu X (2*K) L R).best q i)| ≤ τ*(U*max B N + V) := by
  let M := menu X (2*K) L R
  let Y := φ t ∘ X
  let F := menu Y (2*K) L R
  have hl := h.left t ht
  have hr := h.right t ht
  have lo : 0 ≤ φ t (L i) := by rw [hl]; exact g.lo
  have hi : φ t (R i) ≤ 1 := by rw [hr]; exact g.hi
  obtain ⟨_,_,trial,_,_⟩ := g.trial
  obtain ⟨k,hk,seg⟩ := trial.winner q
  obtain ⟨a,chain⟩ := chain_of_seg seg
  have moved := chain.transport (h.mono t ht) lo hi (chain.width stable)
  rw [hl,hr] at moved
  have cap' : (k:ℝ) ≤ max B N := by
    by_contra! hlt
    have hb := surplus g chain hp hlt.le
    unfold Menu.net at hb
    rw [hk] at hb
    linarith [mul_pos (sub_pos.mpr g.cheap) (sub_pos.mpr hlt)]
  apply abs_le.mpr
  constructor
  · obtain ⟨b,chain'⟩ := chain_of_seg moved
    have hb := net_le chain' q
    have hc := (abs_le.mp (h.change g.lo g.hi chain ht)).1
    unfold Menu.net
    rw [hk]
    unfold Menu.net at hb
    linarith [mul_le_mul_of_nonneg_left cap' (mul_nonneg h.pos.le h.unit)]
  obtain ⟨u,hu,win⟩ := moved.winner q
  have win' : Seg Y (cap Y (2*K)) (gain Y) (φ t (L i)) (φ t (R i)) u (F.best q i).2 := by
    rw [hl,hr]; exact win
  obtain ⟨b,z,path,hz⟩ := recover (h.mono t ht) lo hi stable win'
  have hb := moved_le g h path ht margin hp
  rw [hz] at hb
  change Menu.net q (F.best q i) - Menu.net q (M.best q i) ≤ _
  change (F.best q i).1 = (u:ℝ) at hu
  rw [Menu.net,hu,sub_le_iff_le_add']
  exact hb

open PoissonGrid

theorem Moves.increment (D : Moves n j) (w : Batch) (b : Fin 2)
    (g : BlockTest (decode n (record i w)) K (start i) (stop i) C N p B A)
    (h : Speed (decode n (record i w)) (2*K) (start i) (stop i) D.step U V
      (D.φ b i (record i w)) v)
    (ht : t ∈ Icc (-D.step) D.step)
    (stable : Stable (decode n (record i w)) (start i) (stop i) (D.φ b i (record i w) t))
    (margin : D.step*U ≤ p-A) (hp : p ≤ q) :
    |D.after (2*K) q t b i w - D.initial (2*K) q i w| ≤ D.step*(U*max B N + V) := by
  have ha := maximum_change (L:=start) (R:=stop) (i:=i) g h ht stable margin hp
  have clip (x y : ℝ) : |max (-D.B) (min D.B x) - max (-D.B) (min D.B y)| ≤ |x-y| := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_
      ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ le_rfl))) <;> simp
  exact (clip _ _).trans ha

open Rate

/-- All path constraints except the summed approximation now follow from
blockwise speed and width controls and deterministic budgets. -/
theorem Moves.local_of_speed [NeZero n] (D : Moves n j) {h H W δ e F : ℝ}
    (g : Good X (start (m:=j)) stop k K F h H) (ready : Pair.Ready X W)
    (tests : Tests X (start (m:=j)) stop K C d N p P B T α β E A)
    (br : (menu X (2*K) (start (m:=j)) stop).Bracket D.mesh (↑(k+1:ℕ)) B δ)
    (base : ∀ q ∈ D.mesh, B*(F+|q|) ≤ D.B ∧ p ≤ q ∧ q ≤ P)
    (budget : 3*(j:ℝ)*F + 3*F*(B+j) + 9*j*F + P*j + δ*((↑(j+1:ℕ))*B) ≤ D.step*e)
    (price : P*j ≤ D.step*e) (margin : D.step*U ≤ p-A)
    (clip : (p-A)*B + D.step*V ≤ D.B)
    (v : Fin 2 → Fin (j+1) → Map)
    (speed : ∀ b i, Speed X (2*K) (start i) (stop i) D.step U V (D.localMap X b i) (v b i))
    (stable : ∀ b i t, t ∈ Icc (-D.step) D.step →
      Stable X (start i) (stop i) (D.localMap X b i t)) :
    ∃ (q : Fin (j+1) → ℕ) (a : Fin (j+1) → List (ℝ × ℝ)),
      (∀ i, Chain X (2*K) (start i) (stop i) (q i) (tally (a i) (gain X)) (a i)) ∧
      (∑ i, q i) + j = k+1 ∧
      train k X ≤ (∑ i, tally (a i) (gain X)) + 9*j*F ∧
      (∃ u ∈ D.mesh, (menu X (2*K) (start (m:=j)) stop).W u ≤
        (∑ i, tally (a i) (gain X))-u*(↑(∑ i, q i : ℕ))+D.step*e) ∧
      ((∀ t ∈ Icc (-D.step) D.step,
          |sum a (fun b i => slope X (D.localMap X b i) (v b i)) t - ∑ i, tally (a i) (binGap X)| +
            9*j*gapBound n (2*K) (scanLevel n) ≤ e) →
        (D.blocks (2*K)).Local X k e) := by
  obtain ⟨q,a,ps,hq,hv,near,finish⟩ := D.paired_local g ready br
    (fun u hu => ⟨(base u hu).1,tests.low.trans (base u hu).2.1,(base u hu).2.2⟩) budget price
  refine ⟨q,a,ps,hq,hv,near,finish v (fun b i => (speed b i).zero)
    (fun t ht b i => (speed b i).mono t ht) (fun t ht b i => (speed b i).left t ht)
    (fun t ht b i => (speed b i).right t ht) (fun t ht b i => (speed b i).deriv t ht)
    (fun t ht b i => (ps i).width (stable b i t ht)) ?_⟩
  intro t ht b i
  exact (moved_cap (block_test tests i) (speed b i) (ps i) ht margin
    (base _ ((D.blocks (2*K)).mem k)).2.1).trans clip

end OracleCount.HistogramAIC.LikelihoodPilot.Search.Mean.Segment.Variation
