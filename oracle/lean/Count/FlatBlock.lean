module

public import Count.BufferCost
public import Count.BufferPatch
public import Count.BufferParams
public import Count.ForceKnot

/-! The sample determines the block event. For each fit we find its own
two knots, then replace only the bins between them. -/

open MeasureTheory Set Real
open scoped Classical
noncomputable section
@[expose] public section
namespace OracleCount

variable {n G : ℕ} {X : Fin n → ℝ} {allowed : ℝ → Prop} {B : Bins}
  {ε T c H L p d γ ρ η l r : ℝ}

/-- The envelope is constant inside the block and grows with slope one
outside it. Both tubes include their endpoints. -/
structure FlatBlock {n : ℕ} (X : Fin n → ℝ) (T c H L p d γ : ℝ) : Prop where
  left : 0 ≤ p-4*L
  right : p+2*d+4*L ≤ T
  flat : ∀ x ∈ Icc (0:ℝ) 1,
    (T*cdf x ∈ Icc (p-4*L) p ∨ T*cdf x ∈ Icc (p+2*d) (p+2*d+4*L)) →
    |empZ X T c x| ≤ γ
  guard : ∀ z ∈ Icc (p-4*L) (p+2*d+4*L), ∀ x ∈ Icc (0:ℝ) 1,
    |empZ X T c x| ≤ H + |T*cdf x - z|

theorem FlatBlock.competitor (b : FlatBlock X T c H L p d γ) (a : BufferParams η H L d ρ γ)
    (hall : ∀ x, OnGrid G x → allowed x) (hG : 0 < G) (hT : 0 < T)
    (hn : (n:ℝ) = T^3) (hmesh : 2*T/(G:ℝ) ≤ ρ/2)
    (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l < r) (hal : allowed l) (har : allowed r)
    (hleft : T*cdf l ∈ Icc (p-4*L) p) (hright : T*cdf r ∈ Icc (p+2*d) (p+2*d+4*L)) :
    ∃ C, Patch allowed l r C ∧ (n:ℝ)*totalLoss X C ≤ 25*d^3 := by
  have ht : StrictMonoOn (fun x => T*cdf x) (Icc (0:ℝ) 1) :=
    fun _ hx _ hy hxy => mul_lt_mul_of_pos_left (strictMonoOn_cdf hx hy hxy) hT
  have hs : Icc l r ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc hl hr
  have hflat {x : ℝ} (hx : x ∈ Icc l r) (ho : T*cdf x ≤ p ∨ p+2*d ≤ T*cdf x) :
      |empZ X T c x| ≤ γ := by
    apply b.flat x (hs hx)
    rcases ho with ho|ho
    · exact .inl ⟨hleft.1.trans
        (ht.monotoneOn (hs (left_mem_Icc.mpr hlr.le)) (hs hx) hx.1),ho⟩
    · exact .inr ⟨ho,(ht.monotoneOn (hs hx) (hs (right_mem_Icc.mpr hlr.le)) hx.2).trans hright.2⟩
  obtain ⟨C,hC,hcost⟩ := buffer_patch (X := X) (W := 24*d^3) (R := 12*ρ^2)
    hall hG hT a.hd a.fine a.small hmesh hl hr hlr hal har hleft.2 hright.1
    (by positivity) (by
      intro x hx y hy hxy
      have htxy : T*cdf x ≤ T*cdf y := (ht (hs hx) (hs hy) hxy).le
      constructor
      · rintro ⟨hlo,hhi,ho⟩
        exact flat_edge_cost hT hn (hs hx).1 hxy (hs hy).2 a.fine a.flat
          (hflat hx (ho.imp_left htxy.trans)) (hflat hy (ho.imp_right (·.trans htxy))) hlo hhi
      · rintro ⟨hlo,hhi,hw⟩
        exact flat_bridge_cost hT hn (hs hx).1 hxy (hs hy).2 a.fine a.flat
          (hflat hx (.inl hlo)) (hflat hy (.inr hhi)) a.small (by linarith) hw)
  have hw : T*cdf r - T*cdf l ≤ 8*L+2 := by linarith only [hleft.1,hright.2,a.hd1]
  exact ⟨C,hC,by linarith only [hcost,a.budget,
    mul_le_mul_of_nonneg_left hw (show 0 ≤ 12*ρ^2 by positivity)]⟩

/-- Local replacement costs one tolerance, regardless of the number of
bins removed or inserted. The two knots are strictly inside their buffers. -/
theorem NearFit.buffer_loss (h : NearFit X allowed B ε) (a : BufferParams η H L d ρ γ)
    (b : FlatBlock X T c H L p d γ) (hall : ∀ x, OnGrid G x → allowed x)
    (hG : 0 < G) (hT : 0 < T) (hn : (n:ℝ) = T^3)
    (hmesh : 2*T/(G:ℝ) ≤ ρ/2) (htol : (n:ℝ)*ε ≤ d^3) :
    ∃ l r, 0 ≤ l ∧ l < r ∧ r ≤ 1 ∧ IsKnot B l ∧ IsKnot B r ∧
      p-4*L ≤ T*cdf l ∧ T*cdf l < p ∧ p+2*d < T*cdf r ∧ |empZ X T c l| ≤ γ ∧
      (n:ℝ)*totalLoss X (insideBins B l r) ≤ 26*d^3 := by
  have hm : 2*T/(G:ℝ) ≤ 1 := by linarith only [hmesh,a.small,a.hd1]
  have he : (n:ℝ)*ε ≤ 1 := by linarith only [htol,a.cheap]
  have hL : 0 ≤ L := by linarith only [a.wide,a.height]
  have hd := a.hd
  obtain ⟨l,hl,hk,hl₁,hl₂⟩ := h.force_knot hall hG hT hn hm he a.height a.wide
    b.left (by linarith only [b.right,hL,hd]) (b.guard _ ⟨by linarith, by linarith⟩)
  obtain ⟨r,hr,hk',hr₁,hr₂⟩ := h.force_knot hall hG hT hn hm he a.height a.wide
    (by linarith only [b.left,hL,hd]) b.right (b.guard _ ⟨by linarith, by linarith⟩)
  have hlp : T*cdf l < p := by linarith only [hl₂]
  have hlr : l < r :=
    (strictMonoOn_cdf.lt_iff_lt (Ioo_subset_Icc_self hl) (Ioo_subset_Icc_self hr)).mp
      (lt_of_mul_lt_mul_left (by linarith only [hlp,hr₁,hd]) hT.le)
  obtain ⟨C,hC,hcost⟩ := b.competitor a hall hG hT hn hmesh hl.1.le hr.2.le hlr
    (hk.allowed h.valid ⟨hl.1.le,hl.2⟩) (hk'.allowed h.valid ⟨hr.1.le,hr.2⟩)
    ⟨hl₁.le,hlp.le⟩ ⟨hr₁.le,hr₂.le⟩
  refine ⟨l,r,hl.1.le,hlr,hr.2.le,hk,hk',hl₁.le,hlp,hr₁,
    b.flat l (Ioo_subset_Icc_self hl) (.inl ⟨hl₁.le,hlp.le⟩),?_⟩
  have hrpl := h.replace_loss hl.1.le hlr hr.2.le hk hk' hC
  linarith only [mul_le_mul_of_nonneg_left hrpl (Nat.cast_nonneg n),hcost,htol]

end OracleCount
