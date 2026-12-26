module

public import RegularSecond.Split.Base

/-! # Adding three separated perturbations

Each sufficiently fine cell either misses an incoming perturbation or
lies in a flat region of the preceding density. Its bias therefore splits
exactly. Smaller flat regions survive for subsequent stages.
-/

open MeasureTheory Set Filter Real
open scoped Topology
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Split
open LineValues

variable {ρ τ c d x h a : ℝ} {r r' s s' t t' : ℝ → ℝ}

private theorem Piece.loc (P : Piece c ρ τ r r') (hx : r x ≠ 0) :
    c < x ∧ x ≤ c+ρ/2 := by
  obtain ⟨p,hp,hs⟩ := P.supp
  have h : x ∈ Icc (c+p) (c+ρ/2) := by by_contra hc; exact hx (hs x hc)
  exact ⟨by linarith [h.1],h.2⟩

private theorem Piece.near (P : Piece c ρ τ r r') (hρ : 0 < ρ) (hx : r x ≠ 0) :
    x ∈ Icc (c-ρ) (c+ρ) :=
  ⟨by linarith [(P.loc hx).1],by linarith [(P.loc hx).2]⟩

private theorem Piece.outside (P : Piece c ρ τ r r') (hc : c ∈ ({1,2,3} : Set ℝ))
    (hρ : ρ ≤ 1/8) (x : ℝ) (hx : x ∉ Icc (0:ℝ) 4) : r x = 0 := by
  by_contra h
  obtain ⟨h1,h2⟩ := P.loc h
  apply hx
  rcases hc with rfl|rfl|rfl <;> constructor <;> linarith

private theorem Piece.blank (P : Piece c ρ τ r r') (hρ : ρ ≤ 1/8) (hcd : c+1 ≤ d)
    (hx : x ∈ Icc (d-ρ) (d+ρ)) : r x = 0 := by
  by_contra h
  linarith [(P.loc h).2,hx.1]

private theorem Piece.remaining (P : Piece c ρ τ r r') (hc : c ∈ ({1,2,3} : Set ℝ))
    (hρ : ρ ≤ 1/8) : ∃ δ > (0:ℝ), ∀ d ∈ ({1,2,3} : Set ℝ),
      ∀ x ∈ Icc (d-δ) (d+δ), r x = 0 := by
  obtain ⟨p,hp,hs⟩ := P.supp
  refine ⟨min (p/2) (1/8),by positivity,fun d hd y hy => hs y fun h => ?_⟩
  have hp' := min_le_left (p/2) (1/8)
  have hr := min_le_right (p/2) (1/8)
  rcases hc with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;>
    linarith [h.1,h.2,hy.1,hy.2]

private theorem Piece.split_bias (P : Piece c ρ τ r r') (hh : 0 < h) (hh' : h ≤ ρ/2)
    {g : ℝ → ℝ} {k : ℝ} (hg : Ev g) (hf : ∀ x ∈ Icc (c-ρ) (c+ρ), g x = k) :
    bias (fun x => g x + r x) h a = bias g h a + bias r h a := by
  refine bias_add hg P.smooth.ev hh fun j => ?_
  by_cases hz : ∀ y ∈ cell h a j, r y = 0
  · exact .inr ⟨0,hz⟩
  push Not at hz
  obtain ⟨x,hx,hne⟩ := hz
  obtain ⟨h1,h2⟩ := P.loc hne
  refine .inl ⟨k,fun y hy => hf y ?_⟩
  rw [cell,mem_Ioc] at hx hy
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

private theorem Piece.int_slope (P : Piece c ρ τ r r') : Integrable fun x => r' x ^ 2 := by
  obtain ⟨_,_,hz⟩ := P.smooth.supp
  exact (memLp_of_supp P.smooth.cont' hz).integrable_sq

private theorem three_energy (hr : Piece 1 ρ τ r r') (hs : Piece 2 ρ τ s s')
    (ht : Piece 3 ρ τ t t') (v : ℝ → ℝ) :
    (∫ x, (v x + r' x + s' x + t' x - v x)^2) ≤ (3*τ)^2 := by
  have i2 : Integrable fun x => r' x ^ 2 + s' x ^ 2 := hr.int_slope.add hs.int_slope
  have i3 : Integrable fun x => r' x ^ 2 + s' x ^ 2 + t' x ^ 2 := i2.add ht.int_slope
  have hi := i3.const_mul 3
  refine le_trans (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hi
    (.of_forall fun x => ?_)) ?_
  · dsimp only
    nlinarith only [sq_nonneg (r' x - s' x),sq_nonneg (r' x - t' x),sq_nonneg (s' x - t' x)]
  · rw [integral_const_mul,integral_add i2 ht.int_slope,
      integral_add hr.int_slope hs.int_slope]
    linarith [hr.energy,hs.energy,ht.energy]

private theorem int_box {g : ℝ → ℝ} (h : Continuous g) (hz : ∀ x ∉ Icc (0:ℝ) 4, g x = 0) :
    Integrable g := integrable_of_supp h (R := 4) fun x hx =>
  hz x fun h => hx.not_ge ((abs_of_nonneg h.1).trans_le h.2)

/-- The stage preserves nonnegativity, mass and flat neighborhoods. For
all origins and widths at most ρ/2 its three contributions to bias add. -/
theorem Base.add (u : Base) {ρ τ : ℝ} {r r' s s' t t' : ℝ → ℝ}
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1/8) (hf : Flat u.g ρ) (hτ : 0 < τ)
    (hp : ∀ c ∈ ({1,2,3} : Set ℝ), 3*τ ≤ u.g c)
    (hr : Piece 1 ρ τ r r') (hs : Piece 2 ρ τ s s') (ht : Piece 3 ρ τ t t') :
    ∃ w : Base, (∀ x, |w.g x - u.g x| ≤ 3*τ) ∧ (∫ x, (w.v x - u.v x)^2) ≤ (3*τ)^2 ∧
      ∀ h a, 0 < h → h ≤ ρ/2 →
        bias w.g h a = bias u.g h a + bias r h a + bias s h a + bias t h a := by
  let g := fun x => u.g x + r x + s x + t x
  have S := ((u.smooth.add hr.smooth).add hs.smooth).add ht.smooth
  have h1 : (1:ℝ) ∈ ({1,2,3} : Set ℝ) := by simp
  have h2 : (2:ℝ) ∈ ({1,2,3} : Set ℝ) := by simp
  have h3 : (3:ℝ) ∈ ({1,2,3} : Set ℝ) := by simp
  have zr := hr.outside h1 hρ'
  have zs := hs.outside h2 hρ'
  have zt := ht.outside h3 hρ'
  have bound (x : ℝ) : |g x - u.g x| ≤ 3*τ := by
    have br := abs_le.mp (hr.small x)
    have bs := abs_le.mp (hs.small x)
    have bt := abs_le.mp (ht.small x)
    unfold g; rw [abs_le]
    constructor <;> linarith
  have pos (x : ℝ) : 0 ≤ g x := by
    have aux (c : ℝ) (hc : c ∈ ({1,2,3} : Set ℝ)) (hx : x ∈ Icc (c-ρ) (c+ρ)) : 0 ≤ g x := by
      linarith [(abs_le.mp (bound x)).1,(hf c hc x hx).1,hp c hc]
    by_cases er : r x = 0
    · by_cases es : s x = 0
      · by_cases et : t x = 0
        · simpa [g,er,es,et] using u.pos x
        · exact aux 3 h3 (ht.near hρ et)
      · exact aux 2 h2 (hs.near hρ es)
    · exact aux 1 h1 (hr.near hρ er)
  have mass : (∫ x, g x) = 1 := by
    have i := int_box u.smooth.cont u.supp
    have ir := int_box hr.smooth.cont zr
    have is := int_box hs.smooth.cont zs
    have it := int_box ht.smooth.cont zt
    have i1 : Integrable fun x => u.g x + r x := i.add ir
    have i2 : Integrable fun x => u.g x + r x + s x := i1.add is
    unfold g
    rw [integral_add i2 it,integral_add i1 is,integral_add i ir,
      u.mass,hr.mean,hs.mean,ht.mean]
    ring
  obtain ⟨p,hp0,hp'⟩ := hr.remaining h1 hρ'
  obtain ⟨q,hq0,hq'⟩ := hs.remaining h2 hρ'
  obtain ⟨d,hd0,hd'⟩ := ht.remaining h3 hρ'
  let δ := min τ (min ρ (min p (min q d)))
  have hδ : 0 < δ := by unfold δ; positivity
  have hm : δ ≤ ρ ∧ δ ≤ p ∧ δ ≤ q ∧ δ ≤ d := by
    simpa only [le_min_iff] using (min_le_right τ (min ρ (min p (min q d))))
  have hg : Flat g δ := by
    intro c hc x hx
    have narrow {e y : ℝ} (he : δ ≤ e) (hy : y ∈ Icc (c-δ) (c+δ)) :
        y ∈ Icc (c-e) (c+e) := ⟨by linarith [hy.1],by linarith [hy.2]⟩
    have eq (y : ℝ) (hy : y ∈ Icc (c-δ) (c+δ)) : g y = u.g c := by
      simp [g,(hf c hc y (narrow hm.1 hy)).1,hp' c hc y (narrow hm.2.1 hy),
        hq' c hc y (narrow hm.2.2.1 hy),hd' c hc y (narrow hm.2.2.2 hy)]
    rw [eq c (by constructor <;> linarith)]
    exact ⟨eq x hx,(hf c hc x (narrow hm.1 hx)).2⟩
  refine ⟨⟨g,_,S,fun x hx => ?_,pos,mass,δ,hδ,hm.1.trans hρ',hg⟩,bound,
    three_energy hr hs ht u.v,fun h a hh hh' => ?_⟩
  · simp [g,u.supp x hx,zr x hx,zs x hx,zt x hx]
  · change bias g h a = _
    unfold g
    have E := u.smooth.ev
    have F := E.add hr.smooth.ev
    have G := F.add hs.smooth.ev
    rw [ht.split_bias hh hh' G (k := u.g 3) (fun x hx => by
      simp [(hf 3 h3 x hx).1,hr.blank hρ' (by norm_num : (1:ℝ)+1 ≤ 3) hx,
        hs.blank hρ' (by norm_num : (2:ℝ)+1 ≤ 3) hx]),
      hs.split_bias hh hh' F (k := u.g 2) (fun x hx => by
        simp [(hf 2 h2 x hx).1,hr.blank hρ' (by norm_num : (1:ℝ)+1 ≤ 2) hx]),
      hr.split_bias hh hh' E (k := u.g 1) (fun x hx => (hf 1 h1 x hx).1)]

end OracleCount.RegularSecond.Split
