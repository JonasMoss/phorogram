module
public import RegularSecond.Split.Profiles
public import RegularSecond.Split.Lens
public import RegularSecond.Split.Wave
public import RegularSecond.Split.Add

/-! # A separating stage with a margin for later changes

There is no lens for the forward example. The two wave packets are
used in both directions. The next tolerance is chosen after the scale
to make all subsequent bias errors negligible at this sample size. -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Split
open LineValues
variable {f v : ℝ → ℝ} {Ω : Set ℝ} {h a w b δ : ℝ} {j : ℤ} {n : ℕ}

variable {A D d ε η κ T : ℝ} {rev : Bool} {B : Family} {N : ℕ} {P L R : Curve}

variable {ρ τ : ℝ}

theorem Piece.zero (hτ : 0 < τ) : Piece 1 ρ τ (fun _ => 0) (fun _ => 0) := by
  refine ⟨⟨fun x => hasDerivAt_const x (0:ℝ),⟨0,le_rfl,by simp⟩,1,by norm_num,by simp⟩,
    by simp,⟨1,by norm_num, by simp⟩,by simp [hτ.le],by simp [sq_nonneg]⟩

/-- At any fixed stage all the sites can accept the next perturbations. -/
private theorem sizes (u : Base) (h : 0 < d) :
    ∃ ρ > (0:ℝ), ρ ≤ 1/8 ∧ Flat u.g ρ ∧ ∃ τ > (0:ℝ), 3*τ ≤ d ∧
      ∀ c ∈ ({1,2,3} : Set ℝ), 3*τ ≤ u.g c := by
  obtain ⟨ρ,hρ,hr,hf⟩ := u.flat
  have pos (c) (hc : c ∈ ({1,2,3} : Set ℝ)) : 0 < u.g c :=
    (hf c hc c ⟨by linarith,by linarith⟩).2
  have h1 := pos 1 (by simp)
  have h2 := pos 2 (by simp)
  have h3 := pos 3 (by simp)
  let e := min d (min (u.g 1) (min (u.g 2) (u.g 3)))
  have he : 0 < e := by unfold e; positivity
  refine ⟨ρ,hρ,hr,hf,e/3,by positivity,?_⟩
  rw [show 3*(e/3) = e by ring]
  have le : e ≤ min (u.g 1) (min (u.g 2) (u.g 3)) := min_le_right _ _
  refine ⟨min_le_left _ _,?_⟩
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  rintro c (rfl|rfl|rfl)
  · exact le.trans (min_le_left _ _)
  · exact (le.trans (min_le_right _ _)).trans (min_le_left _ _)
  · exact (le.trans (min_le_right _ _)).trans (min_le_right _ _)

structure Box extends Base where
  tol : ℝ
  small : 0 < tol
  cap : tol ≤ 1/8

def Test (rev : Bool) (R : Curve) (d : ℝ) (N : ℕ) :=
  ∀ B, Allowed rev B → Both rev B R d N

structure Next (rev : Bool) (u w : Box) (N n : ℕ) : Prop where
  shrink : w.tol ≤ u.tol/2
  tiny : w.tol ≤ u.tol * (u.tol/16 * LineValues.scale N)
  close : ∀ x, |w.g x - u.g x| ≤ u.tol
  energy : (∫ x, (w.v x - u.v x)^2) ≤ u.tol^2
  many : 1/u.tol ≤ N
  count : 0 < n
  size : |(∫ x, u.v x^2)*n/(6*N^3)-1| ≤ u.tol
  robust : ∀ F : ℝ → ℝ, (∀ h a, 0 < h → h ≤ 1 →
    |bias F h a - bias w.g h a| ≤ u.tol/16*LineValues.scale N) →
    Test rev (rough F n) u.tol N

theorem step (rev : Bool) (u : Box) : ∃ w N n, Next rev u w N n := by
  let d := u.tol
  have hd := u.small
  let ε := d/16
  let D := 10/d
  let A := ∫ x, u.v x^2
  have hA : 0 < A := u.toBase.energy
  have he : 0 < ε := by unfold ε d; positivity
  have hD : 0 < D := by unfold D d; positivity
  obtain ⟨ρ,hρ,hr,hf,τ,hτ,hτ',hp⟩ := sizes u.toBase hd
  obtain ⟨κ,hκ,T,hT,hw⟩ := waves rev ρ τ D ε hρ hr hτ hD he
  obtain ⟨η,hη,hη',hl⟩ := lens ρ τ (20*D) ε (min κ (1/8)) hρ hr hτ (by positivity) he
    (by positivity)
  obtain ⟨C,_,hc⟩ := rough_base u.smooth hA
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  obtain ⟨N,hw,hl,hg,hn,h1,h2,h3,h4⟩ := (hw.and (hl.and
    ((geometry hA hD hd u.cap he hη hT).and ((eventually_ge_atTop 3).and
    ((ht.eventually_ge_atTop (1/d)).and ((ht.eventually_ge_atTop ((C/ε)^2)).and
    ((ht.eventually_ge_atTop (3/ρ)).and (ht.eventually_ge_atTop (A/d))))))))).exists
  have hn' : 0 < N := by omega
  have hn0 : 0 < (N:ℝ) := by positivity
  have hsc := LineValues.scale_pos hg.pos
  obtain ⟨r,r',s,s',hrs,hss,wv⟩ := hw
  obtain ⟨t,t',hts,ln⟩ := hl
  let p := fun x => if rev then t x else 0
  let q := fun x => if rev then t' x else 0
  have tp : Piece 1 ρ τ p q := by
    cases rev
    · exact Piece.zero hτ
    · exact hts
  obtain ⟨b,hb,hb',ha⟩ := u.toBase.add hρ hr hf hτ hp tp hrs hss
  let w : Box := ⟨b,min (u.tol/2) (u.tol*(ε*LineValues.scale N)),by positivity,
    (min_le_left _ _).trans (by linarith [u.cap])⟩
  refine ⟨w,N,Values.size A N,min_le_left _ _,min_le_right _ _,fun x => (hb x).trans hτ',
    hb'.trans (by gcongr),h1,?_,?_,?_⟩
  · exact_mod_cast (show (0:ℝ) < Values.size A N from
      lt_of_lt_of_le (by positivity) (Values.size_bounds hA hn').1)
  · refine (Values.size_near hA hn').trans ?_
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hd] at h4
    nlinarith
  · intro F hF B hB
    have H := pattern hB hg.pos hD he hη hκ hη' wv ln
    let Z := A/(4*N^2) + (∫ x, p x^2) + (∫ x, r x^2) + (∫ x, s x^2)
    refine hg.both (ε := ε) (C := Z) hB hA hd u.cap rfl rfl H ?_
    rintro ⟨h,a⟩ _ (hh : Win N h)
    have hh' : h ≤ ρ/2 := (hh.le hn').trans (by
      rw [div_le_iff₀ hn0]
      rw [div_le_iff₀ hρ] at h3
      linarith)
    have e : (if rev then proj t h a else 0) = proj p h a := by
      cases rev
      · simp [p,proj,bias,avg,mass]
      · rfl
    have h0 := abs_le.mp ((hc N h a hg.pos hh).trans (err_small he hn h2))
    have h5 := abs_le.mp (hF h a hh.1 (by linarith))
    change -_ ≤ bias F h a - bias b.g h a ∧ bias F h a - bias b.g h a ≤ ε*_ at h5
    rw [ha h a hh.1 hh'] at h5
    dsimp only [applyLens]
    rw [e]
    dsimp only [proj,excess,Z,rough]
    change -_ ≤ rough u.g (Values.size A N) h a - lead A N h ∧
      rough u.g (Values.size A N) h a - lead A N h ≤ ε*_ at h0
    unfold rough at h0
    change -(ε*_) ≤ _ ∧ _ ≤ _ at h5
    change _ ≤ 2 * ε * LineValues.scale N
    rw [abs_le]
    constructor <;> linarith only [h0.1,h0.2,h5.1,h5.2]

end OracleCount.RegularSecond.Split
