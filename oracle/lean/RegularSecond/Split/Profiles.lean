module
public import RegularSecond.Split.Pattern

/-! # Two risk profiles for one density at one sample size -/

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
noncomputable section
@[expose] public section
namespace OracleCount.RegularSecond.Split
open LineFormula LineValues
variable {f v : ℝ → ℝ} {Ω : Set ℝ} {h a w b δ : ℝ} {j : ℤ} {n : ℕ}

variable {A D d ε η κ T : ℝ} {rev : Bool} {B : Family} {N : ℕ} {P L R : Curve}

theorem Allowed.int (hb : Allowed rev B) : integerGrids ⊆ B := by
  rintro _ ⟨m,hm,rfl⟩
  exact hb.1 ⟨by dsimp; positivity,rfl⟩

theorem Allowed.sub (hb : Allowed rev B) :
    narrow rev B ⊆ B ∧ wide rev B ⊆ B := by
  cases rev
  · exact ⟨Subset.rfl,hb.int⟩
  · exact ⟨hb.int,Subset.rfl⟩

theorem point_mem (hb : Allowed rev B) {m : ℕ} (h : 0 < m) :
    (point m (offset rev),0) ∈ narrow rev B ∧ (point m (offset (!rev)),0) ∈ wide rev B := by
  have hf : (point m (1/2),0) ∈ B := hb.1 ⟨by dsimp [point]; positivity,rfl⟩
  have hi : (point m 0,0) ∈ integerGrids := ⟨m,h,by simp [point]⟩
  cases rev
  · exact ⟨hf,hi⟩
  · exact ⟨hi,hf⟩

private theorem off (r : Bool) : offset r ∈ Ico (0:ℝ) 1 := by
  cases r <;> norm_num [offset]

set_option maxHeartbeats 800000 in
theorem Geometry.both {C : ℝ} (hB : Allowed rev B)
    (hA : 0 < A) (hd : 0 < d) (hd' : d ≤ 1/8)
    (hD : D = 10/d) (he : ε = d/16) (hg : Geometry N A D d η ε T)
    (hp : Pattern rev B N D ε η T P)
    (hR : ∀ G ∈ B, Core N G →
      |R G.1 G.2 - (C + excess A N G.1 - P G.1 G.2)| ≤ 2*ε*LineValues.scale N) :
    Both rev B R d N := by
  have hn := hg.pos
  have hn0 : 0 < N := by omega
  set s := LineValues.scale N
  have hs : 0 < s := LineValues.scale_pos hn
  have hu : 0 < s/d := by positivity
  have hv : 0 < d*s := by positivity
  have hv' : d*s ≤ s/d := le_trans (mul_le_of_le_one_left hs.le (by linarith))
    (le_div_self hs.le hd (by linarith))
  have hD' : D*s = 10*(s/d) := by rw [hD]; ring
  have he' : ε*s = (d*s)/16 := by rw [he];ring
  have hf : 0 ≤ bonus rev D * s := by
    cases rev <;> simp [bonus] <;> linarith only [hu,hD']
  obtain ⟨U,hu1,hu2,hu3⟩ := hg.inner
  obtain ⟨V,hv1,hv2⟩ := hg.outer
  obtain ⟨W,hw1,hw2⟩ := hg.tiny
  have pos (G : ℝ × ℝ) (h : Core N G) : 0 ≤ excess A N G.1 :=
    sub_nonneg.mpr (lead_ge hA hn0 h.1)
  have far (G) (hb : G ∈ B) (h : Core N G)
      (hx : ¬excess A N G.1 ≤ 100*D*s) : C + s/d ≤ R G.1 G.2 := by
    linarith only [hu,hv',he',hD',hp.top _ hb h,(abs_le.mp (hR G hb h)).1, hx]
  have all (G) (hb : G ∈ wide rev B) (h : Core N G) :
      C - bonus rev D * s - d*s ≤ R G.1 G.2 := by
    have b := hB.sub.2 hb
    by_cases hx : excess A N G.1 ≤ 100*D*s
    · linarith only [he',hv,(abs_le.mp (hR G b h)).1,pos _ h,
        hp.upper _ hb h (hv2 _ h hx).1]
    · linarith only [hu,hv,hf,far _ b h hx]
  have many (m) (hm : m ∈ U) : ∃ G ∈ wide rev B, Core N G ∧
      (m:ℝ) ≤ 1/G.1 ∧ 1/G.1 < m+1 ∧ R G.1 G.2 ≤ C - bonus rev D*s + d*s := by
    let z := offset (!rev)
    have hz : z ∈ Ico (0:ℝ) 1 := off _
    obtain ⟨h,ha,hx⟩ := (hu3 m hm).2 z ⟨hz.1,hz.2.le⟩
    have hm' := (point_mem hB (hu3 _ hm).1).2
    refine ⟨_,hm',h,?_,?_,?_⟩
    · dsimp [point];rw [one_div_one_div];exact le_add_of_nonneg_right hz.1
    · dsimp [point];rw [one_div_one_div];exact add_lt_add_right hz.2 _
    · have e := (abs_le.mp (hR _ (hB.sub.2 hm') h)).2
      have k := hp.lower m h ha
      dsimp only at e ⊢
      unfold z at hx
      linarith only [he',hv,e,k,hx]
  have broad : Broad (wide rev B) R d N := by
    refine ⟨C-bonus rev D*s, all, ⟨U,hu2,many⟩, V,hv1,fun G hb h ho => ?_⟩
    have hx : ¬excess A N G.1 ≤ 100*D*s := fun hx => by
      obtain ⟨m,hm,hm'⟩ := (hv2 _ h hx).2
      exact ho m hm hm'
    linarith only [hf,far _ (hB.sub.2 hb) h hx]
  obtain ⟨h0,_,hx0⟩ := (hu3 _ hu1).2 (offset rev) ⟨(off rev).1,(off rev).2.le⟩
  have hb0 := (point_mem hB hn0).1
  have ref : R (point N (offset rev)) 0 ≤ C - 7*D*s + 3*ε*s := by
    have e := (abs_le.mp (hR _ (hB.sub.1 hb0) h0)).2
    dsimp only at e
    linarith only [e,hx0,hp.focus]
  refine ⟨?_,⟨_,hb0,h0,W,hw1,?_⟩,broad⟩
  · cases rev
    · refine ⟨_,hb0,h0,fun G hb h => ?_⟩
      have e := all _ hb h
      simp only [bonus,Bool.false_eq_true,ite_false] at e
      dsimp only
      linarith only [hu,hv',he',hD',ref,e]
    · obtain ⟨F,hb,h,_,_,hr⟩ := many _ hu1
      simp only [bonus,ite_true] at hr
      refine ⟨F,hb,h,fun G b k => ?_⟩
      by_cases hx : excess A N G.1 ≤ 100*D*s
      · linarith only [hu,hv',he',hD',hr,pos _ k,hp.integer _ b k (hv2 _ k hx).1,
          (abs_le.mp (hR _ (hB.int b) k)).1]
      · linarith only [hu,hv',hD',hr,far _ (hB.int b) k hx]
  · intro G hb h ho
    dsimp only
    have ht : T ≤ |1/G.1-N| := le_of_not_ge fun hc => by
      obtain ⟨m,hm,hm'⟩ := hw2 _ h hc
      exact ho m hm hm'
    by_cases hx : excess A N G.1 ≤ 100*D*s
    · linarith only [hu,hv',he',hD',ref,pos _ h,hp.quiet _ hb h (hv2 _ h hx).1 ht,
        (abs_le.mp (hR _ (hB.sub.1 hb) h)).1]
    · linarith only [hu,hv',he',hD',ref,far _ (hB.sub.1 hb) h hx]

end OracleCount.RegularSecond.Split
