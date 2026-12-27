module
public import Penalised.FastFlankCount
import Mathlib.Tactic

/-! Each unchanged side costs at most one extra bin when cut at a knot of the reference partition. See oracle/notes/response-tubes.md, Total count comparison. -/
noncomputable section
@[expose] public section
namespace OracleCount.Penalised.Extreme.Fast.FlankSide
open Real Set PressureGrid PressureGaussian SurvivalMenu SurvivalWindow SurvivalConfidence LongResponse.Interlace RigidityHeight RigidityWinner FlankLocal FlankCount
open scoped Classical

variable {m : ℕ} {G : Grid m} {z w : Vec m} {x y u p : ℝ}

theorem common (hg : Full G) (hx : 0 ≤ x) (hy : y ≤ m*G.step)
    (hs : Same (path G z) (path G w) x y)
    (ha : IsKnot (select G z) x) (hb : IsKnot (select G z) y)
    (hc : IsKnot (select G w) x) (hd : IsKnot (select G w) y) :
    (insideBins (select G w) x y).card = (insideBins (select G z) x y).card :=
  (between hg hx hy hc hd).count ((between hg hx hy ha hb).transfer hs)

theorem left (hg : Full G) (ha : narrow (select G z)) (hb : Qualified G w p)
    (hs : Same (path G z) (path G w) 0 x) (hk : IsKnot (select G z) x) :
    pre (select G w) x ≤ pre (select G z) x + 1 := by
  have hz := FlankLocal.valid hg z
  have hw := FlankLocal.valid hg w
  have tie {v} (hv : v ≤ x) (hh : v ≤ m*G.step) (ha' : IsKnot (select G z) v)
      (hb' : IsKnot (select G w) v) : pre (select G w) v = pre (select G z) v :=
    common hg le_rfl hh (hs.restrict le_rfl hv) (start hz) ha' (start hw) hb'
  refine counts _ _ (fun u => u ≤ x) ?_ le_rfl
  intro u hu hn
  obtain ⟨c,d,he,hd,heq,hstep⟩ := pre_step hw hn
  obtain ⟨hc,hcd,hh⟩ := hw.1.proper _ he
  obtain ⟨hc',hd'⟩ := RigidityShift.endpoints hw he
  change c < d at hcd
  have hcu := hcd.le.trans hd
  refine ⟨c,hcu.trans hu,hstep,?_⟩
  by_cases h₁ : IsKnot (select G z) c
  · have h := tie (hcu.trans hu) (hcd.le.trans hh) h₁ hc'
    exact Or.inl (by rw [hstep,h]; exact Nat.add_le_add_right (pre_mono _ hcu) _)
  by_cases h₂ : IsKnot (select G z) d
  · have h := tie (hd.trans hu) hh h₂ hd'
    exact Or.inl (by rw [heq,h]; exact Nat.le_succ_of_le (pre_mono _ hd))
  obtain ⟨⟨a,b⟩,hf,hac,hcb⟩ := hz.1.covers c ⟨hc,hcd.trans_le hh⟩
  have hlt : a < c := hac.lt_of_ne fun h => h₁ (h ▸ (RigidityShift.endpoints hz hf).1)
  have hbx : b ≤ x := hk _ hf (hlt.trans_le (hcu.trans hu))
  have hbd : b ≤ d := le_of_not_gt (FlankSwap.no_left hg ha hb hs hf he hbx hlt)
  right
  apply Finset.card_lt_card
  refine ⟨inc _ le_rfl hcu,fun hh' => ?_⟩
  have h' := hh' (Finset.mem_filter.mpr ⟨hf,(hz.1.proper _ hf).1,hbd.trans hd⟩)
  exact hcb.not_ge (Finset.mem_filter.mp h').2.2

theorem right (hg : Full G) (ha : narrow (select G z)) (hb : Qualified G w p)
    (hs : Same (path G z) (path G w) x (m*G.step)) (hk : IsKnot (select G z) x) :
    post (select G w) (m*G.step) x ≤ post (select G z) (m*G.step) x + 1 := by
  have hz := FlankLocal.valid hg z
  have hw := FlankLocal.valid hg w
  have tie {v} (hv : x ≤ v) (hh : 0 ≤ v) (ha' : IsKnot (select G z) v)
      (hb' : IsKnot (select G w) v) :
      post (select G w) (m*G.step) v = post (select G z) (m*G.step) v :=
    common hg hh le_rfl (hs.restrict hv le_rfl) ha' (finish hz) hb' (finish hw)
  refine counts _ _ (fun u => x ≤ u) ?_ le_rfl
  intro u hu hn
  obtain ⟨c,d,he,hc,heq,hstep⟩ := post_step hw hn
  obtain ⟨hl,hcd,hh⟩ := hw.1.proper _ he
  obtain ⟨hc',hd'⟩ := RigidityShift.endpoints hw he
  change c < d at hcd
  have hud := hc.trans hcd.le
  refine ⟨d,hu.trans hud,hstep,?_⟩
  by_cases h₁ : IsKnot (select G z) d
  · have h := tie (hu.trans hud) (hl.trans hcd.le) h₁ hd'
    exact Or.inl (by rw [hstep,h]; exact Nat.add_le_add_right (post_anti _ _ hud) _)
  by_cases h₂ : IsKnot (select G z) c
  · have h := tie (hu.trans hc) hl h₂ hc'
    exact Or.inl (by rw [heq,h]; exact Nat.le_succ_of_le (post_anti _ _ hc))
  obtain ⟨⟨a,b⟩,hf,hac,hcb⟩ := hz.1.covers c ⟨hl,hcd.trans_le hh⟩
  have hlt : a < c := hac.lt_of_ne fun h => h₂ (h ▸ (RigidityShift.endpoints hz hf).1)
  have hxa : x ≤ a := le_of_not_gt fun h => hcb.not_ge ((hk _ hf h).trans (hu.trans hc))
  have hbd : b < d := (le_of_not_gt (FlankSwap.no_right hg ha hb hs hf he hxa hlt)).lt_of_ne
    fun h => h₁ (h ▸ (RigidityShift.endpoints hz hf).2)
  obtain ⟨v,hv⟩ := FlankGain.following hz (RigidityShift.endpoints hz hf).2
    (hl.trans hcb.le) (hbd.trans_le hh)
  right
  apply Finset.card_lt_card
  refine ⟨inc _ hud le_rfl,fun hh' => ?_⟩
  have h' := hh' (Finset.mem_filter.mpr ⟨hv,hc.trans hcb.le,(hz.1.proper _ hv).2.2⟩)
  exact hbd.not_ge (Finset.mem_filter.mp h').2.1

end OracleCount.Penalised.Extreme.Fast.FlankSide
