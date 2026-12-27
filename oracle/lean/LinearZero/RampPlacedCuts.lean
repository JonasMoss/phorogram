module

public import LinearZero.RampKnotCoverage

/-! # Matching the grid coordinates emitted by a proposed run -/

noncomputable section
@[expose] public section
namespace LinearZero.GridPath
open Adaptive FreeCuts LossBits
open Scan.Q (Mark real)
open Scan.Q.Bits (common)

variable {n b k t : ℕ} {Y : Fin n → ℚ} {a z : Mark} {x : ℝ}

theorem first_tick (hy : spaced Y 0) (b : ℕ) (i : Fin n) :
    1/(scale b Y:ℝ) ≤ real Y i := by
  have hi := ((spaced_zero.mp hy).1 i).1
  have hq : 0 ≤ Y i := (hy i).1.le
  have hd := scale_pos b Y
  have eq : (tick (scale b Y) (Y i):ℝ)/scale b Y = real Y i :=
    tick_exact hd hq (dvd_mul_of_dvd_right (Finset.dvd_lcm (Finset.mem_univ i)) _)
  rw [← eq] at hi ⊢
  have h : 0 < (tick (scale b Y) (Y i):ℝ) :=
    (div_pos_iff_of_pos_right (by positivity)).mp hi
  have hh : 1 ≤ tick (scale b Y) (Y i) := Nat.succ_le_of_lt (by exact_mod_cast h)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (by positivity)

/-- If the free estimate floors to zero, one tick is still allowed by
every observation. This preserves a leading empty interval. -/
theorem free_start_match (hn : 0 < n) (hy : spaced Y 0) (hx : 0 < x)
    (hc : AccurateCut b Y a z 0 x t) :
    Matches (real Y) b (x,0) (decode (scale b Y) (max 1 t,0)) := by
  have hd := scale_pos b Y
  rcases Nat.eq_zero_or_pos t with rfl|ht
  · have lo : 0 < 1/(scale b Y:ℝ) := by positivity
    have he : |(0:ℝ)-x| ≤ 4*n/Approx.mesh n b := by simpa [decode] using hc.2.2
    have hi := scale_error hn hy b
    have h0 : below (real Y) (1/(scale b Y:ℝ)) = 0 := by
      simp [below,Finset.filter_eq_empty_iff]
      intro i; simpa using first_tick hy b i
    simp only [Matches,Approx.close,decode,max_eq_left (Nat.zero_le 1),Nat.cast_one]
    refine ⟨⟨trivial,abs_le.mpr ⟨?_,?_⟩⟩,⟨h0.le,Nat.zero_le _⟩,fun _ =>
      ⟨fun h => (hx.ne' h).elim,fun _ => lo⟩⟩
    · linarith [(abs_le.mp he).1]
    · rw [show (4:ℝ)*n/Approx.mesh n b = 2*(2*n/Approx.mesh n b) by ring]
      linarith
  rw [max_eq_right ht]
  exact ⟨hc.2,hc.1.2.1,fun _ => ⟨fun h => (hx.ne' h).elim,fun _ => by
    simp only [decode]; positivity⟩⟩

def inner (b : ℕ) (Y : Fin n → ℚ) (a z : Mark) (w : Fin n → ℚ) (cs : List ℕ) :=
  cs.mapIdx fun i k => (cut b Y a z w (i+1) k,k)

theorem inner_match {m : List Knot} {w : Fin n → ℚ}
    (h : ∀ i (hi : i < m.length), 0 < m[i].2 ∧
      AccurateCut b Y a z m[i].2 m[i].1 (cut b Y a z w (i+1) m[i].2)) :
    List.Forall₂ (Matches (real Y) b) m
      ((inner b Y a z w (m.map Prod.snd)).map (decode (scale b Y))) := by
  apply List.forall₂_of_length_eq_of_get (by simp [inner])
  intro i hi _
  simp only [List.get_eq_getElem,inner,List.getElem_map,List.getElem_mapIdx]
  obtain ⟨hp,hc⟩ := h i hi
  exact ⟨hc.2,hc.1.2.1,fun he => (hp.ne' he).elim⟩

theorem place_free (b : ℕ) (Y : Fin n → ℚ) (z : Mark) (cs : List ℕ) (w : Fin n → ℚ) :
    (place b Y ((0,0),z,cs) none w).mid =
      (max 1 (cut b Y (0,0) z w 0 0),0) :: inner b Y (0,0) z w cs := by
  simp [place,inner,cut,tick]

end LinearZero.GridPath
