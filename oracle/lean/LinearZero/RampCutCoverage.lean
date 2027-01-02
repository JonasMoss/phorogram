module

public import LinearZero.RampProjection

/-! # Cut accuracy from exact suffix identities -/

noncomputable section
@[expose] public section
namespace LinearZero.GridPath
open FreeCuts Adaptive Scan.Q Cone.Graph LossBits

variable {n b i k : ℕ} {Y : Fin n → ℚ} {a z : Mark} {x : ℝ}

def suffixSet (n i : ℕ) := ((List.finRange n).drop i).toFinset

theorem suffix_eq (w : Fin n → ℚ) (i : ℕ) :
    ((List.ofFn w).drop i).sum = ∑ j ∈ suffixSet n i, w j := by
  rw [List.ofFn_eq_map,← List.map_drop,suffixSet,
    List.sum_toFinset w (List.nodup_finRange n).drop]

/-- The coordinate used by both the interior map and the free start. -/
def cut (b : ℕ) (Y : Fin n → ℚ) (a z : Mark) (w : Fin n → ℚ) (i k : ℕ) :=
  project Y (scale b Y) a z k (z.1 - ((List.ofFn w).drop i).sum)

def AccurateCut (b : ℕ) (Y : Fin n → ℚ) (a z : Mark) (k : ℕ) (x : ℝ) (t : ℕ) :=
  (t:ℝ)/scale b Y ∈ Run.locus (real Y) (knot a) (knot z) k ∧
    Approx.close (4*n/Approx.mesh n b) (x,k) (LossBits.decode (scale b Y) (t,k))

theorem cut_spec (hn : 0 < n) (hy : spaced Y 0)
    (ha : a ∈ vertices Y) (hz : z ∈ vertices Y)
    (hx : x ∈ Run.locus (real Y) (knot a) (knot z) k)
    {w : Fin n → ℚ} {s : ℝ} (he : (z.1:ℝ) - x = s)
    (hw : |((∑ j ∈ suffixSet n i, w j : ℚ):ℝ) - s| ≤ 2*n/Approx.mesh n b) :
    AccurateCut b Y a z k x (cut b Y a z w i k) := by
  have h := project_spec (b := b) hn hy ha hz (q := z.1 - ((List.ofFn w).drop i).sum) hx
    (by rw [suffix_eq,Rat.cast_sub,sub_right_comm,he,abs_sub_comm]; exact hw)
  exact ⟨h.1,rfl,h.2⟩

theorem anchored_cut (hn : 0 < n) (hy : spaced Y 0)
    (ha : a ∈ vertices Y) (hz : z ∈ vertices Y)
    (hx : x ∈ Run.locus (real Y) (knot a) (knot z) k)
    (d : Approx.Data n) {u : ℝ} {L : ℚ} (hu : u ∈ Set.Icc (Approx.Run.base n) 25)
    (hl : d.real.len u = L)
    (he : (z.1:ℝ) - x = ∑ j ∈ suffixSet n i, d.real.exactWidth u j) (b : ℕ) :
    AccurateCut b Y a z k x (cut b Y a z (d.widths b L) i k) :=
  cut_spec hn hy ha hz hx he (d.certified hn b L hu hl _)

theorem free_cut (hn : 0 < n) (hy : spaced Y 0)
    (ha : a ∈ vertices Y) (hz : z ∈ vertices Y)
    (hx : x ∈ Run.locus (real Y) (knot a) (knot z) k)
    (d : Approx.Data n) (u : ℚ)
    (he : (z.1:ℝ) - x = ∑ j ∈ suffixSet n i, d.real.exactWidth u j) (b : ℕ) :
    AccurateCut b Y a z k x (cut b Y a z (d.width b u) i k) := by
  apply cut_spec hn hy ha hz hx he
  obtain ⟨lo,hi⟩ := d.free hn b u (suffixSet n i)
  rw [abs_sub_comm,abs_of_nonneg lo]
  exact hi.trans (by rw [mul_div_assoc]; linarith)

/-- Once the filtered path tracks an optimum knot by knot, its loss
automatically satisfies the solver contract. -/
def Tracks (G : Builder n) : Prop :=
  ∀ b Y, spaced Y 0 → ∃ r P, Walk (arcs G b Y) r ∧ r.last = (scale b Y,n) ∧
    IsOptimal ramp (real Y) P ∧ List.Forall₂ (Approx.close (4*n/Approx.mesh n b))
      P (r.knots.map (LossBits.decode (scale b Y)))

theorem covers_of_tracks (hn : 0 < n) {G : Builder n} (ht : Tracks G) : Covers G := by
  intro b Y hy
  obtain ⟨r,P,hr,he,hP,hc⟩ := ht b Y hy
  have g := good hn hy G b
  have hp := hr.partition g he
  have h := (Approx.certified hn hP hp b hc).2.2
  refine ⟨r,hr,he,?_⟩
  rw [GapIntegral.value_eq (spaced_zero.mp hy).2 hP,tol_real,value]
  linarith

end LinearZero.GridPath
