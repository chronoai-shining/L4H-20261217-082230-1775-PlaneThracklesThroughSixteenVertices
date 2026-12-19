import Target
import OutgoingTangents
import ShortChords
import FiniteArcIsolation
import LocalCircle

namespace IsolatedVertexDisks

open Set OutgoingTangents ShortChords AnchoredRotation LocalCircle

variable {n m : ℕ} {points : Fin n → P30} {tail head : Fin m → Fin n}
variable {curves : Fin m → ℝ → P30}

theorem curve_hits_vertex_at_endpoint (h : drawing30 points tail head curves)
    {e : Fin m} {v : Fin n} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (heq : curves e t = points v) :
    (t = 0 ∧ tail e = v) ∨ (t = 1 ∧ head e = v) := by
  by_cases h0 : t = 0
  · exact Or.inl ⟨h0, h.1 ((h.2.2.2.1 e).1.symm.trans (h0 ▸ heq))⟩
  by_cases h1 : t = 1
  · exact Or.inr ⟨h1, h.1 ((h.2.2.2.1 e).2.1.symm.trans (h1 ▸ heq))⟩
  exact False.elim ((h.2.2.2.1 e).2.2.2.2.2 t
    ⟨lt_of_le_of_ne ht.1 (fun he => h0 he.symm), lt_of_le_of_ne ht.2 h1⟩ v heq)

theorem localArc_hits_center (h : drawing30 points tail head curves)
    {e : Fin m} {v : Fin n} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (heq : localArc tail curves v e t = points v) :
    incident tail head v e ∧ t = 0 := by
  by_cases htail : tail e = v
  · have hc : curves e t = points v := by simpa [localArc, htail] using heq
    refine ⟨Or.inl htail, ?_⟩
    rcases curve_hits_vertex_at_endpoint h ht hc with ⟨h0, _⟩ | ⟨_, hh⟩
    · exact h0
    · exact False.elim ((h.2.1 e).ne (htail.trans hh.symm))
  · have hc : curves e (1-t) = points v := by simpa [localArc, htail] using heq
    have hreversed : 1-t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    rcases curve_hits_vertex_at_endpoint h hreversed hc with ⟨_, hh⟩ | ⟨h1, hh⟩
    · exact False.elim (htail hh)
    · exact ⟨Or.inr hh, by linarith⟩

theorem exists_vertex_ball (h : drawing30 points tail head curves) (v : Fin n)
    {cutoff : ℝ} (hcutoff : 0 < cutoff) :
    ∃ ε > 0, (∀ w : Fin n, w ≠ v → points w ∉ Metric.ball (points v) ε) ∧
      ∀ e : Fin m, ∀ t ∈ Icc (0 : ℝ) 1,
        localArc tail curves v e t ∈ Metric.ball (points v) ε →
        incident tail head v e ∧ t < cutoff := by
  classical
  let window (e : Fin m) := if incident tail head v e then Iio cutoff else ∅
  let others : {w : Fin n // w ≠ v} → P30 := fun w => points w
  have hopen (e : Fin m) : IsOpen (window e) := by
    by_cases he : incident tail head v e <;> simp [window, he, isOpen_Iio]
  have hfar (e : Fin m) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hout : t ∉ window e) :
      localArc tail curves v e t ≠ points v := by
    intro heq
    obtain ⟨he, ht0⟩ := localArc_hits_center h ht heq
    apply hout
    simp [window, he, ht0, hcutoff]
  obtain ⟨ε, hε, hvertices, harcs⟩ := FiniteArcIsolation.exists_isolation
    (localArc tail curves v) others window (points v)
    (fun e => (localArc_regular_smooth h v e).1.continuous)
    hopen hfar (fun w hw => w.property (h.1 hw))
  refine ⟨ε, hε, fun w hw => hvertices ⟨w, hw⟩, ?_⟩
  intro e t ht hball
  have hwin := harcs e t ht hball
  by_cases he : incident tail head v e
  · exact ⟨he, by simpa [window, he] using hwin⟩
  · simp [window, he] at hwin

theorem metric_ball_of_squaredRadius_lt {x p : P30} {ε : ℝ} (hε : 0 < ε)
    (h : dot (x-p) (x-p) < ε^2) : x ∈ Metric.ball p ε := by
  change (x.1-p.1)*(x.1-p.1) + (x.2-p.2)*(x.2-p.2) < ε^2 at h
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  constructor
  · rw [Real.dist_eq, abs_lt]
    constructor <;> nlinarith [sq_nonneg (x.2-p.2)]
  · rw [Real.dist_eq, abs_lt]
    constructor <;> nlinarith [sq_nonneg (x.1-p.1)]


/-- A small Euclidean disk contains only the vertex and the initial pieces of its incident arcs. -/
theorem exists_isolated_squared_disk (h : drawing30 points tail head curves) (v : Fin n)
    {cutoff : ℝ} (hcutoff : 0 < cutoff) :
    ∃ ρ > 0,
      (∀ w : Fin n, w ≠ v → ρ ≤ dot (points w - points v) (points w - points v)) ∧
      ∀ e : Fin m, ∀ t ∈ Icc (0 : ℝ) 1,
        dot (localArc tail curves v e t - points v) (localArc tail curves v e t - points v) < ρ →
        incident tail head v e ∧ t < cutoff := by
  obtain ⟨ε, hε, hvertices, harcs⟩ := exists_vertex_ball h v hcutoff
  refine ⟨ε^2, by positivity, ?_, ?_⟩
  · intro w hw
    exact le_of_not_gt (fun hdist => hvertices w hw (metric_ball_of_squaredRadius_lt hε hdist))
  · intro e t ht hdist
    exact harcs e t ht (metric_ball_of_squaredRadius_lt hε hdist)


/-- The small circles realizing a vertex rotation can be chosen inside an isolated disk. -/
theorem isolated_circles_preserve_rotation (h : drawing30 points tail head curves) (v : Fin n)
    {cutoff : ℝ} (hcutoff : 0 < cutoff) :
    ∃ ρ > 0, ∀ r ∈ Ioo (0 : ℝ) ρ, ∃ time : Fin m → ℝ,
      (∀ w : Fin n, w ≠ v → r < dot (points w - points v) (points w - points v)) ∧
      (∀ e : Fin m, ∀ t ∈ Icc (0 : ℝ) 1,
        dot (localArc tail curves v e t - points v) (localArc tail curves v e t - points v) ≤ r →
        incident tail head v e ∧ t < cutoff) ∧
      (∀ e, incident tail head v e →
        time e ∈ Ioo (0 : ℝ) 1 ∧
        squaredRadius (localArc tail curves v e) (time e) = r ∧
        ∀ u ∈ Icc (0 : ℝ) 1, squaredRadius (localArc tail curves v e) u = r → u = time e) ∧
      ∀ a b c, incident tail head v a → incident tail head v b → incident tail head v c →
        a ≠ b → a ≠ c → b ≠ c →
        (relativeAngle (chord tail curves v a (time a)) (chord tail curves v b (time b)) <
          relativeAngle (chord tail curves v a (time a)) (chord tail curves v c (time c)) ↔
        relativeAngle (outgoing tail curves v a) (outgoing tail curves v b) <
          relativeAngle (outgoing tail curves v a) (outgoing tail curves v c)) := by
  obtain ⟨isolated, hIsolatedPos, hVertices, hArcs⟩ := exists_isolated_squared_disk h v hcutoff
  obtain ⟨ordered, hOrderedPos, hOrdered⟩ := circle_hits_preserve_rotation h v
  refine ⟨min isolated ordered, lt_min hIsolatedPos hOrderedPos, ?_⟩
  intro r hr
  have hrIsolated := hr.2.trans_le (min_le_left _ _)
  have hrOrdered := hr.2.trans_le (min_le_right _ _)
  obtain ⟨time, hTime, hRotation⟩ := hOrdered r ⟨hr.1, hrOrdered⟩
  exact ⟨time, fun w hw => hrIsolated.trans_le (hVertices w hw),
    fun e t ht hd => hArcs e t ht (hd.trans_lt hrIsolated), hTime, hRotation⟩

end IsolatedVertexDisks

#print axioms IsolatedVertexDisks.exists_vertex_ball
#print axioms IsolatedVertexDisks.metric_ball_of_squaredRadius_lt
#print axioms IsolatedVertexDisks.exists_isolated_squared_disk
#print axioms IsolatedVertexDisks.isolated_circles_preserve_rotation
