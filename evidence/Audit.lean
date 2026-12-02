import Rulers

namespace IndependentAudit
open LMRuler

private theorem smallStep (n k d : Nat) (hd : d < n) :
    reps (List.replicate k n) d = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, reps, start, Nat.not_le.mpr hd, ih]

/-- Symmetric feasible coordinate sets exist at every positive size. -/
theorem progression_exists (n : Nat) (hn : 0 < n) : Coordinates n ((n-1)*n) := by
  apply (coordinates_iff _ _).mpr
  let g := List.replicate (n-1) n
  have hl : LM g := by
    constructor
    · intro a ha
      have he : a=n := List.eq_of_mem_replicate ha
      omega
    · intro d hd
      by_cases hh : d<n
      · simpa only [g,smallStep n (n-1) d hh] using hd
      · have hb := reps_le_length g d
        have he : g.length = n-1 := by simp [g]
        omega
  exact ⟨g, hl, by simp [g], by simp [g]; omega, by simp [g]⟩

theorem endpoint_on_marks :
    Coordinates 5002 340852 ∧ ∀ D, D < 340852 → ¬Coordinates 5002 D := by
  constructor
  · exact (coordinates_iff _ _).mpr endpoint_5002.1
  · intro D hD h
    obtain ⟨g,hg,hp,hn,hs⟩ := (coordinates_iff _ _).mp h
    have hh := endpoint_5002.2 g hg hp hn
    omega

#print axioms progression_exists
#print axioms endpoint_on_marks
end IndependentAudit

