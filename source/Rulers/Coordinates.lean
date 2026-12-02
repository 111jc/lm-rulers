import Rulers.Geometry
import Rulers.Profile

namespace LMRuler

/-- Cost of taking the k smallest half-gaps, one at a time. -/
def greedyHalf : Nat → Nat
  | 0 => 0
  | k+1 => greedyHalf k + level (k+1)

theorem greedy_identity (k : Nat) :
    greedyHalf k + halfAllowance (level k) = level k*k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hu := (level_bounds k).2.2.2
    by_cases ha : k+1 ≤ halfCap (level k+1)
    · have hq : level (k+1) = level k := by rw [level]; simp [ha]
      rw [greedyHalf,hq,Nat.mul_succ]; omega
    · have hq : level (k+1) = level k+1 := by rw [level]; simp [ha]
      have he : k=halfCap (level k+1) := by omega
      rw [greedyHalf,hq,halfAllowance,Nat.mul_succ,Nat.succ_mul]
      omega

theorem prediction_greedy (n : Nat) :
    prediction n = 2*greedyHalf ((n-1)/2) + 2*((n-1)%2) := by
  have hh := greedy_identity ((n-1)/2)
  dsimp [prediction]
  omega

theorem prediction_lower {g : List Nat} (h : LM g) (hs : g.reverse=g) :
    prediction (g.length+1) ≤ g.sum := by
  have hh := symmetric_lower h hs (level (g.length/2))
  have he := greedy_identity (g.length/2)
  rw [prediction_greedy]
  simp only [Nat.add_sub_cancel]
  omega

/-- The definition on actual sorted coordinates, including both endpoints. -/
def Coordinates (n D : Nat) : Prop :=
  ∃ tail : List Nat,
    (0::tail).Pairwise (· < ·) ∧ (0::tail).length=n ∧ (0::tail).getLast?=some D ∧
    (0::tail).reverse.map (fun x => D-x) = 0::tail ∧
    ∀ d, 0<d → pairCount (0::tail) d < d

theorem coordinates_iff (n D : Nat) : Coordinates n D ↔
    ∃ g : List Nat, LM g ∧ g.reverse=g ∧ g.length+1=n ∧ g.sum=D := by
  constructor
  · rintro ⟨tail, hlt, hn, hd, hs, hc⟩
    obtain ⟨g, hp, he⟩ := marks_complete 0 tail hlt
    rw [← he] at hn hd hs hc
    simp only [marks_length] at hn
    simp only [marks_last, Nat.zero_add, Option.some.injEq] at hd
    rw [← hd] at hs
    exact ⟨g,⟨hp, fun d h => by simpa [pairCount_marks] using hc d h⟩,
      (geometric_symmetry_iff g).mp hs,hn,hd⟩
  · rintro ⟨g,hl,hs,hn,rfl⟩
    have he : 0::(marks 0 g).tail = marks 0 g := by cases g <;> rfl
    refine ⟨(marks 0 g).tail,?_⟩
    rw [he]
    exact ⟨marks_strict g 0 hl.1, (marks_length 0 g).trans hn, by simp [marks_last],
      (geometric_symmetry_iff g).mpr hs,fun d h => by simpa [pairCount_marks] using hl.2 d h⟩

end LMRuler
