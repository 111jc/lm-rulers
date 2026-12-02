import Rulers.Symmetry

namespace LMRuler

theorem capacity_split (q : Nat) :
    capacity q = 2*halfCap q + (q-1)/2 := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [capacity, halfCap]
    omega

theorem allowance_split (q : Nat) :
    allowance q = 2*halfAllowance q + halfCap (q+1) := by
  induction q with
  | zero => decide
  | succ q ih =>
    have he : halfCap (q+1+1) = halfCap (q+1) + (q+1-1)/2 := rfl
    rw [allowance, halfAllowance, capacity_split, ih, he]
    omega

theorem slot_formulas (s : Nat) :
    halfCap (2*s+2) = s*s ∧ halfCap (2*s+3) = s*(s+1) := by
  induction s with
  | zero => decide
  | succ s ih =>
    have h1 : halfCap (2*s+3+1) = (s+1)*(s+1) := by
      rw [halfCap, ih.2, Nat.succ_mul s (s+1)]; omega
    have h2 : halfCap (2*s+3+1+1) = (s+1)*(s+1+1) := by
      rw [halfCap, h1, Nat.mul_succ (s+1) (s+1)]; omega
    simpa only [Nat.mul_succ, Nat.add_assoc, Nat.reduceAdd] using And.intro h1 h2

/-- Extra lower bound over the ordinary supporting line at any cutoff q ≥ 2. -/
theorem reflection_penalty {g : List Nat} (h : LM g) (hs : g.reverse=g)
    (q : Nat) (hq : 2 ≤ q) :
    q*g.length + halfCap (q+1) ≤ g.sum + allowance q + (q-2)*(g.length%2) := by
  have hl := symmetric_lower h hs q
  have hm : q*g.length = 2*(q*(g.length/2))+q*(g.length%2) := by
    have hh : g.length=2*(g.length/2)+g.length%2 := by omega
    conv => lhs; rw [hh, Nat.mul_add]; rw [Nat.mul_left_comm]
  rw [allowance_split, hm]
  rcases (show g.length%2=0 ∨ g.length%2=1 by omega) with he | he <;>
    simp only [he, Nat.mul_zero, Nat.mul_one] at hl ⊢ <;> omega

end LMRuler
