import Rulers.Symmetry

namespace LMRuler

def centreWord (e : Nat) (s : List Nat) : List Nat :=
  reflectWord (List.replicate e 2) s

theorem centre_symmetric (e : Nat) (s : List Nat) :
    (centreWord e s).reverse = centreWord e s := by
  simp [centreWord, reflectWord, List.append_assoc]

theorem centre_trim (e q full r : Nat) (s : List Nat) (hr : r ≤ full)
    (h : LM (centreWord e (s ++ List.replicate full q))) :
    LM (centreWord e (s ++ List.replicate r q)) := by
  let extra := List.replicate (full-r) q
  have he : s ++ List.replicate full q = (s ++ List.replicate r q) ++ extra := by
    simp [extra, List.append_assoc, show r+(full-r)=full by omega]
  rw [he] at h
  have he' : centreWord e ((s ++ List.replicate r q) ++ extra) =
      extra.reverse ++ (centreWord e (s ++ List.replicate r q) ++ extra) := by
    simp [centreWord, reflectWord, List.append_assoc]
  rw [he'] at h
  exact lm_prefix (lm_suffix h)

def shellOK (q : Nat) (s : List Nat) : Bool :=
  let w := s ++ List.replicate ((q-1)/2) q
  decide (s.length = halfCap q ∧ q*s.length = s.sum + halfAllowance q) &&
    isLM (centreWord 0 w) && isLM (centreWord 1 w)

def Shell (q : Nat) : Prop :=
  ∀ k e, halfCap q ≤ k → k ≤ halfCap (q+1) → e ≤ 1 →
  SymMinimum (2*k+e+1) (2*(q*k-halfAllowance q)+2*e)

theorem shell_sound (q : Nat) (s : List Nat) (h : shellOK q s = true) : Shell q := by
  simp only [shellOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hsize,heq⟩,h0⟩,h1⟩ := h
  intro k e hlo hhi he
  let r := k-s.length
  have hr : r ≤ (q-1)/2 := by simp only [halfCap] at hhi; dsimp [r]; omega
  have hkr : k=s.length+r := by dsimp [r]; omega
  let w := s ++ List.replicate r q
  have hlen : w.length=k := by simp [w,hkr]
  have hsum : w.sum + halfAllowance q = q*k := by
    rw [hkr, Nat.mul_add]
    simp only [w, sum_append_nat, List.sum_replicate_nat]
    rw [Nat.mul_comm r q]; omega
  have hw : LM (centreWord e w) := by
    apply centre_trim e q ((q-1)/2) r s hr
    rcases (show e=0 ∨ e=1 by omega) with rfl | rfl
    · exact isLM_sound h0
    · exact isLM_sound h1
  constructor
  · refine ⟨centreWord e w,hw,centre_symmetric _ _,?_,?_⟩
    · simp [centreWord,reflectWord,hlen]; omega
    · simp [centreWord,reflectWord,List.sum_replicate_nat]; omega
  · intro g hl hs hn
    have hg := symmetric_lower hl hs q
    have hk : g.length/2 = k := by omega
    have hm : g.length%2 = e := by omega
    rw [hk,hm] at hg
    omega

/-- Least cutoff q ≥ 3 whose available slots accommodate k half-gaps. -/
def level : Nat → Nat
  | 0 => 3
  | k+1 =>
    let q := level k
    if k+1 ≤ halfCap (q+1) then q else q+1

theorem level_bounds (k : Nat) : 3 ≤ level k ∧ (k=0 ∨ halfCap (level k) < k) ∧
    halfCap (level k) ≤ k ∧ k ≤ halfCap (level k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [level]
    split
    · exact ⟨ih.1, Or.inr (by omega), by omega, by omega⟩
    · have hh : halfCap (level k+1) < k+1 := by omega
      refine ⟨by omega, Or.inr hh, by omega, ?_⟩
      rw [halfCap]
      omega

theorem halfCap_mono {i j : Nat} (h : i ≤ j) : halfCap i ≤ halfCap j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [halfCap]; omega

def prediction (n : Nat) : Nat :=
  let k := (n-1)/2
  2*(level k*k - halfAllowance (level k)) + 2*((n-1)%2)

theorem combine_shells (hq : ∀ q, 3 ≤ q → q ≤ 101 → Shell q)
    (n : Nat) (hn : 1 ≤ n) (hmax : n ≤ 5002) : SymMinimum n (prediction n) := by
  let k := (n-1)/2
  let e := (n-1)%2
  obtain ⟨h3,hs,hlo,hhi⟩ := level_bounds k
  have h101 : level k ≤ 101 := by
    by_cases h : level k ≤ 101
    · exact h
    have hcap := halfCap_mono (i:=102) (j:=level k) (by omega)
    have hx : halfCap 102 = 2500 := by decide
    rcases hs with hz | hs
    · rw [hz]
      decide
    · have hk : k ≤ 2500 := by dsimp [k]; omega
      omega
  have ht := hq _ h3 h101 k e hlo hhi (by dsimp [e]; omega)
  have he : 2*k+e+1=n := by dsimp [k,e]; omega
  rw [he] at ht
  exact ht

end LMRuler
