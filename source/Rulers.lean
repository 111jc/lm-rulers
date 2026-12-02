import Rulers.Coordinates
import Rulers.Penalty
import Rulers.Fixed
import Rulers.Certificates.Q003to032
import Rulers.Certificates.Q033to047
import Rulers.Certificates.Q048to060
import Rulers.Certificates.Q061to070
import Rulers.Certificates.Q071to078
import Rulers.Certificates.Q079to085
import Rulers.Certificates.Q086to091
import Rulers.Certificates.Q092to096
import Rulers.Certificates.Q097to101

namespace LMRuler

theorem all_shells (q : Nat) (hmin : 3 ≤ q) (hmax : q ≤ 101) : Shell q := by
  by_cases h32 : q ≤ 32
  · exact range3_32 q (by omega) h32
  by_cases h47 : q ≤ 47
  · exact range33_47 q (by omega) h47
  by_cases h60 : q ≤ 60
  · exact range48_60 q (by omega) h60
  by_cases h70 : q ≤ 70
  · exact range61_70 q (by omega) h70
  by_cases h78 : q ≤ 78
  · exact range71_78 q (by omega) h78
  by_cases h85 : q ≤ 85
  · exact range79_85 q (by omega) h85
  by_cases h91 : q ≤ 91
  · exact range86_91 q (by omega) h91
  by_cases h96 : q ≤ 96
  · exact range92_96 q (by omega) h96
  exact range97_101 q (by omega) hmax

theorem symmetric_profile_5002 (n : Nat) (h : 1 ≤ n) (hh : n ≤ 5002) :
    SymMinimum n (prediction n) := combine_shells all_shells n h hh

theorem coordinate_profile_5002 (n : Nat) (h : 1 ≤ n) (hh : n ≤ 5002) :
    Coordinates n (prediction n) ∧ ∀ D, Coordinates n D → prediction n ≤ D := by
  have hm := symmetric_profile_5002 n h hh
  refine ⟨(coordinates_iff _ _).mpr hm.1,?_⟩
  intro D hd
  obtain ⟨g,hl,hs,hn,rfl⟩ := (coordinates_iff _ _).mp hd
  exact hm.2 g hl hs hn

set_option maxRecDepth 20000 in
theorem endpoint_5002 : SymMinimum 5002 340852 :=
  shell101 2500 1 (by decide +kernel) (by decide +kernel) (by decide)

#print axioms symmetry_at_greedy_bound
#print axioms fixed_word_classification
#print axioms fixed_optima_of_attainment
#print axioms symmetric_lower
#print axioms prediction_lower
#print axioms reflection_penalty
#print axioms geometric_symmetry_iff
#print axioms symmetric_profile_5002
#print axioms coordinate_profile_5002
#print axioms endpoint_5002

end LMRuler
