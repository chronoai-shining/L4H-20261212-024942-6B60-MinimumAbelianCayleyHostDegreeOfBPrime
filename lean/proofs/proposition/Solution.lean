import Target
import FirstStepReduction
import PadDegree
import DegreeSeven
import TwoPairsBranch0
import Profile2Branch2
import Profile3Branch0

open CayleyRelations CayleySearch CayleyFrontier

theorem bPrimeExactMinimumSeven :
    bPrimeHasHostOfDegree 7 ∧ ∀ degree, bPrimeHasHostOfDegree degree → 7 ≤ degree := by
  have noSix : ¬ bPrimeHasHostOfDegree 6 := by
    apply bPrimeNoSix_of_firstWingCertificates
    · intro A group p t allowed index indexZero model ordered
      rcases allowed with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have equal : index = 0 := Fin.ext indexZero
        subst index
        with_unfolding_all exact bPrime_refute_profile_2_0 model ordered
      · have equal : index = 0 := Fin.ext indexZero
        subst index
        with_unfolding_all exact bPrime_refute_profile_3_0 model ordered
    · intro A group p t allowed index indexTwo model ordered
      obtain ⟨rfl,rfl⟩ := allowed
      have equal : index = 2 := Fin.ext indexTwo
      subst index
      with_unfolding_all exact bPrime_refute_profile_2_2 model ordered
  refine ⟨bPrimeDegreeSeven, ?_⟩
  intro degree host
  by_contra! less
  exact noSix (bPrimeDegreeSix_of_le (by omega) host)

theorem wishpool_solution : wishpool_target_prop := by
  exact ⟨7, Or.inr (Or.inl rfl), bPrimeExactMinimumSeven.1, bPrimeExactMinimumSeven.2⟩
