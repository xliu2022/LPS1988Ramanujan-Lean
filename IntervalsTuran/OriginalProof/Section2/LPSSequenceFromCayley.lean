module

public import IntervalsTuran.OriginalProof.Section2.LPSFamily

/-! # The prime-sequence family from the fixed-degree LPS Cayley theorem -/

@[expose] public section

namespace IntervalsTuran.OriginalProof.Section2.LPS

/-- Apply the fixed-degree Cayley theorem to the selected roots at each
prime of the progression and assemble the smooth spectral family. -/
theorem sequence_spectral_and_generation_of_cayley
    (h : ∀ (q : ℕ) [Fact q.Prime] (hq : 137 < q) (_ : q % 4 = 1) (D : RootData q),
      (cayley q hq D).HasZeroSumBound (2 * Real.sqrt 137) ∧
        Subgroup.closure (generators q hq D : Set (PSL2 q)) = ⊤) :
    SequenceZeroSumBound ∧ SequenceGenerates ∧ Nonempty Spectral.SmoothSpectralFamily := by
  have hseq (j : ℕ) :
      (sequenceGraph j).HasZeroSumBound (2 * Real.sqrt 137) ∧
        Subgroup.closure ((sequenceGraph j).generators : Set (sequenceGraph j).Vertex) = ⊤ := by
    obtain ⟨hprime, hlarge, hmod⟩ := primeSequence_spec j
    letI : Fact (primeSequence j).Prime := ⟨hprime⟩
    have hfour : primeSequence j ≡ 1 [MOD 4] := hmod.of_dvd (by decide : 4 ∣ 548)
    exact h (primeSequence j) hlarge hfour (chosenRoots (primeSequence j) hlarge hmod)
  have hbound : SequenceZeroSumBound := fun j => (hseq j).1
  exact ⟨hbound, fun j => (hseq j).2, ⟨smoothSpectralFamilyOfZeroSum hbound⟩⟩

end IntervalsTuran.OriginalProof.Section2.LPS

#print axioms IntervalsTuran.OriginalProof.Section2.LPS.sequence_spectral_and_generation_of_cayley
