-- trureturing-ref: 060fac089551160835dd585d40de3b7a4de1c0c2
import Target
import D5.S3.Arith.Lattices.CubeTilingWindows

theorem wishpool_solution : wishpool_target_prop := by
  intro d T hT
  have sourceTiling : CubeTilingWindows.IsTiling T := hT
  refine ⟨?_, ?_⟩
  · intro z z'
    exact CubeTilingWindows.windowPartition_eq_iff sourceTiling z z'
  · have originPeriod (h : CubeWindow.Point d) :
        h ∈ CubeTilingWindows.periods (fun x => x ∈ T) ↔
          ∀ x : CubeWindow.Point d, (x + h ∈ T ↔ x ∈ T) := by
      change (∀ x : CubeWindow.Point d, (x + h ∈ T) = (x ∈ T)) ↔
        ∀ x : CubeWindow.Point d, (x + h ∈ T ↔ x ∈ T)
      exact ⟨fun hp x => ⟨Eq.mp (hp x), Eq.mpr (hp x)⟩, fun hp x => propext (hp x)⟩
    have classification := CubeTilingWindows.windowPartition_constant_iff_coset sourceTiling
    constructor
    · intro sameWindows
      obtain ⟨t, H, coset, index, remainderGroup, originGroup, coordinates⟩ :=
        classification.mp sameWindows
      refine ⟨t, H, coset, index, ?_, ?_, coordinates⟩
      · intro h
        change h ∈ H ↔ h ∈ CubeTilingWindows.periods (CubeTilingWindows.remainder sourceTiling)
        rw [remainderGroup]
      · intro h
        rw [originGroup]
        exact originPeriod h
    · rintro ⟨t, H, coset, index, remainderPeriods, originPeriods, coordinates⟩
      apply classification.mpr
      refine ⟨t, H, coset, index, ?_, ?_, coordinates⟩
      · ext h
        exact remainderPeriods h
      · ext h
        exact (originPeriods h).trans (originPeriod h).symm
