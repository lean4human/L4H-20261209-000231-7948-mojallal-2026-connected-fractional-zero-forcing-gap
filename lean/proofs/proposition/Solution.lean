-- trureturing-ref: dd06a8dfa44d985b88bc969d27ca6029e9092e9c
import Target
import D5.S3.Combinatorics.Graph.Forts.MojallalQuestion61BoundedDegree

open D5.S3.Combinatorics.Graph.Forts.MojallalQuestion61
  (ConnectorPath ConnectorPathVertex fractionalZeroForcing connected_bounded_degree_gap_unbounded)
open D5.S3.Combinatorics.SpectralGraph.UnequalSpiderPowerZeroForcing (maxSymNullity)

private theorem mojallal_q61_fractional_eq (r : ℕ) :
    MojallalQ61.fractionalZeroForcing (ConnectorPath r) =
      fractionalZeroForcing (ConnectorPath r) := by
  first
  | rfl
  | unfold MojallalQ61.fractionalZeroForcing fractionalZeroForcing
    apply congrArg sInf
    ext z
    constructor <;> rintro ⟨w, hw, hz⟩ <;>
      first | exact ⟨w, hw, hz⟩ | exact ⟨w, hw, hz.symm⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro L
  obtain ⟨r, _, hconnected, _, _, hgap⟩ := connected_bounded_degree_gap_unbounded L
  refine ⟨ConnectorPathVertex r, inferInstance, inferInstance, ConnectorPath r, inferInstance,
    hconnected, ?_⟩
  rw [mojallal_q61_fractional_eq r]
  change L < fractionalZeroForcing (ConnectorPath r) - (maxSymNullity (ConnectorPath r) : ℝ)
  exact hgap
