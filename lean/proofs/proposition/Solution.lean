-- trureturing-ref: b89bb4cfce96ac716857dc8d6ff588befbf65ffd
import Target
import D5.S3.Combinatorics.EdgeLabeling.DDMOGSquareDiagonal

open D5.S3.Combinatorics.EdgeLabeling.DDMOGSquareDiagonal

theorem wishpool_solution : wishpool_target_prop := by
  intro s hs
  have squareResult := square_ornaments_and_diagonal s hs
  refine ⟨⟨(squareResult.1 s).mpr (le_refl s), ?_⟩, ?_⟩
  · intro p hp
    exact (squareResult.1 p).mp hp
  · intro V _ G g hG hg p
    exact (squareResult.2 G g hG hg).1 p
