module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram492_right.bind (run row27686Orientation.signs 30 0x43b9b3a8b48585a384a38493987398539743954387a154a18571a471a371537143719541734181a7437587a375a371a3a17387a154a173a1a471a351))).map Grid.toRows)
private def box27686_25_gram534_run0 : Option (Grid 12) := box27686_25_gram534_run0Rows.map Grid.ofRows
private theorem box27686_25_gram534_run0_eq : (box27686_25_gram492_right.bind (run row27686Orientation.signs 30 0x43b9b3a8b48585a384a38493987398539743954387a154a18571a471a371537143719541734181a7437587a375a371a3a17387a154a173a1a471a351)) = box27686_25_gram534_run0 := by decide +kernel

private theorem box27686_25_gram534_run : box27686_25_gram492_right.bind (run row27686Orientation.signs 30 0x43b9b3a8b48585a384a38493987398539743954387a154a18571a471a371537143719541734181a7437587a375a371a3a17387a154a173a1a471a351) = box27686_25_gram534_run0 :=
  box27686_25_gram534_run0_eq

def box27686_25_gram534 : Tree 12 := .close 30 0x43b9b3a8b48585a384a38493987398539743954387a154a18571a471a371537143719541734181a7437587a375a371a3a17387a154a173a1a471a351
theorem box27686_25_gram534_checked : box27686_25_gram534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram492_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram534_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
