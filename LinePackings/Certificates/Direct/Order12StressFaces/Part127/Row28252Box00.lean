module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28252Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28252Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28252 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28252_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28252Pattern row28252Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box28252_0_start : Option (Grid 12) := box28252_0_startRows.map Grid.ofRows
private theorem box28252_0_start_eq : (some (angleStart row28252Pattern row28252Cuts (203787883138514, 205265626766245))) = box28252_0_start := by decide +kernel

private def box28252_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_0_start.bind (run row28252Orientation.signs 32 0x91a5a175a1749573759195b07190b9709740b0737062504154a7609476b3b763b75350436472a480428054a7b76375637653a0918290a480b098a09895b6b06565b375a36093b96390438043a0918230))).map Grid.toRows)
private def box28252_0_gram0_run0 : Option (Grid 12) := box28252_0_gram0_run0Rows.map Grid.ofRows
private theorem box28252_0_gram0_run0_eq : (box28252_0_start.bind (run row28252Orientation.signs 32 0x91a5a175a1749573759195b07190b9709740b0737062504154a7609476b3b763b75350436472a480428054a7b76375637653a0918290a480b098a09895b6b06565b375a36093b96390438043a0918230)) = box28252_0_gram0_run0 := by decide +kernel

private def box28252_0_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28252_0_gram0_run0.bind (run row28252Orientation.signs 8 0x91a5a175a1749573759195b07190b970))).map Grid.toRows)
private def box28252_0_gram0_run32 : Option (Grid 12) := box28252_0_gram0_run32Rows.map Grid.ofRows
private theorem box28252_0_gram0_run32_eq : (box28252_0_gram0_run0.bind (run row28252Orientation.signs 8 0x91a5a175a1749573759195b07190b970)) = box28252_0_gram0_run32 := by decide +kernel

private theorem box28252_0_gram0_run : box28252_0_start.bind (run row28252Orientation.signs 40 0x91a5a175a1749573759195b07190b9709740b0737062504154a7609476b3b763b75350436472a480428054a7b76375637653a0918290a480b098a09895b6b06565b375a36093b96390438043a0918230) = box28252_0_gram0_run32 :=
  run_from_eq row28252Orientation.signs 32 8 0x91a5a175a1749573759195b07190b9709740b0737062504154a7609476b3b763b75350436472a480428054a7b76375637653a0918290a480b098a09895b6b06565b375a36093b96390438043a0918230 box28252_0_gram0_run0_eq (box28252_0_gram0_run32_eq)

def box28252_0_gram0 : Tree 12 := .close 40 0x91a5a175a1749573759195b07190b9709740b0737062504154a7609476b3b763b75350436472a480428054a7b76375637653a0918290a480b098a09895b6b06565b375a36093b96390438043a0918230
private theorem box28252_0_gram0_checked : box28252_0_gram0.checkToFrom row28252Orientation.signs (fun _ => false) box28252_0_start = true :=
  Tree.checkToFrom_close_eq box28252_0_gram0_run (by decide +kernel)

def box28252_0 : CoherenceTree 12 := .box box28252_0_gram0

theorem box28252_0_checked : box28252_0.withAngles row28252Pattern row28252Orientation.signs row28252Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28252Pattern) (s := row28252Orientation.signs) (cuts := row28252Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box28252_0_gram0)
    box28252_0_start_eq box28252_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
