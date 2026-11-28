module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12129Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12129Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12129 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12129_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12129Pattern row12129Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box12129_0_start : Option (Grid 12) := box12129_0_startRows.map Grid.ofRows
private theorem box12129_0_start_eq : (some (angleStart row12129Pattern row12129Cuts (203787883138514, 204157319045446))) = box12129_0_start := by decide +kernel

private def box12129_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_0_start.bind (run row12129Orientation.signs 32 0x93b8b3a7b79697a2a3727291a241972193212130321021a4a291a2b7427691a4a1947291937197212130321091a4a19491a4a19421303210a1b7429691a4b173))).map Grid.toRows)
private def box12129_0_gram0_run0 : Option (Grid 12) := box12129_0_gram0_run0Rows.map Grid.ofRows
private theorem box12129_0_gram0_run0_eq : (box12129_0_start.bind (run row12129Orientation.signs 32 0x93b8b3a7b79697a2a3727291a241972193212130321021a4a291a2b7427691a4a1947291937197212130321091a4a19491a4a19421303210a1b7429691a4b173)) = box12129_0_gram0_run0 := by decide +kernel

private theorem box12129_0_gram0_run : box12129_0_start.bind (run row12129Orientation.signs 32 0x93b8b3a7b79697a2a3727291a241972193212130321021a4a291a2b7427691a4a1947291937197212130321091a4a19491a4a19421303210a1b7429691a4b173) = box12129_0_gram0_run0 :=
  box12129_0_gram0_run0_eq

def box12129_0_gram0 : Tree 12 := .close 32 0x93b8b3a7b79697a2a3727291a241972193212130321021a4a291a2b7427691a4a1947291937197212130321091a4a19491a4a19421303210a1b7429691a4b173
private theorem box12129_0_gram0_checked : box12129_0_gram0.checkToFrom row12129Orientation.signs (fun _ => false) box12129_0_start = true :=
  Tree.checkToFrom_close_eq box12129_0_gram0_run (by decide +kernel)

def box12129_0 : CoherenceTree 12 := .box box12129_0_gram0

theorem box12129_0_checked : box12129_0.withAngles row12129Pattern row12129Orientation.signs row12129Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12129Pattern) (s := row12129Orientation.signs) (cuts := row12129Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box12129_0_gram0)
    box12129_0_start_eq box12129_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
