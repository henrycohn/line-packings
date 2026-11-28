module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17094Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17094Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17094 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17094_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17094Pattern row17094Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box17094_0_start : Option (Grid 12) := box17094_0_startRows.map Grid.ofRows
private theorem box17094_0_start_eq : (some (angleStart row17094Pattern row17094Cuts (203787883138514, 205265626766245))) = box17094_0_start := by decide +kernel

private def box17094_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17094_0_start.bind (run row17094Orientation.signs 29 0x312032a821a882a7a2768795a672a642a3219840a276a6728032a2814031946021303210a2764382a672a281402121303210a6b7a28721842140))).map Grid.toRows)
private def box17094_0_gram0_run0 : Option (Grid 12) := box17094_0_gram0_run0Rows.map Grid.ofRows
private theorem box17094_0_gram0_run0_eq : (box17094_0_start.bind (run row17094Orientation.signs 29 0x312032a821a882a7a2768795a672a642a3219840a276a6728032a2814031946021303210a2764382a672a281402121303210a6b7a28721842140)) = box17094_0_gram0_run0 := by decide +kernel

private theorem box17094_0_gram0_run : box17094_0_start.bind (run row17094Orientation.signs 29 0x312032a821a882a7a2768795a672a642a3219840a276a6728032a2814031946021303210a2764382a672a281402121303210a6b7a28721842140) = box17094_0_gram0_run0 :=
  box17094_0_gram0_run0_eq

def box17094_0_gram0 : Tree 12 := .close 29 0x312032a821a882a7a2768795a672a642a3219840a276a6728032a2814031946021303210a2764382a672a281402121303210a6b7a28721842140
private theorem box17094_0_gram0_checked : box17094_0_gram0.checkToFrom row17094Orientation.signs (fun _ => false) box17094_0_start = true :=
  Tree.checkToFrom_close_eq box17094_0_gram0_run (by decide +kernel)

def box17094_0 : CoherenceTree 12 := .box box17094_0_gram0

theorem box17094_0_checked : box17094_0.withAngles row17094Pattern row17094Orientation.signs row17094Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17094Pattern) (s := row17094Orientation.signs) (cuts := row17094Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box17094_0_gram0)
    box17094_0_start_eq box17094_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
