module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27956Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27956Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27956 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27956_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27956Pattern row27956Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box27956_0_start : Option (Grid 12) := box27956_0_startRows.map Grid.ofRows
private theorem box27956_0_start_eq : (some (angleStart row27956Pattern row27956Cuts (203787883138514, 205265626766245))) = box27956_0_start := by decide +kernel

private def box27956_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_0_start.bind (run row27956Orientation.signs 32 0xa862a8528571827152712130321032a5a395a89382939852a3528271527153212130321092a532a5a395a25392535321213032102130321092b532a5a3952150))).map Grid.toRows)
private def box27956_0_gram0_run0 : Option (Grid 12) := box27956_0_gram0_run0Rows.map Grid.ofRows
private theorem box27956_0_gram0_run0_eq : (box27956_0_start.bind (run row27956Orientation.signs 32 0xa862a8528571827152712130321032a5a395a89382939852a3528271527153212130321092a532a5a395a25392535321213032102130321092b532a5a3952150)) = box27956_0_gram0_run0 := by decide +kernel

private theorem box27956_0_gram0_run : box27956_0_start.bind (run row27956Orientation.signs 32 0xa862a8528571827152712130321032a5a395a89382939852a3528271527153212130321092a532a5a395a25392535321213032102130321092b532a5a3952150) = box27956_0_gram0_run0 :=
  box27956_0_gram0_run0_eq

def box27956_0_gram0 : Tree 12 := .close 32 0xa862a8528571827152712130321032a5a395a89382939852a3528271527153212130321092a532a5a395a25392535321213032102130321092b532a5a3952150
private theorem box27956_0_gram0_checked : box27956_0_gram0.checkToFrom row27956Orientation.signs (fun _ => false) box27956_0_start = true :=
  Tree.checkToFrom_close_eq box27956_0_gram0_run (by decide +kernel)

def box27956_0 : CoherenceTree 12 := .box box27956_0_gram0

theorem box27956_0_checked : box27956_0.withAngles row27956Pattern row27956Orientation.signs row27956Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27956Pattern) (s := row27956Orientation.signs) (cuts := row27956Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box27956_0_gram0)
    box27956_0_start_eq box27956_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
