module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26311Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26311Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26311 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26311_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26311Pattern row26311Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box26311_0_start : Option (Grid 12) := box26311_0_startRows.map Grid.ofRows
private theorem box26311_0_start_eq : (some (angleStart row26311Pattern row26311Cuts (203787883138514, 205265626766245))) = box26311_0_start := by decide +kernel

private def box26311_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26311_0_start.bind (run row26311Orientation.signs 25 0x2071702121307132703232712130321021737321213032102173213032102173327073647032326021606340607270327031))).map Grid.toRows)
private def box26311_0_gram0_run0 : Option (Grid 12) := box26311_0_gram0_run0Rows.map Grid.ofRows
private theorem box26311_0_gram0_run0_eq : (box26311_0_start.bind (run row26311Orientation.signs 25 0x2071702121307132703232712130321021737321213032102173213032102173327073647032326021606340607270327031)) = box26311_0_gram0_run0 := by decide +kernel

private theorem box26311_0_gram0_run : box26311_0_start.bind (run row26311Orientation.signs 25 0x2071702121307132703232712130321021737321213032102173213032102173327073647032326021606340607270327031) = box26311_0_gram0_run0 :=
  box26311_0_gram0_run0_eq

def box26311_0_gram0 : Tree 12 := .close 25 0x2071702121307132703232712130321021737321213032102173213032102173327073647032326021606340607270327031
private theorem box26311_0_gram0_checked : box26311_0_gram0.checkToFrom row26311Orientation.signs (fun _ => false) box26311_0_start = true :=
  Tree.checkToFrom_close_eq box26311_0_gram0_run (by decide +kernel)

def box26311_0 : CoherenceTree 12 := .box box26311_0_gram0

theorem box26311_0_checked : box26311_0.withAngles row26311Pattern row26311Orientation.signs row26311Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26311Pattern) (s := row26311Orientation.signs) (cuts := row26311Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box26311_0_gram0)
    box26311_0_start_eq box26311_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
