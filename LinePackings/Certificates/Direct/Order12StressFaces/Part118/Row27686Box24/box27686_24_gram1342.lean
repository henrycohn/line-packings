module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_24_gram1342_run : box27686_24_gram1341_left.bind (run row27686Orientation.signs 0 0x0) = box27686_24_gram1341_left :=
  run_from_zero row27686Orientation.signs 0 box27686_24_gram1341_left

private def box27686_24_gram1342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1341_left 0 0 3 7 (102012884035909) false).map Grid.toRows)
private def box27686_24_gram1342_left : Option (Grid 12) := box27686_24_gram1342_leftRows.map Grid.ofRows
private theorem box27686_24_gram1342_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1341_left 0 0 3 7 (102012884035909) false = box27686_24_gram1342_left := by decide +kernel

private def box27686_24_gram1342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1341_left 0 0 3 7 (102012884035909) true).map Grid.toRows)
private def box27686_24_gram1342_right : Option (Grid 12) := box27686_24_gram1342_rightRows.map Grid.ofRows
private theorem box27686_24_gram1342_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1341_left 0 0 3 7 (102012884035909) true = box27686_24_gram1342_right := by decide +kernel

private def box27686_24_gram1343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1342_left.bind (run row27686Orientation.signs 18 0x9174978391839173817387a18731819391749783918098308173807387a187a3a3717031))).map Grid.toRows)
private def box27686_24_gram1343_run0 : Option (Grid 12) := box27686_24_gram1343_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1343_run0_eq : (box27686_24_gram1342_left.bind (run row27686Orientation.signs 18 0x9174978391839173817387a18731819391749783918098308173807387a187a3a3717031)) = box27686_24_gram1343_run0 := by decide +kernel

private theorem box27686_24_gram1343_run : box27686_24_gram1342_left.bind (run row27686Orientation.signs 18 0x9174978391839173817387a18731819391749783918098308173807387a187a3a3717031) = box27686_24_gram1343_run0 :=
  box27686_24_gram1343_run0_eq

def box27686_24_gram1343 : Tree 12 := .close 18 0x9174978391839173817387a18731819391749783918098308173807387a187a3a3717031
private theorem box27686_24_gram1343_checked : box27686_24_gram1343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1342_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1343_run (by decide +kernel)

private def box27686_24_gram1344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1342_right.bind (run row27686Orientation.signs 27 0x87a1873181939174978387a198308173807387a187a282a1a2718273213032102130321021303210a2739143a3714371327187317031))).map Grid.toRows)
private def box27686_24_gram1344_run0 : Option (Grid 12) := box27686_24_gram1344_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1344_run0_eq : (box27686_24_gram1342_right.bind (run row27686Orientation.signs 27 0x87a1873181939174978387a198308173807387a187a282a1a2718273213032102130321021303210a2739143a3714371327187317031)) = box27686_24_gram1344_run0 := by decide +kernel

private theorem box27686_24_gram1344_run : box27686_24_gram1342_right.bind (run row27686Orientation.signs 27 0x87a1873181939174978387a198308173807387a187a282a1a2718273213032102130321021303210a2739143a3714371327187317031) = box27686_24_gram1344_run0 :=
  box27686_24_gram1344_run0_eq

def box27686_24_gram1344 : Tree 12 := .close 27 0x87a1873181939174978387a198308173807387a187a282a1a2718273213032102130321021303210a2739143a3714371327187317031
private theorem box27686_24_gram1344_checked : box27686_24_gram1344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1342_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1344_run (by decide +kernel)

def box27686_24_gram1342 : Tree 12 := .split 0 0x0 3 7 (102012884035909) box27686_24_gram1343 box27686_24_gram1344
theorem box27686_24_gram1342_checked : box27686_24_gram1342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1341_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1342_run box27686_24_gram1342_left_eq box27686_24_gram1342_right_eq box27686_24_gram1343_checked box27686_24_gram1344_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
