module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box04.Bounds

/-! # Gram checks for row 30129 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30129_4_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram1_right.bind (run row30129Orientation.signs 1 0xb485))).map Grid.toRows)
private def box30129_4_gram63_run0 : Option (Grid 12) := box30129_4_gram63_run0Rows.map Grid.ofRows
private theorem box30129_4_gram63_run0_eq : (box30129_4_gram1_right.bind (run row30129Orientation.signs 1 0xb485)) = box30129_4_gram63_run0 := by decide +kernel

private theorem box30129_4_gram63_run : box30129_4_gram1_right.bind (run row30129Orientation.signs 1 0xb485) = box30129_4_gram63_run0 :=
  box30129_4_gram63_run0_eq

private def box30129_4_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram63_run0 0 0 2 8 (-129687539653021) false).map Grid.toRows)
private def box30129_4_gram63_left : Option (Grid 12) := box30129_4_gram63_leftRows.map Grid.ofRows
private theorem box30129_4_gram63_left_eq : splitChild? row30129Orientation.signs box30129_4_gram63_run0 0 0 2 8 (-129687539653021) false = box30129_4_gram63_left := by decide +kernel

private def box30129_4_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram63_run0 0 0 2 8 (-129687539653021) true).map Grid.toRows)
private def box30129_4_gram63_right : Option (Grid 12) := box30129_4_gram63_rightRows.map Grid.ofRows
private theorem box30129_4_gram63_right_eq : splitChild? row30129Orientation.signs box30129_4_gram63_run0 0 0 2 8 (-129687539653021) true = box30129_4_gram63_right := by decide +kernel

private theorem box30129_4_gram64_run : box30129_4_gram63_left.bind (run row30129Orientation.signs 0 0x0) = box30129_4_gram63_left :=
  run_from_zero row30129Orientation.signs 0 box30129_4_gram63_left

private def box30129_4_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram63_left 0 0 5 8 (-81027817457450) false).map Grid.toRows)
private def box30129_4_gram64_left : Option (Grid 12) := box30129_4_gram64_leftRows.map Grid.ofRows
private theorem box30129_4_gram64_left_eq : splitChild? row30129Orientation.signs box30129_4_gram63_left 0 0 5 8 (-81027817457450) false = box30129_4_gram64_left := by decide +kernel

private def box30129_4_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram63_left 0 0 5 8 (-81027817457450) true).map Grid.toRows)
private def box30129_4_gram64_right : Option (Grid 12) := box30129_4_gram64_rightRows.map Grid.ofRows
private theorem box30129_4_gram64_right_eq : splitChild? row30129Orientation.signs box30129_4_gram63_left 0 0 5 8 (-81027817457450) true = box30129_4_gram64_right := by decide +kernel

private def box30129_4_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram64_left.bind (run row30129Orientation.signs 1 0xb485))).map Grid.toRows)
private def box30129_4_gram65_run0 : Option (Grid 12) := box30129_4_gram65_run0Rows.map Grid.ofRows
private theorem box30129_4_gram65_run0_eq : (box30129_4_gram64_left.bind (run row30129Orientation.signs 1 0xb485)) = box30129_4_gram65_run0 := by decide +kernel

private theorem box30129_4_gram65_run : box30129_4_gram64_left.bind (run row30129Orientation.signs 1 0xb485) = box30129_4_gram65_run0 :=
  box30129_4_gram65_run0_eq

private def box30129_4_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram65_run0 0 0 2 8 (-167661301163099) false).map Grid.toRows)
private def box30129_4_gram65_left : Option (Grid 12) := box30129_4_gram65_leftRows.map Grid.ofRows
private theorem box30129_4_gram65_left_eq : splitChild? row30129Orientation.signs box30129_4_gram65_run0 0 0 2 8 (-167661301163099) false = box30129_4_gram65_left := by decide +kernel

private def box30129_4_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram65_run0 0 0 2 8 (-167661301163099) true).map Grid.toRows)
private def box30129_4_gram65_right : Option (Grid 12) := box30129_4_gram65_rightRows.map Grid.ofRows
private theorem box30129_4_gram65_right_eq : splitChild? row30129Orientation.signs box30129_4_gram65_run0 0 0 2 8 (-167661301163099) true = box30129_4_gram65_right := by decide +kernel

private theorem box30129_4_gram66_run : box30129_4_gram65_left.bind (run row30129Orientation.signs 0 0x0) = box30129_4_gram65_left :=
  run_from_zero row30129Orientation.signs 0 box30129_4_gram65_left

private def box30129_4_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram65_left 0 0 4 5 (147183597804516) false).map Grid.toRows)
private def box30129_4_gram66_left : Option (Grid 12) := box30129_4_gram66_leftRows.map Grid.ofRows
private theorem box30129_4_gram66_left_eq : splitChild? row30129Orientation.signs box30129_4_gram65_left 0 0 4 5 (147183597804516) false = box30129_4_gram66_left := by decide +kernel

private def box30129_4_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram65_left 0 0 4 5 (147183597804516) true).map Grid.toRows)
private def box30129_4_gram66_right : Option (Grid 12) := box30129_4_gram66_rightRows.map Grid.ofRows
private theorem box30129_4_gram66_right_eq : splitChild? row30129Orientation.signs box30129_4_gram65_left 0 0 4 5 (147183597804516) true = box30129_4_gram66_right := by decide +kernel

private theorem box30129_4_gram67_run : box30129_4_gram66_left.bind (run row30129Orientation.signs 0 0x0) = box30129_4_gram66_left :=
  run_from_zero row30129Orientation.signs 0 box30129_4_gram66_left

private def box30129_4_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram66_left 0 0 5 8 (-110410416425343) false).map Grid.toRows)
private def box30129_4_gram67_left : Option (Grid 12) := box30129_4_gram67_leftRows.map Grid.ofRows
private theorem box30129_4_gram67_left_eq : splitChild? row30129Orientation.signs box30129_4_gram66_left 0 0 5 8 (-110410416425343) false = box30129_4_gram67_left := by decide +kernel

private def box30129_4_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram66_left 0 0 5 8 (-110410416425343) true).map Grid.toRows)
private def box30129_4_gram67_right : Option (Grid 12) := box30129_4_gram67_rightRows.map Grid.ofRows
private theorem box30129_4_gram67_right_eq : splitChild? row30129Orientation.signs box30129_4_gram66_left 0 0 5 8 (-110410416425343) true = box30129_4_gram67_right := by decide +kernel

private def box30129_4_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram67_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_4_gram68_run0 : Option (Grid 12) := box30129_4_gram68_run0Rows.map Grid.ofRows
private theorem box30129_4_gram68_run0_eq : (box30129_4_gram67_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_4_gram68_run0 := by decide +kernel

private theorem box30129_4_gram68_run : box30129_4_gram67_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_4_gram68_run0 :=
  box30129_4_gram68_run0_eq

def box30129_4_gram68 : Tree 12 := .close 1 0x8054
private theorem box30129_4_gram68_checked : box30129_4_gram68.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram67_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram68_run (by decide +kernel)

private def box30129_4_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram67_right.bind (run row30129Orientation.signs 25 0xa6b864b886b5a685658286b56582865286b5658286b56582865286b5658286b565828652a6b586b5658286b5ba8565828652))).map Grid.toRows)
private def box30129_4_gram69_run0 : Option (Grid 12) := box30129_4_gram69_run0Rows.map Grid.ofRows
private theorem box30129_4_gram69_run0_eq : (box30129_4_gram67_right.bind (run row30129Orientation.signs 25 0xa6b864b886b5a685658286b56582865286b5658286b56582865286b5658286b565828652a6b586b5658286b5ba8565828652)) = box30129_4_gram69_run0 := by decide +kernel

private theorem box30129_4_gram69_run : box30129_4_gram67_right.bind (run row30129Orientation.signs 25 0xa6b864b886b5a685658286b56582865286b5658286b56582865286b5658286b565828652a6b586b5658286b5ba8565828652) = box30129_4_gram69_run0 :=
  box30129_4_gram69_run0_eq

private def box30129_4_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram69_run0 0 0 2 8 (-186648181918138) false).map Grid.toRows)
private def box30129_4_gram69_left : Option (Grid 12) := box30129_4_gram69_leftRows.map Grid.ofRows
private theorem box30129_4_gram69_left_eq : splitChild? row30129Orientation.signs box30129_4_gram69_run0 0 0 2 8 (-186648181918138) false = box30129_4_gram69_left := by decide +kernel

private def box30129_4_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram69_run0 0 0 2 8 (-186648181918138) true).map Grid.toRows)
private def box30129_4_gram69_right : Option (Grid 12) := box30129_4_gram69_rightRows.map Grid.ofRows
private theorem box30129_4_gram69_right_eq : splitChild? row30129Orientation.signs box30129_4_gram69_run0 0 0 2 8 (-186648181918138) true = box30129_4_gram69_right := by decide +kernel

private def box30129_4_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram69_left.bind (run row30129Orientation.signs 7 0xa285a26582656584658285628652))).map Grid.toRows)
private def box30129_4_gram70_run0 : Option (Grid 12) := box30129_4_gram70_run0Rows.map Grid.ofRows
private theorem box30129_4_gram70_run0_eq : (box30129_4_gram69_left.bind (run row30129Orientation.signs 7 0xa285a26582656584658285628652)) = box30129_4_gram70_run0 := by decide +kernel

private theorem box30129_4_gram70_run : box30129_4_gram69_left.bind (run row30129Orientation.signs 7 0xa285a26582656584658285628652) = box30129_4_gram70_run0 :=
  box30129_4_gram70_run0_eq

def box30129_4_gram70 : Tree 12 := .close 7 0xa285a26582656584658285628652
private theorem box30129_4_gram70_checked : box30129_4_gram70.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram69_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram70_run (by decide +kernel)

private def box30129_4_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram69_right.bind (run row30129Orientation.signs 6 0x65846582856264b886b56582))).map Grid.toRows)
private def box30129_4_gram71_run0 : Option (Grid 12) := box30129_4_gram71_run0Rows.map Grid.ofRows
private theorem box30129_4_gram71_run0_eq : (box30129_4_gram69_right.bind (run row30129Orientation.signs 6 0x65846582856264b886b56582)) = box30129_4_gram71_run0 := by decide +kernel

private theorem box30129_4_gram71_run : box30129_4_gram69_right.bind (run row30129Orientation.signs 6 0x65846582856264b886b56582) = box30129_4_gram71_run0 :=
  box30129_4_gram71_run0_eq

def box30129_4_gram71 : Tree 12 := .close 6 0x65846582856264b886b56582
private theorem box30129_4_gram71_checked : box30129_4_gram71.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram69_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram71_run (by decide +kernel)

def box30129_4_gram69 : Tree 12 := .split 25 0xa6b864b886b5a685658286b56582865286b5658286b56582865286b5658286b565828652a6b586b5658286b5ba8565828652 2 8 (-186648181918138) box30129_4_gram70 box30129_4_gram71
private theorem box30129_4_gram69_checked : box30129_4_gram69.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram67_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram69_run box30129_4_gram69_left_eq box30129_4_gram69_right_eq box30129_4_gram70_checked box30129_4_gram71_checked

def box30129_4_gram67 : Tree 12 := .split 0 0x0 5 8 (-110410416425343) box30129_4_gram68 box30129_4_gram69
private theorem box30129_4_gram67_checked : box30129_4_gram67.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram66_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram67_run box30129_4_gram67_left_eq box30129_4_gram67_right_eq box30129_4_gram68_checked box30129_4_gram69_checked

private def box30129_4_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram66_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_4_gram72_run0 : Option (Grid 12) := box30129_4_gram72_run0Rows.map Grid.ofRows
private theorem box30129_4_gram72_run0_eq : (box30129_4_gram66_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_4_gram72_run0 := by decide +kernel

private theorem box30129_4_gram72_run : box30129_4_gram66_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_4_gram72_run0 :=
  box30129_4_gram72_run0_eq

def box30129_4_gram72 : Tree 12 := .close 1 0x8054
private theorem box30129_4_gram72_checked : box30129_4_gram72.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram66_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram72_run (by decide +kernel)

def box30129_4_gram66 : Tree 12 := .split 0 0x0 4 5 (147183597804516) box30129_4_gram67 box30129_4_gram72
private theorem box30129_4_gram66_checked : box30129_4_gram66.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram65_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram66_run box30129_4_gram66_left_eq box30129_4_gram66_right_eq box30129_4_gram67_checked box30129_4_gram72_checked

private theorem box30129_4_gram73_run : box30129_4_gram65_right.bind (run row30129Orientation.signs 0 0x0) = box30129_4_gram65_right :=
  run_from_zero row30129Orientation.signs 0 box30129_4_gram65_right

private def box30129_4_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram65_right 0 0 4 5 (147183597804516) false).map Grid.toRows)
private def box30129_4_gram73_left : Option (Grid 12) := box30129_4_gram73_leftRows.map Grid.ofRows
private theorem box30129_4_gram73_left_eq : splitChild? row30129Orientation.signs box30129_4_gram65_right 0 0 4 5 (147183597804516) false = box30129_4_gram73_left := by decide +kernel

private def box30129_4_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram65_right 0 0 4 5 (147183597804516) true).map Grid.toRows)
private def box30129_4_gram73_right : Option (Grid 12) := box30129_4_gram73_rightRows.map Grid.ofRows
private theorem box30129_4_gram73_right_eq : splitChild? row30129Orientation.signs box30129_4_gram65_right 0 0 4 5 (147183597804516) true = box30129_4_gram73_right := by decide +kernel

private def box30129_4_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram73_left.bind (run row30129Orientation.signs 2 0xb1949154))).map Grid.toRows)
private def box30129_4_gram74_run0 : Option (Grid 12) := box30129_4_gram74_run0Rows.map Grid.ofRows
private theorem box30129_4_gram74_run0_eq : (box30129_4_gram73_left.bind (run row30129Orientation.signs 2 0xb1949154)) = box30129_4_gram74_run0 := by decide +kernel

private theorem box30129_4_gram74_run : box30129_4_gram73_left.bind (run row30129Orientation.signs 2 0xb1949154) = box30129_4_gram74_run0 :=
  box30129_4_gram74_run0_eq

private def box30129_4_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram74_run0 0 0 5 8 (-110410416425343) false).map Grid.toRows)
private def box30129_4_gram74_left : Option (Grid 12) := box30129_4_gram74_leftRows.map Grid.ofRows
private theorem box30129_4_gram74_left_eq : splitChild? row30129Orientation.signs box30129_4_gram74_run0 0 0 5 8 (-110410416425343) false = box30129_4_gram74_left := by decide +kernel

private def box30129_4_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram74_run0 0 0 5 8 (-110410416425343) true).map Grid.toRows)
private def box30129_4_gram74_right : Option (Grid 12) := box30129_4_gram74_rightRows.map Grid.ofRows
private theorem box30129_4_gram74_right_eq : splitChild? row30129Orientation.signs box30129_4_gram74_run0 0 0 5 8 (-110410416425343) true = box30129_4_gram74_right := by decide +kernel

private def box30129_4_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram74_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_4_gram75_run0 : Option (Grid 12) := box30129_4_gram75_run0Rows.map Grid.ofRows
private theorem box30129_4_gram75_run0_eq : (box30129_4_gram74_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_4_gram75_run0 := by decide +kernel

private theorem box30129_4_gram75_run : box30129_4_gram74_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_4_gram75_run0 :=
  box30129_4_gram75_run0_eq

def box30129_4_gram75 : Tree 12 := .close 1 0x8054
private theorem box30129_4_gram75_checked : box30129_4_gram75.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram74_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram75_run (by decide +kernel)

private def box30129_4_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram74_right.bind (run row30129Orientation.signs 32 0x614221ba64b842b886b5b2946582615286b5a642658264b842b886b56485b265b29465825042425121ba42b8a6b586b581b5ba85a485a285b185b26565828652))).map Grid.toRows)
private def box30129_4_gram76_run0 : Option (Grid 12) := box30129_4_gram76_run0Rows.map Grid.ofRows
private theorem box30129_4_gram76_run0_eq : (box30129_4_gram74_right.bind (run row30129Orientation.signs 32 0x614221ba64b842b886b5b2946582615286b5a642658264b842b886b56485b265b29465825042425121ba42b8a6b586b581b5ba85a485a285b185b26565828652)) = box30129_4_gram76_run0 := by decide +kernel

private theorem box30129_4_gram76_run : box30129_4_gram74_right.bind (run row30129Orientation.signs 32 0x614221ba64b842b886b5b2946582615286b5a642658264b842b886b56485b265b29465825042425121ba42b8a6b586b581b5ba85a485a285b185b26565828652) = box30129_4_gram76_run0 :=
  box30129_4_gram76_run0_eq

private def box30129_4_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram76_run0 0 0 2 8 (-148674420408060) false).map Grid.toRows)
private def box30129_4_gram76_left : Option (Grid 12) := box30129_4_gram76_leftRows.map Grid.ofRows
private theorem box30129_4_gram76_left_eq : splitChild? row30129Orientation.signs box30129_4_gram76_run0 0 0 2 8 (-148674420408060) false = box30129_4_gram76_left := by decide +kernel

private def box30129_4_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram76_run0 0 0 2 8 (-148674420408060) true).map Grid.toRows)
private def box30129_4_gram76_right : Option (Grid 12) := box30129_4_gram76_rightRows.map Grid.ofRows
private theorem box30129_4_gram76_right_eq : splitChild? row30129Orientation.signs box30129_4_gram76_run0 0 0 2 8 (-148674420408060) true = box30129_4_gram76_right := by decide +kernel

private def box30129_4_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram76_left.bind (run row30129Orientation.signs 22 0x81b661b5b16561a4b1a2a4526142a6b121baa6b864b842b886b56485a285b265a265b294658286526152a6b1))).map Grid.toRows)
private def box30129_4_gram77_run0 : Option (Grid 12) := box30129_4_gram77_run0Rows.map Grid.ofRows
private theorem box30129_4_gram77_run0_eq : (box30129_4_gram76_left.bind (run row30129Orientation.signs 22 0x81b661b5b16561a4b1a2a4526142a6b121baa6b864b842b886b56485a285b265a265b294658286526152a6b1)) = box30129_4_gram77_run0 := by decide +kernel

private theorem box30129_4_gram77_run : box30129_4_gram76_left.bind (run row30129Orientation.signs 22 0x81b661b5b16561a4b1a2a4526142a6b121baa6b864b842b886b56485a285b265a265b294658286526152a6b1) = box30129_4_gram77_run0 :=
  box30129_4_gram77_run0_eq

def box30129_4_gram77 : Tree 12 := .close 22 0x81b661b5b16561a4b1a2a4526142a6b121baa6b864b842b886b56485a285b265a265b294658286526152a6b1
private theorem box30129_4_gram77_checked : box30129_4_gram77.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram76_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram77_run (by decide +kernel)

private def box30129_4_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram76_right.bind (run row30129Orientation.signs 18 0x65416420612064b886b521546054658240626052504264b842b886b56485b26565824051))).map Grid.toRows)
private def box30129_4_gram78_run0 : Option (Grid 12) := box30129_4_gram78_run0Rows.map Grid.ofRows
private theorem box30129_4_gram78_run0_eq : (box30129_4_gram76_right.bind (run row30129Orientation.signs 18 0x65416420612064b886b521546054658240626052504264b842b886b56485b26565824051)) = box30129_4_gram78_run0 := by decide +kernel

private theorem box30129_4_gram78_run : box30129_4_gram76_right.bind (run row30129Orientation.signs 18 0x65416420612064b886b521546054658240626052504264b842b886b56485b26565824051) = box30129_4_gram78_run0 :=
  box30129_4_gram78_run0_eq

def box30129_4_gram78 : Tree 12 := .close 18 0x65416420612064b886b521546054658240626052504264b842b886b56485b26565824051
private theorem box30129_4_gram78_checked : box30129_4_gram78.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram76_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram78_run (by decide +kernel)

def box30129_4_gram76 : Tree 12 := .split 32 0x614221ba64b842b886b5b2946582615286b5a642658264b842b886b56485b265b29465825042425121ba42b8a6b586b581b5ba85a485a285b185b26565828652 2 8 (-148674420408060) box30129_4_gram77 box30129_4_gram78
private theorem box30129_4_gram76_checked : box30129_4_gram76.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram74_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram76_run box30129_4_gram76_left_eq box30129_4_gram76_right_eq box30129_4_gram77_checked box30129_4_gram78_checked

def box30129_4_gram74 : Tree 12 := .split 2 0xb1949154 5 8 (-110410416425343) box30129_4_gram75 box30129_4_gram76
private theorem box30129_4_gram74_checked : box30129_4_gram74.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram73_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram74_run box30129_4_gram74_left_eq box30129_4_gram74_right_eq box30129_4_gram75_checked box30129_4_gram76_checked

private def box30129_4_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram73_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_4_gram79_run0 : Option (Grid 12) := box30129_4_gram79_run0Rows.map Grid.ofRows
private theorem box30129_4_gram79_run0_eq : (box30129_4_gram73_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_4_gram79_run0 := by decide +kernel

private theorem box30129_4_gram79_run : box30129_4_gram73_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_4_gram79_run0 :=
  box30129_4_gram79_run0_eq

def box30129_4_gram79 : Tree 12 := .close 1 0x8054
private theorem box30129_4_gram79_checked : box30129_4_gram79.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram73_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram79_run (by decide +kernel)

def box30129_4_gram73 : Tree 12 := .split 0 0x0 4 5 (147183597804516) box30129_4_gram74 box30129_4_gram79
private theorem box30129_4_gram73_checked : box30129_4_gram73.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram65_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram73_run box30129_4_gram73_left_eq box30129_4_gram73_right_eq box30129_4_gram74_checked box30129_4_gram79_checked

def box30129_4_gram65 : Tree 12 := .split 1 0xb485 2 8 (-167661301163099) box30129_4_gram66 box30129_4_gram73
private theorem box30129_4_gram65_checked : box30129_4_gram65.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram64_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram65_run box30129_4_gram65_left_eq box30129_4_gram65_right_eq box30129_4_gram66_checked box30129_4_gram73_checked

private def box30129_4_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram64_right.bind (run row30129Orientation.signs 1 0x8652))).map Grid.toRows)
private def box30129_4_gram80_run0 : Option (Grid 12) := box30129_4_gram80_run0Rows.map Grid.ofRows
private theorem box30129_4_gram80_run0_eq : (box30129_4_gram64_right.bind (run row30129Orientation.signs 1 0x8652)) = box30129_4_gram80_run0 := by decide +kernel

private theorem box30129_4_gram80_run : box30129_4_gram64_right.bind (run row30129Orientation.signs 1 0x8652) = box30129_4_gram80_run0 :=
  box30129_4_gram80_run0_eq

private def box30129_4_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram80_run0 0 0 4 5 (159850790940001) false).map Grid.toRows)
private def box30129_4_gram80_left : Option (Grid 12) := box30129_4_gram80_leftRows.map Grid.ofRows
private theorem box30129_4_gram80_left_eq : splitChild? row30129Orientation.signs box30129_4_gram80_run0 0 0 4 5 (159850790940001) false = box30129_4_gram80_left := by decide +kernel

private def box30129_4_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram80_run0 0 0 4 5 (159850790940001) true).map Grid.toRows)
private def box30129_4_gram80_right : Option (Grid 12) := box30129_4_gram80_rightRows.map Grid.ofRows
private theorem box30129_4_gram80_right_eq : splitChild? row30129Orientation.signs box30129_4_gram80_run0 0 0 4 5 (159850790940001) true = box30129_4_gram80_right := by decide +kernel

private theorem box30129_4_gram81_run : box30129_4_gram80_left.bind (run row30129Orientation.signs 0 0x0) = box30129_4_gram80_left :=
  run_from_zero row30129Orientation.signs 0 box30129_4_gram80_left

private def box30129_4_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram80_left 0 0 2 8 (-167661301163099) false).map Grid.toRows)
private def box30129_4_gram81_left : Option (Grid 12) := box30129_4_gram81_leftRows.map Grid.ofRows
private theorem box30129_4_gram81_left_eq : splitChild? row30129Orientation.signs box30129_4_gram80_left 0 0 2 8 (-167661301163099) false = box30129_4_gram81_left := by decide +kernel

private def box30129_4_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram80_left 0 0 2 8 (-167661301163099) true).map Grid.toRows)
private def box30129_4_gram81_right : Option (Grid 12) := box30129_4_gram81_rightRows.map Grid.ofRows
private theorem box30129_4_gram81_right_eq : splitChild? row30129Orientation.signs box30129_4_gram80_left 0 0 2 8 (-167661301163099) true = box30129_4_gram81_right := by decide +kernel

private def box30129_4_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram81_left.bind (run row30129Orientation.signs 4 0x856265b885628652))).map Grid.toRows)
private def box30129_4_gram82_run0 : Option (Grid 12) := box30129_4_gram82_run0Rows.map Grid.ofRows
private theorem box30129_4_gram82_run0_eq : (box30129_4_gram81_left.bind (run row30129Orientation.signs 4 0x856265b885628652)) = box30129_4_gram82_run0 := by decide +kernel

private theorem box30129_4_gram82_run : box30129_4_gram81_left.bind (run row30129Orientation.signs 4 0x856265b885628652) = box30129_4_gram82_run0 :=
  box30129_4_gram82_run0_eq

def box30129_4_gram82 : Tree 12 := .close 4 0x856265b885628652
private theorem box30129_4_gram82_checked : box30129_4_gram82.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram81_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram82_run (by decide +kernel)

private def box30129_4_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram81_right.bind (run row30129Orientation.signs 17 0x865265b88562865286b565828562865286b565828562865286b56582865286b56582))).map Grid.toRows)
private def box30129_4_gram83_run0 : Option (Grid 12) := box30129_4_gram83_run0Rows.map Grid.ofRows
private theorem box30129_4_gram83_run0_eq : (box30129_4_gram81_right.bind (run row30129Orientation.signs 17 0x865265b88562865286b565828562865286b565828562865286b56582865286b56582)) = box30129_4_gram83_run0 := by decide +kernel

private theorem box30129_4_gram83_run : box30129_4_gram81_right.bind (run row30129Orientation.signs 17 0x865265b88562865286b565828562865286b565828562865286b56582865286b56582) = box30129_4_gram83_run0 :=
  box30129_4_gram83_run0_eq

def box30129_4_gram83 : Tree 12 := .close 17 0x865265b88562865286b565828562865286b565828562865286b56582865286b56582
private theorem box30129_4_gram83_checked : box30129_4_gram83.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram81_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram83_run (by decide +kernel)

def box30129_4_gram81 : Tree 12 := .split 0 0x0 2 8 (-167661301163099) box30129_4_gram82 box30129_4_gram83
private theorem box30129_4_gram81_checked : box30129_4_gram81.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram80_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram81_run box30129_4_gram81_left_eq box30129_4_gram81_right_eq box30129_4_gram82_checked box30129_4_gram83_checked

private theorem box30129_4_gram84_run : box30129_4_gram80_right.bind (run row30129Orientation.signs 0 0x0) = box30129_4_gram80_right :=
  run_from_zero row30129Orientation.signs 0 box30129_4_gram80_right

private def box30129_4_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram80_right 0 0 2 8 (-167661301163099) false).map Grid.toRows)
private def box30129_4_gram84_left : Option (Grid 12) := box30129_4_gram84_leftRows.map Grid.ofRows
private theorem box30129_4_gram84_left_eq : splitChild? row30129Orientation.signs box30129_4_gram80_right 0 0 2 8 (-167661301163099) false = box30129_4_gram84_left := by decide +kernel

private def box30129_4_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram80_right 0 0 2 8 (-167661301163099) true).map Grid.toRows)
private def box30129_4_gram84_right : Option (Grid 12) := box30129_4_gram84_rightRows.map Grid.ofRows
private theorem box30129_4_gram84_right_eq : splitChild? row30129Orientation.signs box30129_4_gram80_right 0 0 2 8 (-167661301163099) true = box30129_4_gram84_right := by decide +kernel

private def box30129_4_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram84_left.bind (run row30129Orientation.signs 4 0x856265b885628652))).map Grid.toRows)
private def box30129_4_gram85_run0 : Option (Grid 12) := box30129_4_gram85_run0Rows.map Grid.ofRows
private theorem box30129_4_gram85_run0_eq : (box30129_4_gram84_left.bind (run row30129Orientation.signs 4 0x856265b885628652)) = box30129_4_gram85_run0 := by decide +kernel

private theorem box30129_4_gram85_run : box30129_4_gram84_left.bind (run row30129Orientation.signs 4 0x856265b885628652) = box30129_4_gram85_run0 :=
  box30129_4_gram85_run0_eq

def box30129_4_gram85 : Tree 12 := .close 4 0x856265b885628652
private theorem box30129_4_gram85_checked : box30129_4_gram85.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram84_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram85_run (by decide +kernel)

private def box30129_4_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram84_right.bind (run row30129Orientation.signs 9 0x8054856286b56582856286b5658286b56582))).map Grid.toRows)
private def box30129_4_gram86_run0 : Option (Grid 12) := box30129_4_gram86_run0Rows.map Grid.ofRows
private theorem box30129_4_gram86_run0_eq : (box30129_4_gram84_right.bind (run row30129Orientation.signs 9 0x8054856286b56582856286b5658286b56582)) = box30129_4_gram86_run0 := by decide +kernel

private theorem box30129_4_gram86_run : box30129_4_gram84_right.bind (run row30129Orientation.signs 9 0x8054856286b56582856286b5658286b56582) = box30129_4_gram86_run0 :=
  box30129_4_gram86_run0_eq

def box30129_4_gram86 : Tree 12 := .close 9 0x8054856286b56582856286b5658286b56582
private theorem box30129_4_gram86_checked : box30129_4_gram86.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram84_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram86_run (by decide +kernel)

def box30129_4_gram84 : Tree 12 := .split 0 0x0 2 8 (-167661301163099) box30129_4_gram85 box30129_4_gram86
private theorem box30129_4_gram84_checked : box30129_4_gram84.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram80_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram84_run box30129_4_gram84_left_eq box30129_4_gram84_right_eq box30129_4_gram85_checked box30129_4_gram86_checked

def box30129_4_gram80 : Tree 12 := .split 1 0x8652 4 5 (159850790940001) box30129_4_gram81 box30129_4_gram84
private theorem box30129_4_gram80_checked : box30129_4_gram80.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram64_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram80_run box30129_4_gram80_left_eq box30129_4_gram80_right_eq box30129_4_gram81_checked box30129_4_gram84_checked

def box30129_4_gram64 : Tree 12 := .split 0 0x0 5 8 (-81027817457450) box30129_4_gram65 box30129_4_gram80
private theorem box30129_4_gram64_checked : box30129_4_gram64.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram63_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram64_run box30129_4_gram64_left_eq box30129_4_gram64_right_eq box30129_4_gram65_checked box30129_4_gram80_checked

private theorem box30129_4_gram87_run : box30129_4_gram63_right.bind (run row30129Orientation.signs 0 0x0) = box30129_4_gram63_right :=
  run_from_zero row30129Orientation.signs 0 box30129_4_gram63_right

private def box30129_4_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram63_right 0 0 5 8 (-81027817457450) false).map Grid.toRows)
private def box30129_4_gram87_left : Option (Grid 12) := box30129_4_gram87_leftRows.map Grid.ofRows
private theorem box30129_4_gram87_left_eq : splitChild? row30129Orientation.signs box30129_4_gram63_right 0 0 5 8 (-81027817457450) false = box30129_4_gram87_left := by decide +kernel

private def box30129_4_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram63_right 0 0 5 8 (-81027817457450) true).map Grid.toRows)
private def box30129_4_gram87_right : Option (Grid 12) := box30129_4_gram87_rightRows.map Grid.ofRows
private theorem box30129_4_gram87_right_eq : splitChild? row30129Orientation.signs box30129_4_gram63_right 0 0 5 8 (-81027817457450) true = box30129_4_gram87_right := by decide +kernel

private def box30129_4_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram87_left.bind (run row30129Orientation.signs 7 0xb2a521a5a28585ba86b5ba85b485))).map Grid.toRows)
private def box30129_4_gram88_run0 : Option (Grid 12) := box30129_4_gram88_run0Rows.map Grid.ofRows
private theorem box30129_4_gram88_run0_eq : (box30129_4_gram87_left.bind (run row30129Orientation.signs 7 0xb2a521a5a28585ba86b5ba85b485)) = box30129_4_gram88_run0 := by decide +kernel

private theorem box30129_4_gram88_run : box30129_4_gram87_left.bind (run row30129Orientation.signs 7 0xb2a521a5a28585ba86b5ba85b485) = box30129_4_gram88_run0 :=
  box30129_4_gram88_run0_eq

private def box30129_4_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram88_run0 0 0 2 8 (-91713778142943) false).map Grid.toRows)
private def box30129_4_gram88_left : Option (Grid 12) := box30129_4_gram88_leftRows.map Grid.ofRows
private theorem box30129_4_gram88_left_eq : splitChild? row30129Orientation.signs box30129_4_gram88_run0 0 0 2 8 (-91713778142943) false = box30129_4_gram88_left := by decide +kernel

private def box30129_4_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram88_run0 0 0 2 8 (-91713778142943) true).map Grid.toRows)
private def box30129_4_gram88_right : Option (Grid 12) := box30129_4_gram88_rightRows.map Grid.ofRows
private theorem box30129_4_gram88_right_eq : splitChild? row30129Orientation.signs box30129_4_gram88_run0 0 0 2 8 (-91713778142943) true = box30129_4_gram88_right := by decide +kernel

private def box30129_4_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram88_left.bind (run row30129Orientation.signs 1 0x42b8))).map Grid.toRows)
private def box30129_4_gram89_run0 : Option (Grid 12) := box30129_4_gram89_run0Rows.map Grid.ofRows
private theorem box30129_4_gram89_run0_eq : (box30129_4_gram88_left.bind (run row30129Orientation.signs 1 0x42b8)) = box30129_4_gram89_run0 := by decide +kernel

private theorem box30129_4_gram89_run : box30129_4_gram88_left.bind (run row30129Orientation.signs 1 0x42b8) = box30129_4_gram89_run0 :=
  box30129_4_gram89_run0_eq

private def box30129_4_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram89_run0 0 0 4 5 (147183597804516) false).map Grid.toRows)
private def box30129_4_gram89_left : Option (Grid 12) := box30129_4_gram89_leftRows.map Grid.ofRows
private theorem box30129_4_gram89_left_eq : splitChild? row30129Orientation.signs box30129_4_gram89_run0 0 0 4 5 (147183597804516) false = box30129_4_gram89_left := by decide +kernel

private def box30129_4_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram89_run0 0 0 4 5 (147183597804516) true).map Grid.toRows)
private def box30129_4_gram89_right : Option (Grid 12) := box30129_4_gram89_rightRows.map Grid.ofRows
private theorem box30129_4_gram89_right_eq : splitChild? row30129Orientation.signs box30129_4_gram89_run0 0 0 4 5 (147183597804516) true = box30129_4_gram89_right := by decide +kernel

private def box30129_4_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram89_left.bind (run row30129Orientation.signs 32 0x2064607360b2b0624062b052605276426542704250b16451405142b8619896b564b581b5b26572a4b194b28486b2b1a296826582b562b062a4526152b05298428542504260324051321064b842b8a2b5ba85a285b265b284215486b265828542312042b8b185b265b284215486b26582b562504285ba42b8ba85b28486b2b56242b872a5b284a2544251b2942194985491544251))).map Grid.toRows)
private def box30129_4_gram90_run0 : Option (Grid 12) := box30129_4_gram90_run0Rows.map Grid.ofRows
private theorem box30129_4_gram90_run0_eq : (box30129_4_gram89_left.bind (run row30129Orientation.signs 32 0x2064607360b2b0624062b052605276426542704250b16451405142b8619896b564b581b5b26572a4b194b28486b2b1a296826582b562b062a4526152b05298428542504260324051321064b842b8a2b5ba85a285b265b284215486b265828542312042b8b185b265b284215486b26582b562504285ba42b8ba85b28486b2b56242b872a5b284a2544251b2942194985491544251)) = box30129_4_gram90_run0 := by decide +kernel

private def box30129_4_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram90_run0.bind (run row30129Orientation.signs 32 0x2064607360b2b0624062b052605276426542704250b16451405142b8619896b564b581b5b26572a4b194b28486b2b1a296826582b562b062a4526152b05298428542504260324051321064b842b8a2b5ba85a285))).map Grid.toRows)
private def box30129_4_gram90_run32 : Option (Grid 12) := box30129_4_gram90_run32Rows.map Grid.ofRows
private theorem box30129_4_gram90_run32_eq : (box30129_4_gram90_run0.bind (run row30129Orientation.signs 32 0x2064607360b2b0624062b052605276426542704250b16451405142b8619896b564b581b5b26572a4b194b28486b2b1a296826582b562b062a4526152b05298428542504260324051321064b842b8a2b5ba85a285)) = box30129_4_gram90_run32 := by decide +kernel

private def box30129_4_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram90_run32.bind (run row30129Orientation.signs 10 0x2064607360b2b0624062b0526052764265427042))).map Grid.toRows)
private def box30129_4_gram90_run64 : Option (Grid 12) := box30129_4_gram90_run64Rows.map Grid.ofRows
private theorem box30129_4_gram90_run64_eq : (box30129_4_gram90_run32.bind (run row30129Orientation.signs 10 0x2064607360b2b0624062b0526052764265427042)) = box30129_4_gram90_run64 := by decide +kernel

private theorem box30129_4_gram90_run : box30129_4_gram89_left.bind (run row30129Orientation.signs 74 0x2064607360b2b0624062b052605276426542704250b16451405142b8619896b564b581b5b26572a4b194b28486b2b1a296826582b562b062a4526152b05298428542504260324051321064b842b8a2b5ba85a285b265b284215486b265828542312042b8b185b265b284215486b26582b562504285ba42b8ba85b28486b2b56242b872a5b284a2544251b2942194985491544251) = box30129_4_gram90_run64 :=
  run_from_eq row30129Orientation.signs 32 42 0x2064607360b2b0624062b052605276426542704250b16451405142b8619896b564b581b5b26572a4b194b28486b2b1a296826582b562b062a4526152b05298428542504260324051321064b842b8a2b5ba85a285b265b284215486b265828542312042b8b185b265b284215486b26582b562504285ba42b8ba85b28486b2b56242b872a5b284a2544251b2942194985491544251 box30129_4_gram90_run0_eq (run_from_eq row30129Orientation.signs 32 10 0x2064607360b2b0624062b052605276426542704250b16451405142b8619896b564b581b5b26572a4b194b28486b2b1a296826582b562b062a4526152b05298428542504260324051321064b842b8a2b5ba85a285 box30129_4_gram90_run32_eq (box30129_4_gram90_run64_eq))

def box30129_4_gram90 : Tree 12 := .close 74 0x2064607360b2b0624062b052605276426542704250b16451405142b8619896b564b581b5b26572a4b194b28486b2b1a296826582b562b062a4526152b05298428542504260324051321064b842b8a2b5ba85a285b265b284215486b265828542312042b8b185b265b284215486b26582b562504285ba42b8ba85b28486b2b56242b872a5b284a2544251b2942194985491544251
private theorem box30129_4_gram90_checked : box30129_4_gram90.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram89_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram90_run (by decide +kernel)

private def box30129_4_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram89_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_4_gram91_run0 : Option (Grid 12) := box30129_4_gram91_run0Rows.map Grid.ofRows
private theorem box30129_4_gram91_run0_eq : (box30129_4_gram89_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_4_gram91_run0 := by decide +kernel

private theorem box30129_4_gram91_run : box30129_4_gram89_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_4_gram91_run0 :=
  box30129_4_gram91_run0_eq

def box30129_4_gram91 : Tree 12 := .close 1 0x8054
private theorem box30129_4_gram91_checked : box30129_4_gram91.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram89_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram91_run (by decide +kernel)

def box30129_4_gram89 : Tree 12 := .split 1 0x42b8 4 5 (147183597804516) box30129_4_gram90 box30129_4_gram91
private theorem box30129_4_gram89_checked : box30129_4_gram89.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram88_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram89_run box30129_4_gram89_left_eq box30129_4_gram89_right_eq box30129_4_gram90_checked box30129_4_gram91_checked

private def box30129_4_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram88_right.bind (run row30129Orientation.signs 3 0x42b821a5a285))).map Grid.toRows)
private def box30129_4_gram92_run0 : Option (Grid 12) := box30129_4_gram92_run0Rows.map Grid.ofRows
private theorem box30129_4_gram92_run0_eq : (box30129_4_gram88_right.bind (run row30129Orientation.signs 3 0x42b821a5a285)) = box30129_4_gram92_run0 := by decide +kernel

private theorem box30129_4_gram92_run : box30129_4_gram88_right.bind (run row30129Orientation.signs 3 0x42b821a5a285) = box30129_4_gram92_run0 :=
  box30129_4_gram92_run0_eq

private def box30129_4_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram92_run0 0 0 4 5 (147040381538387) false).map Grid.toRows)
private def box30129_4_gram92_left : Option (Grid 12) := box30129_4_gram92_leftRows.map Grid.ofRows
private theorem box30129_4_gram92_left_eq : splitChild? row30129Orientation.signs box30129_4_gram92_run0 0 0 4 5 (147040381538387) false = box30129_4_gram92_left := by decide +kernel

private def box30129_4_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram92_run0 0 0 4 5 (147040381538387) true).map Grid.toRows)
private def box30129_4_gram92_right : Option (Grid 12) := box30129_4_gram92_rightRows.map Grid.ofRows
private theorem box30129_4_gram92_right_eq : splitChild? row30129Orientation.signs box30129_4_gram92_run0 0 0 4 5 (147040381538387) true = box30129_4_gram92_right := by decide +kernel

private def box30129_4_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram92_left.bind (run row30129Orientation.signs 12 0xb984b4829842425142b882b5b2852194b284915485424251))).map Grid.toRows)
private def box30129_4_gram93_run0 : Option (Grid 12) := box30129_4_gram93_run0Rows.map Grid.ofRows
private theorem box30129_4_gram93_run0_eq : (box30129_4_gram92_left.bind (run row30129Orientation.signs 12 0xb984b4829842425142b882b5b2852194b284915485424251)) = box30129_4_gram93_run0 := by decide +kernel

private theorem box30129_4_gram93_run : box30129_4_gram92_left.bind (run row30129Orientation.signs 12 0xb984b4829842425142b882b5b2852194b284915485424251) = box30129_4_gram93_run0 :=
  box30129_4_gram93_run0_eq

def box30129_4_gram93 : Tree 12 := .close 12 0xb984b4829842425142b882b5b2852194b284915485424251
private theorem box30129_4_gram93_checked : box30129_4_gram93.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram92_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram93_run (by decide +kernel)

private def box30129_4_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram92_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_4_gram94_run0 : Option (Grid 12) := box30129_4_gram94_run0Rows.map Grid.ofRows
private theorem box30129_4_gram94_run0_eq : (box30129_4_gram92_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_4_gram94_run0 := by decide +kernel

private theorem box30129_4_gram94_run : box30129_4_gram92_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_4_gram94_run0 :=
  box30129_4_gram94_run0_eq

def box30129_4_gram94 : Tree 12 := .close 1 0x8054
private theorem box30129_4_gram94_checked : box30129_4_gram94.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram92_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram94_run (by decide +kernel)

def box30129_4_gram92 : Tree 12 := .split 3 0x42b821a5a285 4 5 (147040381538387) box30129_4_gram93 box30129_4_gram94
private theorem box30129_4_gram92_checked : box30129_4_gram92.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram88_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram92_run box30129_4_gram92_left_eq box30129_4_gram92_right_eq box30129_4_gram93_checked box30129_4_gram94_checked

def box30129_4_gram88 : Tree 12 := .split 7 0xb2a521a5a28585ba86b5ba85b485 2 8 (-91713778142943) box30129_4_gram89 box30129_4_gram92
private theorem box30129_4_gram88_checked : box30129_4_gram88.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram87_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram88_run box30129_4_gram88_left_eq box30129_4_gram88_right_eq box30129_4_gram89_checked box30129_4_gram92_checked

private theorem box30129_4_gram95_run : box30129_4_gram87_right.bind (run row30129Orientation.signs 0 0x0) = box30129_4_gram87_right :=
  run_from_zero row30129Orientation.signs 0 box30129_4_gram87_right

private def box30129_4_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram87_right 0 0 4 5 (159850790940001) false).map Grid.toRows)
private def box30129_4_gram95_left : Option (Grid 12) := box30129_4_gram95_leftRows.map Grid.ofRows
private theorem box30129_4_gram95_left_eq : splitChild? row30129Orientation.signs box30129_4_gram87_right 0 0 4 5 (159850790940001) false = box30129_4_gram95_left := by decide +kernel

private def box30129_4_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram87_right 0 0 4 5 (159850790940001) true).map Grid.toRows)
private def box30129_4_gram95_right : Option (Grid 12) := box30129_4_gram95_rightRows.map Grid.ofRows
private theorem box30129_4_gram95_right_eq : splitChild? row30129Orientation.signs box30129_4_gram87_right 0 0 4 5 (159850790940001) true = box30129_4_gram95_right := by decide +kernel

private def box30129_4_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram95_left.bind (run row30129Orientation.signs 2 0xb1949154))).map Grid.toRows)
private def box30129_4_gram96_run0 : Option (Grid 12) := box30129_4_gram96_run0Rows.map Grid.ofRows
private theorem box30129_4_gram96_run0_eq : (box30129_4_gram95_left.bind (run row30129Orientation.signs 2 0xb1949154)) = box30129_4_gram96_run0 := by decide +kernel

private theorem box30129_4_gram96_run : box30129_4_gram95_left.bind (run row30129Orientation.signs 2 0xb1949154) = box30129_4_gram96_run0 :=
  box30129_4_gram96_run0_eq

private def box30129_4_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram96_run0 0 0 2 8 (-91713778142943) false).map Grid.toRows)
private def box30129_4_gram96_left : Option (Grid 12) := box30129_4_gram96_leftRows.map Grid.ofRows
private theorem box30129_4_gram96_left_eq : splitChild? row30129Orientation.signs box30129_4_gram96_run0 0 0 2 8 (-91713778142943) false = box30129_4_gram96_left := by decide +kernel

private def box30129_4_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram96_run0 0 0 2 8 (-91713778142943) true).map Grid.toRows)
private def box30129_4_gram96_right : Option (Grid 12) := box30129_4_gram96_rightRows.map Grid.ofRows
private theorem box30129_4_gram96_right_eq : splitChild? row30129Orientation.signs box30129_4_gram96_run0 0 0 2 8 (-91713778142943) true = box30129_4_gram96_right := by decide +kernel

private def box30129_4_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram96_left.bind (run row30129Orientation.signs 6 0x658286b5658286b565828652))).map Grid.toRows)
private def box30129_4_gram97_run0 : Option (Grid 12) := box30129_4_gram97_run0Rows.map Grid.ofRows
private theorem box30129_4_gram97_run0_eq : (box30129_4_gram96_left.bind (run row30129Orientation.signs 6 0x658286b5658286b565828652)) = box30129_4_gram97_run0 := by decide +kernel

private theorem box30129_4_gram97_run : box30129_4_gram96_left.bind (run row30129Orientation.signs 6 0x658286b5658286b565828652) = box30129_4_gram97_run0 :=
  box30129_4_gram97_run0_eq

private def box30129_4_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram97_run0 0 0 5 8 (-49466378692680) false).map Grid.toRows)
private def box30129_4_gram97_left : Option (Grid 12) := box30129_4_gram97_leftRows.map Grid.ofRows
private theorem box30129_4_gram97_left_eq : splitChild? row30129Orientation.signs box30129_4_gram97_run0 0 0 5 8 (-49466378692680) false = box30129_4_gram97_left := by decide +kernel

private def box30129_4_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram97_run0 0 0 5 8 (-49466378692680) true).map Grid.toRows)
private def box30129_4_gram97_right : Option (Grid 12) := box30129_4_gram97_rightRows.map Grid.ofRows
private theorem box30129_4_gram97_right_eq : splitChild? row30129Orientation.signs box30129_4_gram97_run0 0 0 5 8 (-49466378692680) true = box30129_4_gram97_right := by decide +kernel

private def box30129_4_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram97_left.bind (run row30129Orientation.signs 21 0x64b8b2942154658242b886b5b265b29421946582425121ba42b886b5ba85b485a285b185b26598546582))).map Grid.toRows)
private def box30129_4_gram98_run0 : Option (Grid 12) := box30129_4_gram98_run0Rows.map Grid.ofRows
private theorem box30129_4_gram98_run0_eq : (box30129_4_gram97_left.bind (run row30129Orientation.signs 21 0x64b8b2942154658242b886b5b265b29421946582425121ba42b886b5ba85b485a285b185b26598546582)) = box30129_4_gram98_run0 := by decide +kernel

private theorem box30129_4_gram98_run : box30129_4_gram97_left.bind (run row30129Orientation.signs 21 0x64b8b2942154658242b886b5b265b29421946582425121ba42b886b5ba85b485a285b185b26598546582) = box30129_4_gram98_run0 :=
  box30129_4_gram98_run0_eq

private def box30129_4_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram98_run0 0 0 4 5 (136958655073413) false).map Grid.toRows)
private def box30129_4_gram98_left : Option (Grid 12) := box30129_4_gram98_leftRows.map Grid.ofRows
private theorem box30129_4_gram98_left_eq : splitChild? row30129Orientation.signs box30129_4_gram98_run0 0 0 4 5 (136958655073413) false = box30129_4_gram98_left := by decide +kernel

private def box30129_4_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram98_run0 0 0 4 5 (136958655073413) true).map Grid.toRows)
private def box30129_4_gram98_right : Option (Grid 12) := box30129_4_gram98_rightRows.map Grid.ofRows
private theorem box30129_4_gram98_right_eq : splitChild? row30129Orientation.signs box30129_4_gram98_run0 0 0 4 5 (136958655073413) true = box30129_4_gram98_right := by decide +kernel

private def box30129_4_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram98_left.bind (run row30129Orientation.signs 4 0xb842b284b4824251))).map Grid.toRows)
private def box30129_4_gram99_run0 : Option (Grid 12) := box30129_4_gram99_run0Rows.map Grid.ofRows
private theorem box30129_4_gram99_run0_eq : (box30129_4_gram98_left.bind (run row30129Orientation.signs 4 0xb842b284b4824251)) = box30129_4_gram99_run0 := by decide +kernel

private theorem box30129_4_gram99_run : box30129_4_gram98_left.bind (run row30129Orientation.signs 4 0xb842b284b4824251) = box30129_4_gram99_run0 :=
  box30129_4_gram99_run0_eq

def box30129_4_gram99 : Tree 12 := .close 4 0xb842b284b4824251
private theorem box30129_4_gram99_checked : box30129_4_gram99.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram98_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram99_run (by decide +kernel)

private def box30129_4_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram98_right.bind (run row30129Orientation.signs 14 0x6451654164b8619886b581b5b1949154968264526152984261424251))).map Grid.toRows)
private def box30129_4_gram100_run0 : Option (Grid 12) := box30129_4_gram100_run0Rows.map Grid.ofRows
private theorem box30129_4_gram100_run0_eq : (box30129_4_gram98_right.bind (run row30129Orientation.signs 14 0x6451654164b8619886b581b5b1949154968264526152984261424251)) = box30129_4_gram100_run0 := by decide +kernel

private theorem box30129_4_gram100_run : box30129_4_gram98_right.bind (run row30129Orientation.signs 14 0x6451654164b8619886b581b5b1949154968264526152984261424251) = box30129_4_gram100_run0 :=
  box30129_4_gram100_run0_eq

def box30129_4_gram100 : Tree 12 := .close 14 0x6451654164b8619886b581b5b1949154968264526152984261424251
private theorem box30129_4_gram100_checked : box30129_4_gram100.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram98_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram100_run (by decide +kernel)

def box30129_4_gram98 : Tree 12 := .split 21 0x64b8b2942154658242b886b5b265b29421946582425121ba42b886b5ba85b485a285b185b26598546582 4 5 (136958655073413) box30129_4_gram99 box30129_4_gram100
private theorem box30129_4_gram98_checked : box30129_4_gram98.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram97_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram98_run box30129_4_gram98_left_eq box30129_4_gram98_right_eq box30129_4_gram99_checked box30129_4_gram100_checked

private def box30129_4_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram97_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652))).map Grid.toRows)
private def box30129_4_gram101_run0 : Option (Grid 12) := box30129_4_gram101_run0Rows.map Grid.ofRows
private theorem box30129_4_gram101_run0_eq : (box30129_4_gram97_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652)) = box30129_4_gram101_run0 := by decide +kernel

private theorem box30129_4_gram101_run : box30129_4_gram97_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652) = box30129_4_gram101_run0 :=
  box30129_4_gram101_run0_eq

def box30129_4_gram101 : Tree 12 := .close 5 0x865265b886b565828652
private theorem box30129_4_gram101_checked : box30129_4_gram101.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram97_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram101_run (by decide +kernel)

def box30129_4_gram97 : Tree 12 := .split 6 0x658286b5658286b565828652 5 8 (-49466378692680) box30129_4_gram98 box30129_4_gram101
private theorem box30129_4_gram97_checked : box30129_4_gram97.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram96_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram97_run box30129_4_gram97_left_eq box30129_4_gram97_right_eq box30129_4_gram98_checked box30129_4_gram101_checked

private def box30129_4_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram96_right.bind (run row30129Orientation.signs 20 0x86b5658286b5658286b5658286b5658286b5658286b5658286b5658286b5658286b5658286b56582))).map Grid.toRows)
private def box30129_4_gram102_run0 : Option (Grid 12) := box30129_4_gram102_run0Rows.map Grid.ofRows
private theorem box30129_4_gram102_run0_eq : (box30129_4_gram96_right.bind (run row30129Orientation.signs 20 0x86b5658286b5658286b5658286b5658286b5658286b5658286b5658286b5658286b5658286b56582)) = box30129_4_gram102_run0 := by decide +kernel

private theorem box30129_4_gram102_run : box30129_4_gram96_right.bind (run row30129Orientation.signs 20 0x86b5658286b5658286b5658286b5658286b5658286b5658286b5658286b5658286b5658286b56582) = box30129_4_gram102_run0 :=
  box30129_4_gram102_run0_eq

private def box30129_4_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram102_run0 0 0 5 8 (-49466378692680) false).map Grid.toRows)
private def box30129_4_gram102_left : Option (Grid 12) := box30129_4_gram102_leftRows.map Grid.ofRows
private theorem box30129_4_gram102_left_eq : splitChild? row30129Orientation.signs box30129_4_gram102_run0 0 0 5 8 (-49466378692680) false = box30129_4_gram102_left := by decide +kernel

private def box30129_4_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram102_run0 0 0 5 8 (-49466378692680) true).map Grid.toRows)
private def box30129_4_gram102_right : Option (Grid 12) := box30129_4_gram102_rightRows.map Grid.ofRows
private theorem box30129_4_gram102_right_eq : splitChild? row30129Orientation.signs box30129_4_gram102_run0 0 0 5 8 (-49466378692680) true = box30129_4_gram102_right := by decide +kernel

private def box30129_4_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram102_left.bind (run row30129Orientation.signs 17 0xb842425142b8b4982194b2849842425121ba42b8ba85b485b285a285b185b2656582))).map Grid.toRows)
private def box30129_4_gram103_run0 : Option (Grid 12) := box30129_4_gram103_run0Rows.map Grid.ofRows
private theorem box30129_4_gram103_run0_eq : (box30129_4_gram102_left.bind (run row30129Orientation.signs 17 0xb842425142b8b4982194b2849842425121ba42b8ba85b485b285a285b185b2656582)) = box30129_4_gram103_run0 := by decide +kernel

private theorem box30129_4_gram103_run : box30129_4_gram102_left.bind (run row30129Orientation.signs 17 0xb842425142b8b4982194b2849842425121ba42b8ba85b485b285a285b185b2656582) = box30129_4_gram103_run0 :=
  box30129_4_gram103_run0_eq

def box30129_4_gram103 : Tree 12 := .close 17 0xb842425142b8b4982194b2849842425121ba42b8ba85b485b285a285b185b2656582
private theorem box30129_4_gram103_checked : box30129_4_gram103.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram102_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram103_run (by decide +kernel)

private def box30129_4_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram102_right.bind (run row30129Orientation.signs 9 0xb265658242b886b5b265658286b5b2858652))).map Grid.toRows)
private def box30129_4_gram104_run0 : Option (Grid 12) := box30129_4_gram104_run0Rows.map Grid.ofRows
private theorem box30129_4_gram104_run0_eq : (box30129_4_gram102_right.bind (run row30129Orientation.signs 9 0xb265658242b886b5b265658286b5b2858652)) = box30129_4_gram104_run0 := by decide +kernel

private theorem box30129_4_gram104_run : box30129_4_gram102_right.bind (run row30129Orientation.signs 9 0xb265658242b886b5b265658286b5b2858652) = box30129_4_gram104_run0 :=
  box30129_4_gram104_run0_eq

private def box30129_4_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram104_run0 0 0 4 5 (136958655073413) false).map Grid.toRows)
private def box30129_4_gram104_left : Option (Grid 12) := box30129_4_gram104_leftRows.map Grid.ofRows
private theorem box30129_4_gram104_left_eq : splitChild? row30129Orientation.signs box30129_4_gram104_run0 0 0 4 5 (136958655073413) false = box30129_4_gram104_left := by decide +kernel

private def box30129_4_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram104_run0 0 0 4 5 (136958655073413) true).map Grid.toRows)
private def box30129_4_gram104_right : Option (Grid 12) := box30129_4_gram104_rightRows.map Grid.ofRows
private theorem box30129_4_gram104_right_eq : splitChild? row30129Orientation.signs box30129_4_gram104_run0 0 0 4 5 (136958655073413) true = box30129_4_gram104_right := by decide +kernel

private def box30129_4_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram104_left.bind (run row30129Orientation.signs 5 0x425142b8b48521944251))).map Grid.toRows)
private def box30129_4_gram105_run0 : Option (Grid 12) := box30129_4_gram105_run0Rows.map Grid.ofRows
private theorem box30129_4_gram105_run0_eq : (box30129_4_gram104_left.bind (run row30129Orientation.signs 5 0x425142b8b48521944251)) = box30129_4_gram105_run0 := by decide +kernel

private theorem box30129_4_gram105_run : box30129_4_gram104_left.bind (run row30129Orientation.signs 5 0x425142b8b48521944251) = box30129_4_gram105_run0 :=
  box30129_4_gram105_run0_eq

def box30129_4_gram105 : Tree 12 := .close 5 0x425142b8b48521944251
private theorem box30129_4_gram105_checked : box30129_4_gram105.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram104_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram105_run (by decide +kernel)

private def box30129_4_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram104_right.bind (run row30129Orientation.signs 12 0xb984b4829842425142b8b485218581a421949154a4514251))).map Grid.toRows)
private def box30129_4_gram106_run0 : Option (Grid 12) := box30129_4_gram106_run0Rows.map Grid.ofRows
private theorem box30129_4_gram106_run0_eq : (box30129_4_gram104_right.bind (run row30129Orientation.signs 12 0xb984b4829842425142b8b485218581a421949154a4514251)) = box30129_4_gram106_run0 := by decide +kernel

private theorem box30129_4_gram106_run : box30129_4_gram104_right.bind (run row30129Orientation.signs 12 0xb984b4829842425142b8b485218581a421949154a4514251) = box30129_4_gram106_run0 :=
  box30129_4_gram106_run0_eq

def box30129_4_gram106 : Tree 12 := .close 12 0xb984b4829842425142b8b485218581a421949154a4514251
private theorem box30129_4_gram106_checked : box30129_4_gram106.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram104_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram106_run (by decide +kernel)

def box30129_4_gram104 : Tree 12 := .split 9 0xb265658242b886b5b265658286b5b2858652 4 5 (136958655073413) box30129_4_gram105 box30129_4_gram106
private theorem box30129_4_gram104_checked : box30129_4_gram104.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram102_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram104_run box30129_4_gram104_left_eq box30129_4_gram104_right_eq box30129_4_gram105_checked box30129_4_gram106_checked

def box30129_4_gram102 : Tree 12 := .split 20 0x86b5658286b5658286b5658286b5658286b5658286b5658286b5658286b5658286b5658286b56582 5 8 (-49466378692680) box30129_4_gram103 box30129_4_gram104
private theorem box30129_4_gram102_checked : box30129_4_gram102.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram96_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram102_run box30129_4_gram102_left_eq box30129_4_gram102_right_eq box30129_4_gram103_checked box30129_4_gram104_checked

def box30129_4_gram96 : Tree 12 := .split 2 0xb1949154 2 8 (-91713778142943) box30129_4_gram97 box30129_4_gram102
private theorem box30129_4_gram96_checked : box30129_4_gram96.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram95_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram96_run box30129_4_gram96_left_eq box30129_4_gram96_right_eq box30129_4_gram97_checked box30129_4_gram102_checked

private def box30129_4_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram95_right.bind (run row30129Orientation.signs 6 0x2150504140515041b48581a4))).map Grid.toRows)
private def box30129_4_gram107_run0 : Option (Grid 12) := box30129_4_gram107_run0Rows.map Grid.ofRows
private theorem box30129_4_gram107_run0_eq : (box30129_4_gram95_right.bind (run row30129Orientation.signs 6 0x2150504140515041b48581a4)) = box30129_4_gram107_run0 := by decide +kernel

private theorem box30129_4_gram107_run : box30129_4_gram95_right.bind (run row30129Orientation.signs 6 0x2150504140515041b48581a4) = box30129_4_gram107_run0 :=
  box30129_4_gram107_run0_eq

private def box30129_4_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram107_run0 0 0 2 8 (-91713778142943) false).map Grid.toRows)
private def box30129_4_gram107_left : Option (Grid 12) := box30129_4_gram107_leftRows.map Grid.ofRows
private theorem box30129_4_gram107_left_eq : splitChild? row30129Orientation.signs box30129_4_gram107_run0 0 0 2 8 (-91713778142943) false = box30129_4_gram107_left := by decide +kernel

private def box30129_4_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram107_run0 0 0 2 8 (-91713778142943) true).map Grid.toRows)
private def box30129_4_gram107_right : Option (Grid 12) := box30129_4_gram107_rightRows.map Grid.ofRows
private theorem box30129_4_gram107_right_eq : splitChild? row30129Orientation.signs box30129_4_gram107_run0 0 0 2 8 (-91713778142943) true = box30129_4_gram107_right := by decide +kernel

private def box30129_4_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram107_left.bind (run row30129Orientation.signs 6 0x658286b5658286b565828652))).map Grid.toRows)
private def box30129_4_gram108_run0 : Option (Grid 12) := box30129_4_gram108_run0Rows.map Grid.ofRows
private theorem box30129_4_gram108_run0_eq : (box30129_4_gram107_left.bind (run row30129Orientation.signs 6 0x658286b5658286b565828652)) = box30129_4_gram108_run0 := by decide +kernel

private theorem box30129_4_gram108_run : box30129_4_gram107_left.bind (run row30129Orientation.signs 6 0x658286b5658286b565828652) = box30129_4_gram108_run0 :=
  box30129_4_gram108_run0_eq

private def box30129_4_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram108_run0 0 0 5 8 (-49466378692680) false).map Grid.toRows)
private def box30129_4_gram108_left : Option (Grid 12) := box30129_4_gram108_leftRows.map Grid.ofRows
private theorem box30129_4_gram108_left_eq : splitChild? row30129Orientation.signs box30129_4_gram108_run0 0 0 5 8 (-49466378692680) false = box30129_4_gram108_left := by decide +kernel

private def box30129_4_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram108_run0 0 0 5 8 (-49466378692680) true).map Grid.toRows)
private def box30129_4_gram108_right : Option (Grid 12) := box30129_4_gram108_rightRows.map Grid.ofRows
private theorem box30129_4_gram108_right_eq : splitChild? row30129Orientation.signs box30129_4_gram108_run0 0 0 5 8 (-49466378692680) true = box30129_4_gram108_right := by decide +kernel

private def box30129_4_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram108_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_4_gram109_run0 : Option (Grid 12) := box30129_4_gram109_run0Rows.map Grid.ofRows
private theorem box30129_4_gram109_run0_eq : (box30129_4_gram108_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_4_gram109_run0 := by decide +kernel

private theorem box30129_4_gram109_run : box30129_4_gram108_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_4_gram109_run0 :=
  box30129_4_gram109_run0_eq

def box30129_4_gram109 : Tree 12 := .close 1 0x8054
private theorem box30129_4_gram109_checked : box30129_4_gram109.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram108_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram109_run (by decide +kernel)

private def box30129_4_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram108_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652))).map Grid.toRows)
private def box30129_4_gram110_run0 : Option (Grid 12) := box30129_4_gram110_run0Rows.map Grid.ofRows
private theorem box30129_4_gram110_run0_eq : (box30129_4_gram108_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652)) = box30129_4_gram110_run0 := by decide +kernel

private theorem box30129_4_gram110_run : box30129_4_gram108_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652) = box30129_4_gram110_run0 :=
  box30129_4_gram110_run0_eq

def box30129_4_gram110 : Tree 12 := .close 5 0x865265b886b565828652
private theorem box30129_4_gram110_checked : box30129_4_gram110.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram108_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram110_run (by decide +kernel)

def box30129_4_gram108 : Tree 12 := .split 6 0x658286b5658286b565828652 5 8 (-49466378692680) box30129_4_gram109 box30129_4_gram110
private theorem box30129_4_gram108_checked : box30129_4_gram108.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram107_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram108_run box30129_4_gram108_left_eq box30129_4_gram108_right_eq box30129_4_gram109_checked box30129_4_gram110_checked

private theorem box30129_4_gram111_run : box30129_4_gram107_right.bind (run row30129Orientation.signs 0 0x0) = box30129_4_gram107_right :=
  run_from_zero row30129Orientation.signs 0 box30129_4_gram107_right

private def box30129_4_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram107_right 0 0 5 8 (-49466378692680) false).map Grid.toRows)
private def box30129_4_gram111_left : Option (Grid 12) := box30129_4_gram111_leftRows.map Grid.ofRows
private theorem box30129_4_gram111_left_eq : splitChild? row30129Orientation.signs box30129_4_gram107_right 0 0 5 8 (-49466378692680) false = box30129_4_gram111_left := by decide +kernel

private def box30129_4_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram107_right 0 0 5 8 (-49466378692680) true).map Grid.toRows)
private def box30129_4_gram111_right : Option (Grid 12) := box30129_4_gram111_rightRows.map Grid.ofRows
private theorem box30129_4_gram111_right_eq : splitChild? row30129Orientation.signs box30129_4_gram107_right 0 0 5 8 (-49466378692680) true = box30129_4_gram111_right := by decide +kernel

private def box30129_4_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram111_left.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_4_gram112_run0 : Option (Grid 12) := box30129_4_gram112_run0Rows.map Grid.ofRows
private theorem box30129_4_gram112_run0_eq : (box30129_4_gram111_left.bind (run row30129Orientation.signs 1 0x8054)) = box30129_4_gram112_run0 := by decide +kernel

private theorem box30129_4_gram112_run : box30129_4_gram111_left.bind (run row30129Orientation.signs 1 0x8054) = box30129_4_gram112_run0 :=
  box30129_4_gram112_run0_eq

def box30129_4_gram112 : Tree 12 := .close 1 0x8054
private theorem box30129_4_gram112_checked : box30129_4_gram112.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram111_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram112_run (by decide +kernel)

private def box30129_4_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram111_right.bind (run row30129Orientation.signs 12 0x42b8b265658264b886b5658286b5658286b5b28565828652))).map Grid.toRows)
private def box30129_4_gram113_run0 : Option (Grid 12) := box30129_4_gram113_run0Rows.map Grid.ofRows
private theorem box30129_4_gram113_run0_eq : (box30129_4_gram111_right.bind (run row30129Orientation.signs 12 0x42b8b265658264b886b5658286b5658286b5b28565828652)) = box30129_4_gram113_run0 := by decide +kernel

private theorem box30129_4_gram113_run : box30129_4_gram111_right.bind (run row30129Orientation.signs 12 0x42b8b265658264b886b5658286b5658286b5b28565828652) = box30129_4_gram113_run0 :=
  box30129_4_gram113_run0_eq

private def box30129_4_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram113_run0 0 0 4 5 (182742926806589) false).map Grid.toRows)
private def box30129_4_gram113_left : Option (Grid 12) := box30129_4_gram113_leftRows.map Grid.ofRows
private theorem box30129_4_gram113_left_eq : splitChild? row30129Orientation.signs box30129_4_gram113_run0 0 0 4 5 (182742926806589) false = box30129_4_gram113_left := by decide +kernel

private def box30129_4_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram113_run0 0 0 4 5 (182742926806589) true).map Grid.toRows)
private def box30129_4_gram113_right : Option (Grid 12) := box30129_4_gram113_rightRows.map Grid.ofRows
private theorem box30129_4_gram113_right_eq : splitChild? row30129Orientation.signs box30129_4_gram113_run0 0 0 4 5 (182742926806589) true = box30129_4_gram113_right := by decide +kernel

private def box30129_4_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram113_left.bind (run row30129Orientation.signs 19 0x602121b661b56085b165b284b1846184b4826482645281526152805242512185219491544251))).map Grid.toRows)
private def box30129_4_gram114_run0 : Option (Grid 12) := box30129_4_gram114_run0Rows.map Grid.ofRows
private theorem box30129_4_gram114_run0_eq : (box30129_4_gram113_left.bind (run row30129Orientation.signs 19 0x602121b661b56085b165b284b1846184b4826482645281526152805242512185219491544251)) = box30129_4_gram114_run0 := by decide +kernel

private theorem box30129_4_gram114_run : box30129_4_gram113_left.bind (run row30129Orientation.signs 19 0x602121b661b56085b165b284b1846184b4826482645281526152805242512185219491544251) = box30129_4_gram114_run0 :=
  box30129_4_gram114_run0_eq

def box30129_4_gram114 : Tree 12 := .close 19 0x602121b661b56085b165b284b1846184b4826482645281526152805242512185219491544251
private theorem box30129_4_gram114_checked : box30129_4_gram114.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram113_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram114_run (by decide +kernel)

private def box30129_4_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram113_right.bind (run row30129Orientation.signs 1 0x8054))).map Grid.toRows)
private def box30129_4_gram115_run0 : Option (Grid 12) := box30129_4_gram115_run0Rows.map Grid.ofRows
private theorem box30129_4_gram115_run0_eq : (box30129_4_gram113_right.bind (run row30129Orientation.signs 1 0x8054)) = box30129_4_gram115_run0 := by decide +kernel

private theorem box30129_4_gram115_run : box30129_4_gram113_right.bind (run row30129Orientation.signs 1 0x8054) = box30129_4_gram115_run0 :=
  box30129_4_gram115_run0_eq

def box30129_4_gram115 : Tree 12 := .close 1 0x8054
private theorem box30129_4_gram115_checked : box30129_4_gram115.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram113_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram115_run (by decide +kernel)

def box30129_4_gram113 : Tree 12 := .split 12 0x42b8b265658264b886b5658286b5658286b5b28565828652 4 5 (182742926806589) box30129_4_gram114 box30129_4_gram115
private theorem box30129_4_gram113_checked : box30129_4_gram113.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram111_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram113_run box30129_4_gram113_left_eq box30129_4_gram113_right_eq box30129_4_gram114_checked box30129_4_gram115_checked

def box30129_4_gram111 : Tree 12 := .split 0 0x0 5 8 (-49466378692680) box30129_4_gram112 box30129_4_gram113
private theorem box30129_4_gram111_checked : box30129_4_gram111.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram107_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram111_run box30129_4_gram111_left_eq box30129_4_gram111_right_eq box30129_4_gram112_checked box30129_4_gram113_checked

def box30129_4_gram107 : Tree 12 := .split 6 0x2150504140515041b48581a4 2 8 (-91713778142943) box30129_4_gram108 box30129_4_gram111
private theorem box30129_4_gram107_checked : box30129_4_gram107.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram95_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram107_run box30129_4_gram107_left_eq box30129_4_gram107_right_eq box30129_4_gram108_checked box30129_4_gram111_checked

def box30129_4_gram95 : Tree 12 := .split 0 0x0 4 5 (159850790940001) box30129_4_gram96 box30129_4_gram107
private theorem box30129_4_gram95_checked : box30129_4_gram95.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram87_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram95_run box30129_4_gram95_left_eq box30129_4_gram95_right_eq box30129_4_gram96_checked box30129_4_gram107_checked

def box30129_4_gram87 : Tree 12 := .split 0 0x0 5 8 (-81027817457450) box30129_4_gram88 box30129_4_gram95
private theorem box30129_4_gram87_checked : box30129_4_gram87.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram63_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram87_run box30129_4_gram87_left_eq box30129_4_gram87_right_eq box30129_4_gram88_checked box30129_4_gram95_checked

def box30129_4_gram63 : Tree 12 := .split 1 0xb485 2 8 (-129687539653021) box30129_4_gram64 box30129_4_gram87
theorem box30129_4_gram63_checked : box30129_4_gram63.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram63_run box30129_4_gram63_left_eq box30129_4_gram63_right_eq box30129_4_gram64_checked box30129_4_gram87_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
