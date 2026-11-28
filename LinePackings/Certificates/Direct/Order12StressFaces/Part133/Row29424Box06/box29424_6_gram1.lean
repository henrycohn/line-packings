module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box06.Bounds

/-! # Gram checks for row 29424 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram0_left.bind (run row29424Orientation.signs 2 0x76408720))).map Grid.toRows)
private def box29424_6_gram1_run0 : Option (Grid 12) := box29424_6_gram1_run0Rows.map Grid.ofRows
private theorem box29424_6_gram1_run0_eq : (box29424_6_gram0_left.bind (run row29424Orientation.signs 2 0x76408720)) = box29424_6_gram1_run0 := by decide +kernel

private theorem box29424_6_gram1_run : box29424_6_gram0_left.bind (run row29424Orientation.signs 2 0x76408720) = box29424_6_gram1_run0 :=
  box29424_6_gram1_run0_eq

private def box29424_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram1_run0 0 0 2 4 (-102085939480377) false).map Grid.toRows)
private def box29424_6_gram1_left : Option (Grid 12) := box29424_6_gram1_leftRows.map Grid.ofRows
private theorem box29424_6_gram1_left_eq : splitChild? row29424Orientation.signs box29424_6_gram1_run0 0 0 2 4 (-102085939480377) false = box29424_6_gram1_left := by decide +kernel

private def box29424_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram1_run0 0 0 2 4 (-102085939480377) true).map Grid.toRows)
private def box29424_6_gram1_right : Option (Grid 12) := box29424_6_gram1_rightRows.map Grid.ofRows
private theorem box29424_6_gram1_right_eq : splitChild? row29424Orientation.signs box29424_6_gram1_run0 0 0 2 4 (-102085939480377) true = box29424_6_gram1_right := by decide +kernel

private def box29424_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram1_left.bind (run row29424Orientation.signs 14 0x86218740814084728062423160218120217487648472423121408420))).map Grid.toRows)
private def box29424_6_gram2_run0 : Option (Grid 12) := box29424_6_gram2_run0Rows.map Grid.ofRows
private theorem box29424_6_gram2_run0_eq : (box29424_6_gram1_left.bind (run row29424Orientation.signs 14 0x86218740814084728062423160218120217487648472423121408420)) = box29424_6_gram2_run0 := by decide +kernel

private theorem box29424_6_gram2_run : box29424_6_gram1_left.bind (run row29424Orientation.signs 14 0x86218740814084728062423160218120217487648472423121408420) = box29424_6_gram2_run0 :=
  box29424_6_gram2_run0_eq

private def box29424_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram2_run0 0 0 2 4 (-139240354903860) false).map Grid.toRows)
private def box29424_6_gram2_left : Option (Grid 12) := box29424_6_gram2_leftRows.map Grid.ofRows
private theorem box29424_6_gram2_left_eq : splitChild? row29424Orientation.signs box29424_6_gram2_run0 0 0 2 4 (-139240354903860) false = box29424_6_gram2_left := by decide +kernel

private def box29424_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram2_run0 0 0 2 4 (-139240354903860) true).map Grid.toRows)
private def box29424_6_gram2_right : Option (Grid 12) := box29424_6_gram2_rightRows.map Grid.ofRows
private theorem box29424_6_gram2_right_eq : splitChild? row29424Orientation.signs box29424_6_gram2_run0 0 0 2 4 (-139240354903860) true = box29424_6_gram2_right := by decide +kernel

private def box29424_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram2_left.bind (run row29424Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29424_6_gram3_run0 : Option (Grid 12) := box29424_6_gram3_run0Rows.map Grid.ofRows
private theorem box29424_6_gram3_run0_eq : (box29424_6_gram2_left.bind (run row29424Orientation.signs 1 0x4120)) = box29424_6_gram3_run0 := by decide +kernel

private theorem box29424_6_gram3_run : box29424_6_gram2_left.bind (run row29424Orientation.signs 1 0x4120) = box29424_6_gram3_run0 :=
  box29424_6_gram3_run0_eq

def box29424_6_gram3 : Tree 12 := .close 1 0x4120
private theorem box29424_6_gram3_checked : box29424_6_gram3.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box29424_6_gram3_run (by decide +kernel)

private def box29424_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram2_right.bind (run row29424Orientation.signs 32 0x847242818140842084a7428787a581a5a48585a475a35481a47085407540a340541085a750a4a08475a3a051a470a3707540a340a140541075a850a4a084a374a051a4708540a140541050a4a084a051a47050a4a051a47085a7a18750a45471a0517541a47073407140a187a087816270625061a0517140a187a186a68460848764a682867270625061a4707140a087608461748764768270828672862176408140714060848764a082708286728042862176408140a28760848672847287427642))).map Grid.toRows)
private def box29424_6_gram4_run0 : Option (Grid 12) := box29424_6_gram4_run0Rows.map Grid.ofRows
private theorem box29424_6_gram4_run0_eq : (box29424_6_gram2_right.bind (run row29424Orientation.signs 32 0x847242818140842084a7428787a581a5a48585a475a35481a47085407540a340541085a750a4a08475a3a051a470a3707540a340a140541075a850a4a084a374a051a4708540a140541050a4a084a051a47050a4a051a47085a7a18750a45471a0517541a47073407140a187a087816270625061a0517140a187a186a68460848764a682867270625061a4707140a087608461748764768270828672862176408140714060848764a082708286728042862176408140a28760848672847287427642)) = box29424_6_gram4_run0 := by decide +kernel

private def box29424_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram4_run0.bind (run row29424Orientation.signs 32 0x847242818140842084a7428787a581a5a48585a475a35481a47085407540a340541085a750a4a08475a3a051a470a3707540a340a140541075a850a4a084a374a051a4708540a140541050a4a084a051a47050a4a051a47085a7a18750a45471a0517541a47073407140a187a087816270625061a0517140a187a186a68460848764))).map Grid.toRows)
private def box29424_6_gram4_run32 : Option (Grid 12) := box29424_6_gram4_run32Rows.map Grid.ofRows
private theorem box29424_6_gram4_run32_eq : (box29424_6_gram4_run0.bind (run row29424Orientation.signs 32 0x847242818140842084a7428787a581a5a48585a475a35481a47085407540a340541085a750a4a08475a3a051a470a3707540a340a140541075a850a4a084a374a051a4708540a140541050a4a084a051a47050a4a051a47085a7a18750a45471a0517541a47073407140a187a087816270625061a0517140a187a186a68460848764)) = box29424_6_gram4_run32 := by decide +kernel

private def box29424_6_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram4_run32.bind (run row29424Orientation.signs 32 0x847242818140842084a7428787a581a5a48585a475a35481a47085407540a340541085a750a4a08475a3a051a470a3707540a340a140541075a850a4a084a374a051))).map Grid.toRows)
private def box29424_6_gram4_run64 : Option (Grid 12) := box29424_6_gram4_run64Rows.map Grid.ofRows
private theorem box29424_6_gram4_run64_eq : (box29424_6_gram4_run32.bind (run row29424Orientation.signs 32 0x847242818140842084a7428787a581a5a48585a475a35481a47085407540a340541085a750a4a08475a3a051a470a3707540a340a140541075a850a4a084a374a051)) = box29424_6_gram4_run64 := by decide +kernel

private def box29424_6_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram4_run64.bind (run row29424Orientation.signs 1 0x8472))).map Grid.toRows)
private def box29424_6_gram4_run96 : Option (Grid 12) := box29424_6_gram4_run96Rows.map Grid.ofRows
private theorem box29424_6_gram4_run96_eq : (box29424_6_gram4_run64.bind (run row29424Orientation.signs 1 0x8472)) = box29424_6_gram4_run96 := by decide +kernel

private theorem box29424_6_gram4_run : box29424_6_gram2_right.bind (run row29424Orientation.signs 97 0x847242818140842084a7428787a581a5a48585a475a35481a47085407540a340541085a750a4a08475a3a051a470a3707540a340a140541075a850a4a084a374a051a4708540a140541050a4a084a051a47050a4a051a47085a7a18750a45471a0517541a47073407140a187a087816270625061a0517140a187a186a68460848764a682867270625061a4707140a087608461748764768270828672862176408140714060848764a082708286728042862176408140a28760848672847287427642) = box29424_6_gram4_run96 :=
  run_from_eq row29424Orientation.signs 32 65 0x847242818140842084a7428787a581a5a48585a475a35481a47085407540a340541085a750a4a08475a3a051a470a3707540a340a140541075a850a4a084a374a051a4708540a140541050a4a084a051a47050a4a051a47085a7a18750a45471a0517541a47073407140a187a087816270625061a0517140a187a186a68460848764a682867270625061a4707140a087608461748764768270828672862176408140714060848764a082708286728042862176408140a28760848672847287427642 box29424_6_gram4_run0_eq (run_from_eq row29424Orientation.signs 32 33 0x847242818140842084a7428787a581a5a48585a475a35481a47085407540a340541085a750a4a08475a3a051a470a3707540a340a140541075a850a4a084a374a051a4708540a140541050a4a084a051a47050a4a051a47085a7a18750a45471a0517541a47073407140a187a087816270625061a0517140a187a186a68460848764 box29424_6_gram4_run32_eq (run_from_eq row29424Orientation.signs 32 1 0x847242818140842084a7428787a581a5a48585a475a35481a47085407540a340541085a750a4a08475a3a051a470a3707540a340a140541075a850a4a084a374a051 box29424_6_gram4_run64_eq (box29424_6_gram4_run96_eq)))

def box29424_6_gram4 : Tree 12 := .close 97 0x847242818140842084a7428787a581a5a48585a475a35481a47085407540a340541085a750a4a08475a3a051a470a3707540a340a140541075a850a4a084a374a051a4708540a140541050a4a084a051a47050a4a051a47085a7a18750a45471a0517541a47073407140a187a087816270625061a0517140a187a186a68460848764a682867270625061a4707140a087608461748764768270828672862176408140714060848764a082708286728042862176408140a28760848672847287427642
private theorem box29424_6_gram4_checked : box29424_6_gram4.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box29424_6_gram4_run (by decide +kernel)

def box29424_6_gram2 : Tree 12 := .split 14 0x86218740814084728062423160218120217487648472423121408420 2 4 (-139240354903860) box29424_6_gram3 box29424_6_gram4
private theorem box29424_6_gram2_checked : box29424_6_gram2.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box29424_6_gram2_run box29424_6_gram2_left_eq box29424_6_gram2_right_eq box29424_6_gram3_checked box29424_6_gram4_checked

private def box29424_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram1_right.bind (run row29424Orientation.signs 5 0x80626031617484627642))).map Grid.toRows)
private def box29424_6_gram5_run0 : Option (Grid 12) := box29424_6_gram5_run0Rows.map Grid.ofRows
private theorem box29424_6_gram5_run0_eq : (box29424_6_gram1_right.bind (run row29424Orientation.signs 5 0x80626031617484627642)) = box29424_6_gram5_run0 := by decide +kernel

private theorem box29424_6_gram5_run : box29424_6_gram1_right.bind (run row29424Orientation.signs 5 0x80626031617484627642) = box29424_6_gram5_run0 :=
  box29424_6_gram5_run0_eq

private def box29424_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram5_run0 0 0 0 8 (77141644087546) false).map Grid.toRows)
private def box29424_6_gram5_left : Option (Grid 12) := box29424_6_gram5_leftRows.map Grid.ofRows
private theorem box29424_6_gram5_left_eq : splitChild? row29424Orientation.signs box29424_6_gram5_run0 0 0 0 8 (77141644087546) false = box29424_6_gram5_left := by decide +kernel

private def box29424_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram5_run0 0 0 0 8 (77141644087546) true).map Grid.toRows)
private def box29424_6_gram5_right : Option (Grid 12) := box29424_6_gram5_rightRows.map Grid.ofRows
private theorem box29424_6_gram5_right_eq : splitChild? row29424Orientation.signs box29424_6_gram5_run0 0 0 0 8 (77141644087546) true = box29424_6_gram5_right := by decide +kernel

private def box29424_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram5_left.bind (run row29424Orientation.signs 8 0x31203240423032103280217083408420))).map Grid.toRows)
private def box29424_6_gram6_run0 : Option (Grid 12) := box29424_6_gram6_run0Rows.map Grid.ofRows
private theorem box29424_6_gram6_run0_eq : (box29424_6_gram5_left.bind (run row29424Orientation.signs 8 0x31203240423032103280217083408420)) = box29424_6_gram6_run0 := by decide +kernel

private theorem box29424_6_gram6_run : box29424_6_gram5_left.bind (run row29424Orientation.signs 8 0x31203240423032103280217083408420) = box29424_6_gram6_run0 :=
  box29424_6_gram6_run0_eq

def box29424_6_gram6 : Tree 12 := .close 8 0x31203240423032103280217083408420
private theorem box29424_6_gram6_checked : box29424_6_gram6.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box29424_6_gram6_run (by decide +kernel)

private def box29424_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram5_right.bind (run row29424Orientation.signs 3 0x321083702170))).map Grid.toRows)
private def box29424_6_gram7_run0 : Option (Grid 12) := box29424_6_gram7_run0Rows.map Grid.ofRows
private theorem box29424_6_gram7_run0_eq : (box29424_6_gram5_right.bind (run row29424Orientation.signs 3 0x321083702170)) = box29424_6_gram7_run0 := by decide +kernel

private theorem box29424_6_gram7_run : box29424_6_gram5_right.bind (run row29424Orientation.signs 3 0x321083702170) = box29424_6_gram7_run0 :=
  box29424_6_gram7_run0_eq

private def box29424_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram7_run0 0 0 2 4 (-61075023783178) false).map Grid.toRows)
private def box29424_6_gram7_left : Option (Grid 12) := box29424_6_gram7_leftRows.map Grid.ofRows
private theorem box29424_6_gram7_left_eq : splitChild? row29424Orientation.signs box29424_6_gram7_run0 0 0 2 4 (-61075023783178) false = box29424_6_gram7_left := by decide +kernel

private def box29424_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_6_gram7_run0 0 0 2 4 (-61075023783178) true).map Grid.toRows)
private def box29424_6_gram7_right : Option (Grid 12) := box29424_6_gram7_rightRows.map Grid.ofRows
private theorem box29424_6_gram7_right_eq : splitChild? row29424Orientation.signs box29424_6_gram7_run0 0 0 2 4 (-61075023783178) true = box29424_6_gram7_right := by decide +kernel

private def box29424_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram7_left.bind (run row29424Orientation.signs 8 0x31203240324121402130328083408420))).map Grid.toRows)
private def box29424_6_gram8_run0 : Option (Grid 12) := box29424_6_gram8_run0Rows.map Grid.ofRows
private theorem box29424_6_gram8_run0_eq : (box29424_6_gram7_left.bind (run row29424Orientation.signs 8 0x31203240324121402130328083408420)) = box29424_6_gram8_run0 := by decide +kernel

private theorem box29424_6_gram8_run : box29424_6_gram7_left.bind (run row29424Orientation.signs 8 0x31203240324121402130328083408420) = box29424_6_gram8_run0 :=
  box29424_6_gram8_run0_eq

def box29424_6_gram8 : Tree 12 := .close 8 0x31203240324121402130328083408420
private theorem box29424_6_gram8_checked : box29424_6_gram8.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box29424_6_gram8_run (by decide +kernel)

private def box29424_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_6_gram7_right.bind (run row29424Orientation.signs 3 0x432132402140))).map Grid.toRows)
private def box29424_6_gram9_run0 : Option (Grid 12) := box29424_6_gram9_run0Rows.map Grid.ofRows
private theorem box29424_6_gram9_run0_eq : (box29424_6_gram7_right.bind (run row29424Orientation.signs 3 0x432132402140)) = box29424_6_gram9_run0 := by decide +kernel

private theorem box29424_6_gram9_run : box29424_6_gram7_right.bind (run row29424Orientation.signs 3 0x432132402140) = box29424_6_gram9_run0 :=
  box29424_6_gram9_run0_eq

def box29424_6_gram9 : Tree 12 := .close 3 0x432132402140
private theorem box29424_6_gram9_checked : box29424_6_gram9.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box29424_6_gram9_run (by decide +kernel)

def box29424_6_gram7 : Tree 12 := .split 3 0x321083702170 2 4 (-61075023783178) box29424_6_gram8 box29424_6_gram9
private theorem box29424_6_gram7_checked : box29424_6_gram7.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box29424_6_gram7_run box29424_6_gram7_left_eq box29424_6_gram7_right_eq box29424_6_gram8_checked box29424_6_gram9_checked

def box29424_6_gram5 : Tree 12 := .split 5 0x80626031617484627642 0 8 (77141644087546) box29424_6_gram6 box29424_6_gram7
private theorem box29424_6_gram5_checked : box29424_6_gram5.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box29424_6_gram5_run box29424_6_gram5_left_eq box29424_6_gram5_right_eq box29424_6_gram6_checked box29424_6_gram7_checked

def box29424_6_gram1 : Tree 12 := .split 2 0x76408720 2 4 (-102085939480377) box29424_6_gram2 box29424_6_gram5
theorem box29424_6_gram1_checked : box29424_6_gram1.checkToFrom row29424Orientation.signs (fun _ => false) box29424_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box29424_6_gram1_run box29424_6_gram1_left_eq box29424_6_gram1_right_eq box29424_6_gram2_checked box29424_6_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
