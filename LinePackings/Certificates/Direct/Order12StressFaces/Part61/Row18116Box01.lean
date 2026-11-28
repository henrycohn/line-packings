module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18116Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18116Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18116 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18116_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18116Pattern row18116Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box18116_1_start : Option (Grid 12) := box18116_1_startRows.map Grid.ofRows
private theorem box18116_1_start_eq : (some (angleStart row18116Pattern row18116Cuts (204157319045446, 204526754952379))) = box18116_1_start := by decide +kernel

private def box18116_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_1_start.bind (run row18116Orientation.signs 17 0x215342312130321021534230213032102153904354a1748170818371804172302130))).map Grid.toRows)
private def box18116_1_gram0_run0 : Option (Grid 12) := box18116_1_gram0_run0Rows.map Grid.ofRows
private theorem box18116_1_gram0_run0_eq : (box18116_1_start.bind (run row18116Orientation.signs 17 0x215342312130321021534230213032102153904354a1748170818371804172302130)) = box18116_1_gram0_run0 := by decide +kernel

private theorem box18116_1_gram0_run : box18116_1_start.bind (run row18116Orientation.signs 17 0x215342312130321021534230213032102153904354a1748170818371804172302130) = box18116_1_gram0_run0 :=
  box18116_1_gram0_run0_eq

private def box18116_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_1_gram0_run0 0 0 4 6 (-114977752519980) false).map Grid.toRows)
private def box18116_1_gram0_left : Option (Grid 12) := box18116_1_gram0_leftRows.map Grid.ofRows
private theorem box18116_1_gram0_left_eq : splitChild? row18116Orientation.signs box18116_1_gram0_run0 0 0 4 6 (-114977752519980) false = box18116_1_gram0_left := by decide +kernel

private def box18116_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_1_gram0_run0 0 0 4 6 (-114977752519980) true).map Grid.toRows)
private def box18116_1_gram0_right : Option (Grid 12) := box18116_1_gram0_rightRows.map Grid.ofRows
private theorem box18116_1_gram0_right_eq : splitChild? row18116Orientation.signs box18116_1_gram0_run0 0 0 4 6 (-114977752519980) true = box18116_1_gram0_right := by decide +kernel

private def box18116_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_1_gram0_left.bind (run row18116Orientation.signs 16 0x6390541042106052502121303210215321303210215332106384215321303210))).map Grid.toRows)
private def box18116_1_gram1_run0 : Option (Grid 12) := box18116_1_gram1_run0Rows.map Grid.ofRows
private theorem box18116_1_gram1_run0_eq : (box18116_1_gram0_left.bind (run row18116Orientation.signs 16 0x6390541042106052502121303210215321303210215332106384215321303210)) = box18116_1_gram1_run0 := by decide +kernel

private theorem box18116_1_gram1_run : box18116_1_gram0_left.bind (run row18116Orientation.signs 16 0x6390541042106052502121303210215321303210215332106384215321303210) = box18116_1_gram1_run0 :=
  box18116_1_gram1_run0_eq

private def box18116_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_1_gram1_run0 0 0 0 6 (97010266317170) false).map Grid.toRows)
private def box18116_1_gram1_left : Option (Grid 12) := box18116_1_gram1_leftRows.map Grid.ofRows
private theorem box18116_1_gram1_left_eq : splitChild? row18116Orientation.signs box18116_1_gram1_run0 0 0 0 6 (97010266317170) false = box18116_1_gram1_left := by decide +kernel

private def box18116_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_1_gram1_run0 0 0 0 6 (97010266317170) true).map Grid.toRows)
private def box18116_1_gram1_right : Option (Grid 12) := box18116_1_gram1_rightRows.map Grid.ofRows
private theorem box18116_1_gram1_right_eq : splitChild? row18116Orientation.signs box18116_1_gram1_run0 0 0 0 6 (97010266317170) true = box18116_1_gram1_right := by decide +kernel

private def box18116_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_1_gram1_left.bind (run row18116Orientation.signs 1 0x6390))).map Grid.toRows)
private def box18116_1_gram2_run0 : Option (Grid 12) := box18116_1_gram2_run0Rows.map Grid.ofRows
private theorem box18116_1_gram2_run0_eq : (box18116_1_gram1_left.bind (run row18116Orientation.signs 1 0x6390)) = box18116_1_gram2_run0 := by decide +kernel

private theorem box18116_1_gram2_run : box18116_1_gram1_left.bind (run row18116Orientation.signs 1 0x6390) = box18116_1_gram2_run0 :=
  box18116_1_gram2_run0_eq

private def box18116_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_1_gram2_run0 0 0 4 6 (-159752253736180) false).map Grid.toRows)
private def box18116_1_gram2_left : Option (Grid 12) := box18116_1_gram2_leftRows.map Grid.ofRows
private theorem box18116_1_gram2_left_eq : splitChild? row18116Orientation.signs box18116_1_gram2_run0 0 0 4 6 (-159752253736180) false = box18116_1_gram2_left := by decide +kernel

private def box18116_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_1_gram2_run0 0 0 4 6 (-159752253736180) true).map Grid.toRows)
private def box18116_1_gram2_right : Option (Grid 12) := box18116_1_gram2_rightRows.map Grid.ofRows
private theorem box18116_1_gram2_right_eq : splitChild? row18116Orientation.signs box18116_1_gram2_run0 0 0 4 6 (-159752253736180) true = box18116_1_gram2_right := by decide +kernel

private def box18116_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_1_gram2_left.bind (run row18116Orientation.signs 7 0x8640809660949084986490648064))).map Grid.toRows)
private def box18116_1_gram3_run0 : Option (Grid 12) := box18116_1_gram3_run0Rows.map Grid.ofRows
private theorem box18116_1_gram3_run0_eq : (box18116_1_gram2_left.bind (run row18116Orientation.signs 7 0x8640809660949084986490648064)) = box18116_1_gram3_run0 := by decide +kernel

private theorem box18116_1_gram3_run : box18116_1_gram2_left.bind (run row18116Orientation.signs 7 0x8640809660949084986490648064) = box18116_1_gram3_run0 :=
  box18116_1_gram3_run0_eq

def box18116_1_gram3 : Tree 12 := .close 7 0x8640809660949084986490648064
private theorem box18116_1_gram3_checked : box18116_1_gram3.checkToFrom row18116Orientation.signs (fun _ => false) box18116_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box18116_1_gram3_run (by decide +kernel)

private def box18116_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_1_gram2_right.bind (run row18116Orientation.signs 4 0x7643635274606540))).map Grid.toRows)
private def box18116_1_gram4_run0 : Option (Grid 12) := box18116_1_gram4_run0Rows.map Grid.ofRows
private theorem box18116_1_gram4_run0_eq : (box18116_1_gram2_right.bind (run row18116Orientation.signs 4 0x7643635274606540)) = box18116_1_gram4_run0 := by decide +kernel

private theorem box18116_1_gram4_run : box18116_1_gram2_right.bind (run row18116Orientation.signs 4 0x7643635274606540) = box18116_1_gram4_run0 :=
  box18116_1_gram4_run0_eq

def box18116_1_gram4 : Tree 12 := .close 4 0x7643635274606540
private theorem box18116_1_gram4_checked : box18116_1_gram4.checkToFrom row18116Orientation.signs (fun _ => false) box18116_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box18116_1_gram4_run (by decide +kernel)

def box18116_1_gram2 : Tree 12 := .split 1 0x6390 4 6 (-159752253736180) box18116_1_gram3 box18116_1_gram4
private theorem box18116_1_gram2_checked : box18116_1_gram2.checkToFrom row18116Orientation.signs (fun _ => false) box18116_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box18116_1_gram2_run box18116_1_gram2_left_eq box18116_1_gram2_right_eq box18116_1_gram3_checked box18116_1_gram4_checked

private def box18116_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_1_gram1_right.bind (run row18116Orientation.signs 5 0x54105062615265326320))).map Grid.toRows)
private def box18116_1_gram5_run0 : Option (Grid 12) := box18116_1_gram5_run0Rows.map Grid.ofRows
private theorem box18116_1_gram5_run0_eq : (box18116_1_gram1_right.bind (run row18116Orientation.signs 5 0x54105062615265326320)) = box18116_1_gram5_run0 := by decide +kernel

private theorem box18116_1_gram5_run : box18116_1_gram1_right.bind (run row18116Orientation.signs 5 0x54105062615265326320) = box18116_1_gram5_run0 :=
  box18116_1_gram5_run0_eq

private def box18116_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_1_gram5_run0 0 0 4 6 (-159752253736180) false).map Grid.toRows)
private def box18116_1_gram5_left : Option (Grid 12) := box18116_1_gram5_leftRows.map Grid.ofRows
private theorem box18116_1_gram5_left_eq : splitChild? row18116Orientation.signs box18116_1_gram5_run0 0 0 4 6 (-159752253736180) false = box18116_1_gram5_left := by decide +kernel

private def box18116_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_1_gram5_run0 0 0 4 6 (-159752253736180) true).map Grid.toRows)
private def box18116_1_gram5_right : Option (Grid 12) := box18116_1_gram5_rightRows.map Grid.ofRows
private theorem box18116_1_gram5_right_eq : splitChild? row18116Orientation.signs box18116_1_gram5_run0 0 0 4 6 (-159752253736180) true = box18116_1_gram5_right := by decide +kernel

private def box18116_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_1_gram5_left.bind (run row18116Orientation.signs 18 0x421042862186619461526532913282717261619482939263726391326394986492636340))).map Grid.toRows)
private def box18116_1_gram6_run0 : Option (Grid 12) := box18116_1_gram6_run0Rows.map Grid.ofRows
private theorem box18116_1_gram6_run0_eq : (box18116_1_gram5_left.bind (run row18116Orientation.signs 18 0x421042862186619461526532913282717261619482939263726391326394986492636340)) = box18116_1_gram6_run0 := by decide +kernel

private theorem box18116_1_gram6_run : box18116_1_gram5_left.bind (run row18116Orientation.signs 18 0x421042862186619461526532913282717261619482939263726391326394986492636340) = box18116_1_gram6_run0 :=
  box18116_1_gram6_run0_eq

def box18116_1_gram6 : Tree 12 := .close 18 0x421042862186619461526532913282717261619482939263726391326394986492636340
private theorem box18116_1_gram6_checked : box18116_1_gram6.checkToFrom row18116Orientation.signs (fun _ => false) box18116_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box18116_1_gram6_run (by decide +kernel)

private def box18116_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_1_gram5_right.bind (run row18116Orientation.signs 22 0x4286829492644231324064209286428682767263768163716194635461526532639091866194918490849864))).map Grid.toRows)
private def box18116_1_gram7_run0 : Option (Grid 12) := box18116_1_gram7_run0Rows.map Grid.ofRows
private theorem box18116_1_gram7_run0_eq : (box18116_1_gram5_right.bind (run row18116Orientation.signs 22 0x4286829492644231324064209286428682767263768163716194635461526532639091866194918490849864)) = box18116_1_gram7_run0 := by decide +kernel

private theorem box18116_1_gram7_run : box18116_1_gram5_right.bind (run row18116Orientation.signs 22 0x4286829492644231324064209286428682767263768163716194635461526532639091866194918490849864) = box18116_1_gram7_run0 :=
  box18116_1_gram7_run0_eq

def box18116_1_gram7 : Tree 12 := .close 22 0x4286829492644231324064209286428682767263768163716194635461526532639091866194918490849864
private theorem box18116_1_gram7_checked : box18116_1_gram7.checkToFrom row18116Orientation.signs (fun _ => false) box18116_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box18116_1_gram7_run (by decide +kernel)

def box18116_1_gram5 : Tree 12 := .split 5 0x54105062615265326320 4 6 (-159752253736180) box18116_1_gram6 box18116_1_gram7
private theorem box18116_1_gram5_checked : box18116_1_gram5.checkToFrom row18116Orientation.signs (fun _ => false) box18116_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box18116_1_gram5_run box18116_1_gram5_left_eq box18116_1_gram5_right_eq box18116_1_gram6_checked box18116_1_gram7_checked

def box18116_1_gram1 : Tree 12 := .split 16 0x6390541042106052502121303210215321303210215332106384215321303210 0 6 (97010266317170) box18116_1_gram2 box18116_1_gram5
private theorem box18116_1_gram1_checked : box18116_1_gram1.checkToFrom row18116Orientation.signs (fun _ => false) box18116_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box18116_1_gram1_run box18116_1_gram1_left_eq box18116_1_gram1_right_eq box18116_1_gram2_checked box18116_1_gram5_checked

private def box18116_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_1_gram0_right.bind (run row18116Orientation.signs 28 0x4296928682949263637282717230421032104296928698647064726321536052502163902130321064977496748663946052502121303210))).map Grid.toRows)
private def box18116_1_gram8_run0 : Option (Grid 12) := box18116_1_gram8_run0Rows.map Grid.ofRows
private theorem box18116_1_gram8_run0_eq : (box18116_1_gram0_right.bind (run row18116Orientation.signs 28 0x4296928682949263637282717230421032104296928698647064726321536052502163902130321064977496748663946052502121303210)) = box18116_1_gram8_run0 := by decide +kernel

private theorem box18116_1_gram8_run : box18116_1_gram0_right.bind (run row18116Orientation.signs 28 0x4296928682949263637282717230421032104296928698647064726321536052502163902130321064977496748663946052502121303210) = box18116_1_gram8_run0 :=
  box18116_1_gram8_run0_eq

def box18116_1_gram8 : Tree 12 := .close 28 0x4296928682949263637282717230421032104296928698647064726321536052502163902130321064977496748663946052502121303210
private theorem box18116_1_gram8_checked : box18116_1_gram8.checkToFrom row18116Orientation.signs (fun _ => false) box18116_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box18116_1_gram8_run (by decide +kernel)

def box18116_1_gram0 : Tree 12 := .split 17 0x215342312130321021534230213032102153904354a1748170818371804172302130 4 6 (-114977752519980) box18116_1_gram1 box18116_1_gram8
private theorem box18116_1_gram0_checked : box18116_1_gram0.checkToFrom row18116Orientation.signs (fun _ => false) box18116_1_start = true :=
  Tree.checkToFrom_split_eq box18116_1_gram0_run box18116_1_gram0_left_eq box18116_1_gram0_right_eq box18116_1_gram1_checked box18116_1_gram8_checked

def box18116_1 : CoherenceTree 12 := .box box18116_1_gram0

theorem box18116_1_checked : box18116_1.withAngles row18116Pattern row18116Orientation.signs row18116Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18116Pattern) (s := row18116Orientation.signs) (cuts := row18116Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box18116_1_gram0)
    box18116_1_start_eq box18116_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
