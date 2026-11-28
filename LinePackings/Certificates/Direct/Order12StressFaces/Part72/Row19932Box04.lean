module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19932Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19932 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19932_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19932Pattern row19932Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box19932_4_start : Option (Grid 12) := box19932_4_startRows.map Grid.ofRows
private theorem box19932_4_start_eq : (some (angleStart row19932Pattern row19932Cuts (206004498580110, 206373934487043))) = box19932_4_start := by decide +kernel

private def box19932_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_4_start.bind (run row19932Orientation.signs 32 0x9062605260329271502121303210725321532130321070942153906260526032927150212130321021303210215384902130321090742153904121303210b9a763a7a9749174215365b2753121303210))).map Grid.toRows)
private def box19932_4_gram0_run0 : Option (Grid 12) := box19932_4_gram0_run0Rows.map Grid.ofRows
private theorem box19932_4_gram0_run0_eq : (box19932_4_start.bind (run row19932Orientation.signs 32 0x9062605260329271502121303210725321532130321070942153906260526032927150212130321021303210215384902130321090742153904121303210b9a763a7a9749174215365b2753121303210)) = box19932_4_gram0_run0 := by decide +kernel

private def box19932_4_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_4_gram0_run0.bind (run row19932Orientation.signs 8 0x90626052603292715021213032107253))).map Grid.toRows)
private def box19932_4_gram0_run32 : Option (Grid 12) := box19932_4_gram0_run32Rows.map Grid.ofRows
private theorem box19932_4_gram0_run32_eq : (box19932_4_gram0_run0.bind (run row19932Orientation.signs 8 0x90626052603292715021213032107253)) = box19932_4_gram0_run32 := by decide +kernel

private theorem box19932_4_gram0_run : box19932_4_start.bind (run row19932Orientation.signs 40 0x9062605260329271502121303210725321532130321070942153906260526032927150212130321021303210215384902130321090742153904121303210b9a763a7a9749174215365b2753121303210) = box19932_4_gram0_run32 :=
  run_from_eq row19932Orientation.signs 32 8 0x9062605260329271502121303210725321532130321070942153906260526032927150212130321021303210215384902130321090742153904121303210b9a763a7a9749174215365b2753121303210 box19932_4_gram0_run0_eq (box19932_4_gram0_run32_eq)

private def box19932_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_4_gram0_run32 0 0 3 6 (97564173193809) false).map Grid.toRows)
private def box19932_4_gram0_left : Option (Grid 12) := box19932_4_gram0_leftRows.map Grid.ofRows
private theorem box19932_4_gram0_left_eq : splitChild? row19932Orientation.signs box19932_4_gram0_run32 0 0 3 6 (97564173193809) false = box19932_4_gram0_left := by decide +kernel

private def box19932_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_4_gram0_run32 0 0 3 6 (97564173193809) true).map Grid.toRows)
private def box19932_4_gram0_right : Option (Grid 12) := box19932_4_gram0_rightRows.map Grid.ofRows
private theorem box19932_4_gram0_right_eq : splitChild? row19932Orientation.signs box19932_4_gram0_run32 0 0 3 6 (97564173193809) true = box19932_4_gram0_right := by decide +kernel

private def box19932_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_4_gram0_left.bind (run row19932Orientation.signs 10 0x86b960324391b9613210b1656153215361526532))).map Grid.toRows)
private def box19932_4_gram1_run0 : Option (Grid 12) := box19932_4_gram1_run0Rows.map Grid.ofRows
private theorem box19932_4_gram1_run0_eq : (box19932_4_gram0_left.bind (run row19932Orientation.signs 10 0x86b960324391b9613210b1656153215361526532)) = box19932_4_gram1_run0 := by decide +kernel

private theorem box19932_4_gram1_run : box19932_4_gram0_left.bind (run row19932Orientation.signs 10 0x86b960324391b9613210b1656153215361526532) = box19932_4_gram1_run0 :=
  box19932_4_gram1_run0_eq

private def box19932_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_4_gram1_run0 0 0 0 6 (114735998940630) false).map Grid.toRows)
private def box19932_4_gram1_left : Option (Grid 12) := box19932_4_gram1_leftRows.map Grid.ofRows
private theorem box19932_4_gram1_left_eq : splitChild? row19932Orientation.signs box19932_4_gram1_run0 0 0 0 6 (114735998940630) false = box19932_4_gram1_left := by decide +kernel

private def box19932_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_4_gram1_run0 0 0 0 6 (114735998940630) true).map Grid.toRows)
private def box19932_4_gram1_right : Option (Grid 12) := box19932_4_gram1_rightRows.map Grid.ofRows
private theorem box19932_4_gram1_right_eq : splitChild? row19932Orientation.signs box19932_4_gram1_run0 0 0 0 6 (114735998940630) true = box19932_4_gram1_right := by decide +kernel

private def box19932_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_4_gram1_left.bind (run row19932Orientation.signs 9 0xa4304310a0964096a0767094609490626480))).map Grid.toRows)
private def box19932_4_gram2_run0 : Option (Grid 12) := box19932_4_gram2_run0Rows.map Grid.ofRows
private theorem box19932_4_gram2_run0_eq : (box19932_4_gram1_left.bind (run row19932Orientation.signs 9 0xa4304310a0964096a0767094609490626480)) = box19932_4_gram2_run0 := by decide +kernel

private theorem box19932_4_gram2_run : box19932_4_gram1_left.bind (run row19932Orientation.signs 9 0xa4304310a0964096a0767094609490626480) = box19932_4_gram2_run0 :=
  box19932_4_gram2_run0_eq

def box19932_4_gram2 : Tree 12 := .close 9 0xa4304310a0964096a0767094609490626480
private theorem box19932_4_gram2_checked : box19932_4_gram2.checkToFrom row19932Orientation.signs (fun _ => false) box19932_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box19932_4_gram2_run (by decide +kernel)

private theorem box19932_4_gram3_run : box19932_4_gram1_right.bind (run row19932Orientation.signs 0 0x0) = box19932_4_gram1_right :=
  run_from_zero row19932Orientation.signs 0 box19932_4_gram1_right

private def box19932_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_4_gram1_right 0 0 3 6 (58814140639893) false).map Grid.toRows)
private def box19932_4_gram3_left : Option (Grid 12) := box19932_4_gram3_leftRows.map Grid.ofRows
private theorem box19932_4_gram3_left_eq : splitChild? row19932Orientation.signs box19932_4_gram1_right 0 0 3 6 (58814140639893) false = box19932_4_gram3_left := by decide +kernel

private def box19932_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19932Orientation.signs box19932_4_gram1_right 0 0 3 6 (58814140639893) true).map Grid.toRows)
private def box19932_4_gram3_right : Option (Grid 12) := box19932_4_gram3_rightRows.map Grid.ofRows
private theorem box19932_4_gram3_right_eq : splitChild? row19932Orientation.signs box19932_4_gram1_right 0 0 3 6 (58814140639893) true = box19932_4_gram3_right := by decide +kernel

private def box19932_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_4_gram3_left.bind (run row19932Orientation.signs 10 0x9130931093b8b3659062b961b165615361526532))).map Grid.toRows)
private def box19932_4_gram4_run0 : Option (Grid 12) := box19932_4_gram4_run0Rows.map Grid.ofRows
private theorem box19932_4_gram4_run0_eq : (box19932_4_gram3_left.bind (run row19932Orientation.signs 10 0x9130931093b8b3659062b961b165615361526532)) = box19932_4_gram4_run0 := by decide +kernel

private theorem box19932_4_gram4_run : box19932_4_gram3_left.bind (run row19932Orientation.signs 10 0x9130931093b8b3659062b961b165615361526532) = box19932_4_gram4_run0 :=
  box19932_4_gram4_run0_eq

def box19932_4_gram4 : Tree 12 := .close 10 0x9130931093b8b3659062b961b165615361526532
private theorem box19932_4_gram4_checked : box19932_4_gram4.checkToFrom row19932Orientation.signs (fun _ => false) box19932_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box19932_4_gram4_run (by decide +kernel)

private def box19932_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_4_gram3_right.bind (run row19932Orientation.signs 4 0x3120219661535362))).map Grid.toRows)
private def box19932_4_gram5_run0 : Option (Grid 12) := box19932_4_gram5_run0Rows.map Grid.ofRows
private theorem box19932_4_gram5_run0_eq : (box19932_4_gram3_right.bind (run row19932Orientation.signs 4 0x3120219661535362)) = box19932_4_gram5_run0 := by decide +kernel

private theorem box19932_4_gram5_run : box19932_4_gram3_right.bind (run row19932Orientation.signs 4 0x3120219661535362) = box19932_4_gram5_run0 :=
  box19932_4_gram5_run0_eq

def box19932_4_gram5 : Tree 12 := .close 4 0x3120219661535362
private theorem box19932_4_gram5_checked : box19932_4_gram5.checkToFrom row19932Orientation.signs (fun _ => false) box19932_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box19932_4_gram5_run (by decide +kernel)

def box19932_4_gram3 : Tree 12 := .split 0 0x0 3 6 (58814140639893) box19932_4_gram4 box19932_4_gram5
private theorem box19932_4_gram3_checked : box19932_4_gram3.checkToFrom row19932Orientation.signs (fun _ => false) box19932_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box19932_4_gram3_run box19932_4_gram3_left_eq box19932_4_gram3_right_eq box19932_4_gram4_checked box19932_4_gram5_checked

def box19932_4_gram1 : Tree 12 := .split 10 0x86b960324391b9613210b1656153215361526532 0 6 (114735998940630) box19932_4_gram2 box19932_4_gram3
private theorem box19932_4_gram1_checked : box19932_4_gram1.checkToFrom row19932Orientation.signs (fun _ => false) box19932_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box19932_4_gram1_run box19932_4_gram1_left_eq box19932_4_gram1_right_eq box19932_4_gram2_checked box19932_4_gram3_checked

private def box19932_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19932_4_gram0_right.bind (run row19932Orientation.signs 21 0x963193212130612093109210321090746073706361532153536290626052653260327091502121303210))).map Grid.toRows)
private def box19932_4_gram6_run0 : Option (Grid 12) := box19932_4_gram6_run0Rows.map Grid.ofRows
private theorem box19932_4_gram6_run0_eq : (box19932_4_gram0_right.bind (run row19932Orientation.signs 21 0x963193212130612093109210321090746073706361532153536290626052653260327091502121303210)) = box19932_4_gram6_run0 := by decide +kernel

private theorem box19932_4_gram6_run : box19932_4_gram0_right.bind (run row19932Orientation.signs 21 0x963193212130612093109210321090746073706361532153536290626052653260327091502121303210) = box19932_4_gram6_run0 :=
  box19932_4_gram6_run0_eq

def box19932_4_gram6 : Tree 12 := .close 21 0x963193212130612093109210321090746073706361532153536290626052653260327091502121303210
private theorem box19932_4_gram6_checked : box19932_4_gram6.checkToFrom row19932Orientation.signs (fun _ => false) box19932_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box19932_4_gram6_run (by decide +kernel)

def box19932_4_gram0 : Tree 12 := .split 40 0x9062605260329271502121303210725321532130321070942153906260526032927150212130321021303210215384902130321090742153904121303210b9a763a7a9749174215365b2753121303210 3 6 (97564173193809) box19932_4_gram1 box19932_4_gram6
private theorem box19932_4_gram0_checked : box19932_4_gram0.checkToFrom row19932Orientation.signs (fun _ => false) box19932_4_start = true :=
  Tree.checkToFrom_split_eq box19932_4_gram0_run box19932_4_gram0_left_eq box19932_4_gram0_right_eq box19932_4_gram1_checked box19932_4_gram6_checked

def box19932_4 : CoherenceTree 12 := .box box19932_4_gram0

theorem box19932_4_checked : box19932_4.withAngles row19932Pattern row19932Orientation.signs row19932Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19932Pattern) (s := row19932Orientation.signs) (cuts := row19932Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box19932_4_gram0)
    box19932_4_start_eq box19932_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
