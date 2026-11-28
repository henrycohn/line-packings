module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part88.Row23107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23107 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23107_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23107Pattern row23107Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box23107_6_start : Option (Grid 12) := box23107_6_startRows.map Grid.ofRows
private theorem box23107_6_start_eq : (some (angleStart row23107Pattern row23107Cuts (206004498580110, 206373934487043))) = box23107_6_start := by decide +kernel

private def box23107_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_6_start.bind (run row23107Orientation.signs 6 0x213032107385216021303210))).map Grid.toRows)
private def box23107_6_gram0_run0 : Option (Grid 12) := box23107_6_gram0_run0Rows.map Grid.ofRows
private theorem box23107_6_gram0_run0_eq : (box23107_6_start.bind (run row23107Orientation.signs 6 0x213032107385216021303210)) = box23107_6_gram0_run0 := by decide +kernel

private theorem box23107_6_gram0_run : box23107_6_start.bind (run row23107Orientation.signs 6 0x213032107385216021303210) = box23107_6_gram0_run0 :=
  box23107_6_gram0_run0_eq

private def box23107_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_6_gram0_run0 0 0 0 7 (134970139913227) false).map Grid.toRows)
private def box23107_6_gram0_left : Option (Grid 12) := box23107_6_gram0_leftRows.map Grid.ofRows
private theorem box23107_6_gram0_left_eq : splitChild? row23107Orientation.signs box23107_6_gram0_run0 0 0 0 7 (134970139913227) false = box23107_6_gram0_left := by decide +kernel

private def box23107_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_6_gram0_run0 0 0 0 7 (134970139913227) true).map Grid.toRows)
private def box23107_6_gram0_right : Option (Grid 12) := box23107_6_gram0_rightRows.map Grid.ofRows
private theorem box23107_6_gram0_right_eq : splitChild? row23107Orientation.signs box23107_6_gram0_run0 0 0 0 7 (134970139913227) true = box23107_6_gram0_right := by decide +kernel

private def box23107_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_6_gram0_left.bind (run row23107Orientation.signs 2 0x32107032))).map Grid.toRows)
private def box23107_6_gram1_run0 : Option (Grid 12) := box23107_6_gram1_run0Rows.map Grid.ofRows
private theorem box23107_6_gram1_run0_eq : (box23107_6_gram0_left.bind (run row23107Orientation.signs 2 0x32107032)) = box23107_6_gram1_run0 := by decide +kernel

private theorem box23107_6_gram1_run : box23107_6_gram0_left.bind (run row23107Orientation.signs 2 0x32107032) = box23107_6_gram1_run0 :=
  box23107_6_gram1_run0_eq

private def box23107_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_6_gram1_run0 0 0 0 7 (99268326699121) false).map Grid.toRows)
private def box23107_6_gram1_left : Option (Grid 12) := box23107_6_gram1_leftRows.map Grid.ofRows
private theorem box23107_6_gram1_left_eq : splitChild? row23107Orientation.signs box23107_6_gram1_run0 0 0 0 7 (99268326699121) false = box23107_6_gram1_left := by decide +kernel

private def box23107_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_6_gram1_run0 0 0 0 7 (99268326699121) true).map Grid.toRows)
private def box23107_6_gram1_right : Option (Grid 12) := box23107_6_gram1_rightRows.map Grid.ofRows
private theorem box23107_6_gram1_right_eq : splitChild? row23107Orientation.signs box23107_6_gram1_run0 0 0 0 7 (99268326699121) true = box23107_6_gram1_right := by decide +kernel

private def box23107_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_6_gram1_left.bind (run row23107Orientation.signs 4 0x7531537071307320))).map Grid.toRows)
private def box23107_6_gram2_run0 : Option (Grid 12) := box23107_6_gram2_run0Rows.map Grid.ofRows
private theorem box23107_6_gram2_run0_eq : (box23107_6_gram1_left.bind (run row23107Orientation.signs 4 0x7531537071307320)) = box23107_6_gram2_run0 := by decide +kernel

private theorem box23107_6_gram2_run : box23107_6_gram1_left.bind (run row23107Orientation.signs 4 0x7531537071307320) = box23107_6_gram2_run0 :=
  box23107_6_gram2_run0_eq

def box23107_6_gram2 : Tree 12 := .close 4 0x7531537071307320
private theorem box23107_6_gram2_checked : box23107_6_gram2.checkToFrom row23107Orientation.signs (fun _ => false) box23107_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box23107_6_gram2_run (by decide +kernel)

private def box23107_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_6_gram1_right.bind (run row23107Orientation.signs 20 0x21606052507375327351713073517130735171307351713073517130735171307351713073517120))).map Grid.toRows)
private def box23107_6_gram3_run0 : Option (Grid 12) := box23107_6_gram3_run0Rows.map Grid.ofRows
private theorem box23107_6_gram3_run0_eq : (box23107_6_gram1_right.bind (run row23107Orientation.signs 20 0x21606052507375327351713073517130735171307351713073517130735171307351713073517120)) = box23107_6_gram3_run0 := by decide +kernel

private theorem box23107_6_gram3_run : box23107_6_gram1_right.bind (run row23107Orientation.signs 20 0x21606052507375327351713073517130735171307351713073517130735171307351713073517120) = box23107_6_gram3_run0 :=
  box23107_6_gram3_run0_eq

private def box23107_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_6_gram3_run0 0 0 1 2 (82336413269689) false).map Grid.toRows)
private def box23107_6_gram3_left : Option (Grid 12) := box23107_6_gram3_leftRows.map Grid.ofRows
private theorem box23107_6_gram3_left_eq : splitChild? row23107Orientation.signs box23107_6_gram3_run0 0 0 1 2 (82336413269689) false = box23107_6_gram3_left := by decide +kernel

private def box23107_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_6_gram3_run0 0 0 1 2 (82336413269689) true).map Grid.toRows)
private def box23107_6_gram3_right : Option (Grid 12) := box23107_6_gram3_rightRows.map Grid.ofRows
private theorem box23107_6_gram3_right_eq : splitChild? row23107Orientation.signs box23107_6_gram3_run0 0 0 1 2 (82336413269689) true = box23107_6_gram3_right := by decide +kernel

private def box23107_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_6_gram3_left.bind (run row23107Orientation.signs 9 0x103232512160539663526052532150213210))).map Grid.toRows)
private def box23107_6_gram4_run0 : Option (Grid 12) := box23107_6_gram4_run0Rows.map Grid.ofRows
private theorem box23107_6_gram4_run0_eq : (box23107_6_gram3_left.bind (run row23107Orientation.signs 9 0x103232512160539663526052532150213210)) = box23107_6_gram4_run0 := by decide +kernel

private theorem box23107_6_gram4_run : box23107_6_gram3_left.bind (run row23107Orientation.signs 9 0x103232512160539663526052532150213210) = box23107_6_gram4_run0 :=
  box23107_6_gram4_run0_eq

def box23107_6_gram4 : Tree 12 := .close 9 0x103232512160539663526052532150213210
private theorem box23107_6_gram4_checked : box23107_6_gram4.checkToFrom row23107Orientation.signs (fun _ => false) box23107_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box23107_6_gram4_run (by decide +kernel)

private def box23107_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_6_gram3_right.bind (run row23107Orientation.signs 8 0x75317130732032105396635221303210))).map Grid.toRows)
private def box23107_6_gram5_run0 : Option (Grid 12) := box23107_6_gram5_run0Rows.map Grid.ofRows
private theorem box23107_6_gram5_run0_eq : (box23107_6_gram3_right.bind (run row23107Orientation.signs 8 0x75317130732032105396635221303210)) = box23107_6_gram5_run0 := by decide +kernel

private theorem box23107_6_gram5_run : box23107_6_gram3_right.bind (run row23107Orientation.signs 8 0x75317130732032105396635221303210) = box23107_6_gram5_run0 :=
  box23107_6_gram5_run0_eq

def box23107_6_gram5 : Tree 12 := .close 8 0x75317130732032105396635221303210
private theorem box23107_6_gram5_checked : box23107_6_gram5.checkToFrom row23107Orientation.signs (fun _ => false) box23107_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box23107_6_gram5_run (by decide +kernel)

def box23107_6_gram3 : Tree 12 := .split 20 0x21606052507375327351713073517130735171307351713073517130735171307351713073517120 1 2 (82336413269689) box23107_6_gram4 box23107_6_gram5
private theorem box23107_6_gram3_checked : box23107_6_gram3.checkToFrom row23107Orientation.signs (fun _ => false) box23107_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box23107_6_gram3_run box23107_6_gram3_left_eq box23107_6_gram3_right_eq box23107_6_gram4_checked box23107_6_gram5_checked

def box23107_6_gram1 : Tree 12 := .split 2 0x32107032 0 7 (99268326699121) box23107_6_gram2 box23107_6_gram3
private theorem box23107_6_gram1_checked : box23107_6_gram1.checkToFrom row23107Orientation.signs (fun _ => false) box23107_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box23107_6_gram1_run box23107_6_gram1_left_eq box23107_6_gram1_right_eq box23107_6_gram2_checked box23107_6_gram3_checked

private def box23107_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_6_gram0_right.bind (run row23107Orientation.signs 8 0x60525021213032102130321021303210))).map Grid.toRows)
private def box23107_6_gram6_run0 : Option (Grid 12) := box23107_6_gram6_run0Rows.map Grid.ofRows
private theorem box23107_6_gram6_run0_eq : (box23107_6_gram0_right.bind (run row23107Orientation.signs 8 0x60525021213032102130321021303210)) = box23107_6_gram6_run0 := by decide +kernel

private theorem box23107_6_gram6_run : box23107_6_gram0_right.bind (run row23107Orientation.signs 8 0x60525021213032102130321021303210) = box23107_6_gram6_run0 :=
  box23107_6_gram6_run0_eq

private def box23107_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_6_gram6_run0 0 0 0 7 (170672037200135) false).map Grid.toRows)
private def box23107_6_gram6_left : Option (Grid 12) := box23107_6_gram6_leftRows.map Grid.ofRows
private theorem box23107_6_gram6_left_eq : splitChild? row23107Orientation.signs box23107_6_gram6_run0 0 0 0 7 (170672037200135) false = box23107_6_gram6_left := by decide +kernel

private def box23107_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_6_gram6_run0 0 0 0 7 (170672037200135) true).map Grid.toRows)
private def box23107_6_gram6_right : Option (Grid 12) := box23107_6_gram6_rightRows.map Grid.ofRows
private theorem box23107_6_gram6_right_eq : splitChild? row23107Orientation.signs box23107_6_gram6_run0 0 0 0 7 (170672037200135) true = box23107_6_gram6_right := by decide +kernel

private theorem box23107_6_gram7_run : box23107_6_gram6_left.bind (run row23107Orientation.signs 0 0x0) = box23107_6_gram6_left :=
  run_from_zero row23107Orientation.signs 0 box23107_6_gram6_left

private def box23107_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_6_gram6_left 0 0 1 2 (82171175354518) false).map Grid.toRows)
private def box23107_6_gram7_left : Option (Grid 12) := box23107_6_gram7_leftRows.map Grid.ofRows
private theorem box23107_6_gram7_left_eq : splitChild? row23107Orientation.signs box23107_6_gram6_left 0 0 1 2 (82171175354518) false = box23107_6_gram7_left := by decide +kernel

private def box23107_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_6_gram6_left 0 0 1 2 (82171175354518) true).map Grid.toRows)
private def box23107_6_gram7_right : Option (Grid 12) := box23107_6_gram7_rightRows.map Grid.ofRows
private theorem box23107_6_gram7_right_eq : splitChild? row23107Orientation.signs box23107_6_gram6_left 0 0 1 2 (82171175354518) true = box23107_6_gram7_right := by decide +kernel

private def box23107_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_6_gram7_left.bind (run row23107Orientation.signs 22 0x6395956263523251923153219160216032105396926591532153956263526052923153215021916061203210))).map Grid.toRows)
private def box23107_6_gram8_run0 : Option (Grid 12) := box23107_6_gram8_run0Rows.map Grid.ofRows
private theorem box23107_6_gram8_run0_eq : (box23107_6_gram7_left.bind (run row23107Orientation.signs 22 0x6395956263523251923153219160216032105396926591532153956263526052923153215021916061203210)) = box23107_6_gram8_run0 := by decide +kernel

private theorem box23107_6_gram8_run : box23107_6_gram7_left.bind (run row23107Orientation.signs 22 0x6395956263523251923153219160216032105396926591532153956263526052923153215021916061203210) = box23107_6_gram8_run0 :=
  box23107_6_gram8_run0_eq

def box23107_6_gram8 : Tree 12 := .close 22 0x6395956263523251923153219160216032105396926591532153956263526052923153215021916061203210
private theorem box23107_6_gram8_checked : box23107_6_gram8.checkToFrom row23107Orientation.signs (fun _ => false) box23107_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box23107_6_gram8_run (by decide +kernel)

private def box23107_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_6_gram7_right.bind (run row23107Orientation.signs 11 0x63959563635232515321213032105396635221303210))).map Grid.toRows)
private def box23107_6_gram9_run0 : Option (Grid 12) := box23107_6_gram9_run0Rows.map Grid.ofRows
private theorem box23107_6_gram9_run0_eq : (box23107_6_gram7_right.bind (run row23107Orientation.signs 11 0x63959563635232515321213032105396635221303210)) = box23107_6_gram9_run0 := by decide +kernel

private theorem box23107_6_gram9_run : box23107_6_gram7_right.bind (run row23107Orientation.signs 11 0x63959563635232515321213032105396635221303210) = box23107_6_gram9_run0 :=
  box23107_6_gram9_run0_eq

def box23107_6_gram9 : Tree 12 := .close 11 0x63959563635232515321213032105396635221303210
private theorem box23107_6_gram9_checked : box23107_6_gram9.checkToFrom row23107Orientation.signs (fun _ => false) box23107_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box23107_6_gram9_run (by decide +kernel)

def box23107_6_gram7 : Tree 12 := .split 0 0x0 1 2 (82171175354518) box23107_6_gram8 box23107_6_gram9
private theorem box23107_6_gram7_checked : box23107_6_gram7.checkToFrom row23107Orientation.signs (fun _ => false) box23107_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box23107_6_gram7_run box23107_6_gram7_left_eq box23107_6_gram7_right_eq box23107_6_gram8_checked box23107_6_gram9_checked

private theorem box23107_6_gram10_run : box23107_6_gram6_right.bind (run row23107Orientation.signs 0 0x0) = box23107_6_gram6_right :=
  run_from_zero row23107Orientation.signs 0 box23107_6_gram6_right

private def box23107_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_6_gram6_right 0 0 1 2 (82171175354518) false).map Grid.toRows)
private def box23107_6_gram10_left : Option (Grid 12) := box23107_6_gram10_leftRows.map Grid.ofRows
private theorem box23107_6_gram10_left_eq : splitChild? row23107Orientation.signs box23107_6_gram6_right 0 0 1 2 (82171175354518) false = box23107_6_gram10_left := by decide +kernel

private def box23107_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23107Orientation.signs box23107_6_gram6_right 0 0 1 2 (82171175354518) true).map Grid.toRows)
private def box23107_6_gram10_right : Option (Grid 12) := box23107_6_gram10_rightRows.map Grid.ofRows
private theorem box23107_6_gram10_right_eq : splitChild? row23107Orientation.signs box23107_6_gram6_right 0 0 1 2 (82171175354518) true = box23107_6_gram10_right := by decide +kernel

private def box23107_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_6_gram10_left.bind (run row23107Orientation.signs 22 0x6395956263523251923153219160216032105396926591532153956263526052923153215021916061203210))).map Grid.toRows)
private def box23107_6_gram11_run0 : Option (Grid 12) := box23107_6_gram11_run0Rows.map Grid.ofRows
private theorem box23107_6_gram11_run0_eq : (box23107_6_gram10_left.bind (run row23107Orientation.signs 22 0x6395956263523251923153219160216032105396926591532153956263526052923153215021916061203210)) = box23107_6_gram11_run0 := by decide +kernel

private theorem box23107_6_gram11_run : box23107_6_gram10_left.bind (run row23107Orientation.signs 22 0x6395956263523251923153219160216032105396926591532153956263526052923153215021916061203210) = box23107_6_gram11_run0 :=
  box23107_6_gram11_run0_eq

def box23107_6_gram11 : Tree 12 := .close 22 0x6395956263523251923153219160216032105396926591532153956263526052923153215021916061203210
private theorem box23107_6_gram11_checked : box23107_6_gram11.checkToFrom row23107Orientation.signs (fun _ => false) box23107_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box23107_6_gram11_run (by decide +kernel)

private def box23107_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23107_6_gram10_right.bind (run row23107Orientation.signs 11 0x63959563635232515321213032105396635221303210))).map Grid.toRows)
private def box23107_6_gram12_run0 : Option (Grid 12) := box23107_6_gram12_run0Rows.map Grid.ofRows
private theorem box23107_6_gram12_run0_eq : (box23107_6_gram10_right.bind (run row23107Orientation.signs 11 0x63959563635232515321213032105396635221303210)) = box23107_6_gram12_run0 := by decide +kernel

private theorem box23107_6_gram12_run : box23107_6_gram10_right.bind (run row23107Orientation.signs 11 0x63959563635232515321213032105396635221303210) = box23107_6_gram12_run0 :=
  box23107_6_gram12_run0_eq

def box23107_6_gram12 : Tree 12 := .close 11 0x63959563635232515321213032105396635221303210
private theorem box23107_6_gram12_checked : box23107_6_gram12.checkToFrom row23107Orientation.signs (fun _ => false) box23107_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box23107_6_gram12_run (by decide +kernel)

def box23107_6_gram10 : Tree 12 := .split 0 0x0 1 2 (82171175354518) box23107_6_gram11 box23107_6_gram12
private theorem box23107_6_gram10_checked : box23107_6_gram10.checkToFrom row23107Orientation.signs (fun _ => false) box23107_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box23107_6_gram10_run box23107_6_gram10_left_eq box23107_6_gram10_right_eq box23107_6_gram11_checked box23107_6_gram12_checked

def box23107_6_gram6 : Tree 12 := .split 8 0x60525021213032102130321021303210 0 7 (170672037200135) box23107_6_gram7 box23107_6_gram10
private theorem box23107_6_gram6_checked : box23107_6_gram6.checkToFrom row23107Orientation.signs (fun _ => false) box23107_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box23107_6_gram6_run box23107_6_gram6_left_eq box23107_6_gram6_right_eq box23107_6_gram7_checked box23107_6_gram10_checked

def box23107_6_gram0 : Tree 12 := .split 6 0x213032107385216021303210 0 7 (134970139913227) box23107_6_gram1 box23107_6_gram6
private theorem box23107_6_gram0_checked : box23107_6_gram0.checkToFrom row23107Orientation.signs (fun _ => false) box23107_6_start = true :=
  Tree.checkToFrom_split_eq box23107_6_gram0_run box23107_6_gram0_left_eq box23107_6_gram0_right_eq box23107_6_gram1_checked box23107_6_gram6_checked

def box23107_6 : CoherenceTree 12 := .box box23107_6_gram0

theorem box23107_6_checked : box23107_6.withAngles row23107Pattern row23107Orientation.signs row23107Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23107Pattern) (s := row23107Orientation.signs) (cuts := row23107Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box23107_6_gram0)
    box23107_6_start_eq box23107_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
