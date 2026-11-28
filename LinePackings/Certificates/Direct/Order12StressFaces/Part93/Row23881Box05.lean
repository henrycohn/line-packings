module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23881Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23881 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23881_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23881Pattern row23881Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box23881_5_start : Option (Grid 12) := box23881_5_startRows.map Grid.ofRows
private theorem box23881_5_start_eq : (some (angleStart row23881Pattern row23881Cuts (205635062673177, 206004498580110))) = box23881_5_start := by decide +kernel

private def box23881_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_5_start.bind (run row23881Orientation.signs 5 0x21303210213032102160))).map Grid.toRows)
private def box23881_5_gram0_run0 : Option (Grid 12) := box23881_5_gram0_run0Rows.map Grid.ofRows
private theorem box23881_5_gram0_run0_eq : (box23881_5_start.bind (run row23881Orientation.signs 5 0x21303210213032102160)) = box23881_5_gram0_run0 := by decide +kernel

private theorem box23881_5_gram0_run : box23881_5_start.bind (run row23881Orientation.signs 5 0x21303210213032102160) = box23881_5_gram0_run0 :=
  box23881_5_gram0_run0_eq

private def box23881_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_5_gram0_run0 0 0 1 11 (129127320899443) false).map Grid.toRows)
private def box23881_5_gram0_left : Option (Grid 12) := box23881_5_gram0_leftRows.map Grid.ofRows
private theorem box23881_5_gram0_left_eq : splitChild? row23881Orientation.signs box23881_5_gram0_run0 0 0 1 11 (129127320899443) false = box23881_5_gram0_left := by decide +kernel

private def box23881_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_5_gram0_run0 0 0 1 11 (129127320899443) true).map Grid.toRows)
private def box23881_5_gram0_right : Option (Grid 12) := box23881_5_gram0_rightRows.map Grid.ofRows
private theorem box23881_5_gram0_right_eq : splitChild? row23881Orientation.signs box23881_5_gram0_run0 0 0 1 11 (129127320899443) true = box23881_5_gram0_right := by decide +kernel

private def box23881_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_5_gram0_left.bind (run row23881Orientation.signs 15 0x32512130321053962153635221303210539663522130321021b521303210))).map Grid.toRows)
private def box23881_5_gram1_run0 : Option (Grid 12) := box23881_5_gram1_run0Rows.map Grid.ofRows
private theorem box23881_5_gram1_run0_eq : (box23881_5_gram0_left.bind (run row23881Orientation.signs 15 0x32512130321053962153635221303210539663522130321021b521303210)) = box23881_5_gram1_run0 := by decide +kernel

private theorem box23881_5_gram1_run : box23881_5_gram0_left.bind (run row23881Orientation.signs 15 0x32512130321053962153635221303210539663522130321021b521303210) = box23881_5_gram1_run0 :=
  box23881_5_gram1_run0_eq

def box23881_5_gram1 : Tree 12 := .close 15 0x32512130321053962153635221303210539663522130321021b521303210
private theorem box23881_5_gram1_checked : box23881_5_gram1.checkToFrom row23881Orientation.signs (fun _ => false) box23881_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box23881_5_gram1_run (by decide +kernel)

private def box23881_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_5_gram0_right.bind (run row23881Orientation.signs 5 0x50212130321021303210))).map Grid.toRows)
private def box23881_5_gram2_run0 : Option (Grid 12) := box23881_5_gram2_run0Rows.map Grid.ofRows
private theorem box23881_5_gram2_run0_eq : (box23881_5_gram0_right.bind (run row23881Orientation.signs 5 0x50212130321021303210)) = box23881_5_gram2_run0 := by decide +kernel

private theorem box23881_5_gram2_run : box23881_5_gram0_right.bind (run row23881Orientation.signs 5 0x50212130321021303210) = box23881_5_gram2_run0 :=
  box23881_5_gram2_run0_eq

private def box23881_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_5_gram2_run0 0 0 0 5 (165683688569505) false).map Grid.toRows)
private def box23881_5_gram2_left : Option (Grid 12) := box23881_5_gram2_leftRows.map Grid.ofRows
private theorem box23881_5_gram2_left_eq : splitChild? row23881Orientation.signs box23881_5_gram2_run0 0 0 0 5 (165683688569505) false = box23881_5_gram2_left := by decide +kernel

private def box23881_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23881Orientation.signs box23881_5_gram2_run0 0 0 0 5 (165683688569505) true).map Grid.toRows)
private def box23881_5_gram2_right : Option (Grid 12) := box23881_5_gram2_rightRows.map Grid.ofRows
private theorem box23881_5_gram2_right_eq : splitChild? row23881Orientation.signs box23881_5_gram2_run0 0 0 0 5 (165683688569505) true = box23881_5_gram2_right := by decide +kernel

private def box23881_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_5_gram2_left.bind (run row23881Orientation.signs 13 0x2051503121303210539621602130631032106152605250212150))).map Grid.toRows)
private def box23881_5_gram3_run0 : Option (Grid 12) := box23881_5_gram3_run0Rows.map Grid.ofRows
private theorem box23881_5_gram3_run0_eq : (box23881_5_gram2_left.bind (run row23881Orientation.signs 13 0x2051503121303210539621602130631032106152605250212150)) = box23881_5_gram3_run0 := by decide +kernel

private theorem box23881_5_gram3_run : box23881_5_gram2_left.bind (run row23881Orientation.signs 13 0x2051503121303210539621602130631032106152605250212150) = box23881_5_gram3_run0 :=
  box23881_5_gram3_run0_eq

def box23881_5_gram3 : Tree 12 := .close 13 0x2051503121303210539621602130631032106152605250212150
private theorem box23881_5_gram3_checked : box23881_5_gram3.checkToFrom row23881Orientation.signs (fun _ => false) box23881_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box23881_5_gram3_run (by decide +kernel)

private def box23881_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23881_5_gram2_right.bind (run row23881Orientation.signs 25 0x5396635253103210539621536352503121305310321053962153635250313210539663522130321053962160631060525310))).map Grid.toRows)
private def box23881_5_gram4_run0 : Option (Grid 12) := box23881_5_gram4_run0Rows.map Grid.ofRows
private theorem box23881_5_gram4_run0_eq : (box23881_5_gram2_right.bind (run row23881Orientation.signs 25 0x5396635253103210539621536352503121305310321053962153635250313210539663522130321053962160631060525310)) = box23881_5_gram4_run0 := by decide +kernel

private theorem box23881_5_gram4_run : box23881_5_gram2_right.bind (run row23881Orientation.signs 25 0x5396635253103210539621536352503121305310321053962153635250313210539663522130321053962160631060525310) = box23881_5_gram4_run0 :=
  box23881_5_gram4_run0_eq

def box23881_5_gram4 : Tree 12 := .close 25 0x5396635253103210539621536352503121305310321053962153635250313210539663522130321053962160631060525310
private theorem box23881_5_gram4_checked : box23881_5_gram4.checkToFrom row23881Orientation.signs (fun _ => false) box23881_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box23881_5_gram4_run (by decide +kernel)

def box23881_5_gram2 : Tree 12 := .split 5 0x50212130321021303210 0 5 (165683688569505) box23881_5_gram3 box23881_5_gram4
private theorem box23881_5_gram2_checked : box23881_5_gram2.checkToFrom row23881Orientation.signs (fun _ => false) box23881_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box23881_5_gram2_run box23881_5_gram2_left_eq box23881_5_gram2_right_eq box23881_5_gram3_checked box23881_5_gram4_checked

def box23881_5_gram0 : Tree 12 := .split 5 0x21303210213032102160 1 11 (129127320899443) box23881_5_gram1 box23881_5_gram2
private theorem box23881_5_gram0_checked : box23881_5_gram0.checkToFrom row23881Orientation.signs (fun _ => false) box23881_5_start = true :=
  Tree.checkToFrom_split_eq box23881_5_gram0_run box23881_5_gram0_left_eq box23881_5_gram0_right_eq box23881_5_gram1_checked box23881_5_gram2_checked

def box23881_5 : CoherenceTree 12 := .box box23881_5_gram0

theorem box23881_5_checked : box23881_5.withAngles row23881Pattern row23881Orientation.signs row23881Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23881Pattern) (s := row23881Orientation.signs) (cuts := row23881Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box23881_5_gram0)
    box23881_5_start_eq box23881_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
