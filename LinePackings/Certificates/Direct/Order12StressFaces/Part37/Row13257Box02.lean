module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13257Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13257 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13257_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13257Pattern row13257Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box13257_2_start : Option (Grid 12) := box13257_2_startRows.map Grid.ofRows
private theorem box13257_2_start_eq : (some (angleStart row13257Pattern row13257Cuts (204896190859312, 205265626766245))) = box13257_2_start := by decide +kernel

private def box13257_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_2_start.bind (run row13257Orientation.signs 14 0x4376637161202130321084a9617421303210a8b997b461a421303210))).map Grid.toRows)
private def box13257_2_gram0_run0 : Option (Grid 12) := box13257_2_gram0_run0Rows.map Grid.ofRows
private theorem box13257_2_gram0_run0_eq : (box13257_2_start.bind (run row13257Orientation.signs 14 0x4376637161202130321084a9617421303210a8b997b461a421303210)) = box13257_2_gram0_run0 := by decide +kernel

private theorem box13257_2_gram0_run : box13257_2_start.bind (run row13257Orientation.signs 14 0x4376637161202130321084a9617421303210a8b997b461a421303210) = box13257_2_gram0_run0 :=
  box13257_2_gram0_run0_eq

private def box13257_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_2_gram0_run0 0 0 3 9 (111046945961443) false).map Grid.toRows)
private def box13257_2_gram0_left : Option (Grid 12) := box13257_2_gram0_leftRows.map Grid.ofRows
private theorem box13257_2_gram0_left_eq : splitChild? row13257Orientation.signs box13257_2_gram0_run0 0 0 3 9 (111046945961443) false = box13257_2_gram0_left := by decide +kernel

private def box13257_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_2_gram0_run0 0 0 3 9 (111046945961443) true).map Grid.toRows)
private def box13257_2_gram0_right : Option (Grid 12) := box13257_2_gram0_rightRows.map Grid.ofRows
private theorem box13257_2_gram0_right_eq : splitChild? row13257Orientation.signs box13257_2_gram0_run0 0 0 3 9 (111046945961443) true = box13257_2_gram0_right := by decide +kernel

private def box13257_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_2_gram0_left.bind (run row13257Orientation.signs 2 0x43104031))).map Grid.toRows)
private def box13257_2_gram1_run0 : Option (Grid 12) := box13257_2_gram1_run0Rows.map Grid.ofRows
private theorem box13257_2_gram1_run0_eq : (box13257_2_gram0_left.bind (run row13257Orientation.signs 2 0x43104031)) = box13257_2_gram1_run0 := by decide +kernel

private theorem box13257_2_gram1_run : box13257_2_gram0_left.bind (run row13257Orientation.signs 2 0x43104031) = box13257_2_gram1_run0 :=
  box13257_2_gram1_run0_eq

private def box13257_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_2_gram1_run0 0 0 3 4 (91928503884149) false).map Grid.toRows)
private def box13257_2_gram1_left : Option (Grid 12) := box13257_2_gram1_leftRows.map Grid.ofRows
private theorem box13257_2_gram1_left_eq : splitChild? row13257Orientation.signs box13257_2_gram1_run0 0 0 3 4 (91928503884149) false = box13257_2_gram1_left := by decide +kernel

private def box13257_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_2_gram1_run0 0 0 3 4 (91928503884149) true).map Grid.toRows)
private def box13257_2_gram1_right : Option (Grid 12) := box13257_2_gram1_rightRows.map Grid.ofRows
private theorem box13257_2_gram1_right_eq : splitChild? row13257Orientation.signs box13257_2_gram1_run0 0 0 3 4 (91928503884149) true = box13257_2_gram1_right := by decide +kernel

private def box13257_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_2_gram1_left.bind (run row13257Orientation.signs 10 0x7643647174614361634064306130607470434031))).map Grid.toRows)
private def box13257_2_gram2_run0 : Option (Grid 12) := box13257_2_gram2_run0Rows.map Grid.ofRows
private theorem box13257_2_gram2_run0_eq : (box13257_2_gram1_left.bind (run row13257Orientation.signs 10 0x7643647174614361634064306130607470434031)) = box13257_2_gram2_run0 := by decide +kernel

private theorem box13257_2_gram2_run : box13257_2_gram1_left.bind (run row13257Orientation.signs 10 0x7643647174614361634064306130607470434031) = box13257_2_gram2_run0 :=
  box13257_2_gram2_run0_eq

def box13257_2_gram2 : Tree 12 := .close 10 0x7643647174614361634064306130607470434031
private theorem box13257_2_gram2_checked : box13257_2_gram2.checkToFrom row13257Orientation.signs (fun _ => false) box13257_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box13257_2_gram2_run (by decide +kernel)

private def box13257_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_2_gram1_right.bind (run row13257Orientation.signs 7 0x4310407660747043403143104031))).map Grid.toRows)
private def box13257_2_gram3_run0 : Option (Grid 12) := box13257_2_gram3_run0Rows.map Grid.ofRows
private theorem box13257_2_gram3_run0_eq : (box13257_2_gram1_right.bind (run row13257Orientation.signs 7 0x4310407660747043403143104031)) = box13257_2_gram3_run0 := by decide +kernel

private theorem box13257_2_gram3_run : box13257_2_gram1_right.bind (run row13257Orientation.signs 7 0x4310407660747043403143104031) = box13257_2_gram3_run0 :=
  box13257_2_gram3_run0_eq

def box13257_2_gram3 : Tree 12 := .close 7 0x4310407660747043403143104031
private theorem box13257_2_gram3_checked : box13257_2_gram3.checkToFrom row13257Orientation.signs (fun _ => false) box13257_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box13257_2_gram3_run (by decide +kernel)

def box13257_2_gram1 : Tree 12 := .split 2 0x43104031 3 4 (91928503884149) box13257_2_gram2 box13257_2_gram3
private theorem box13257_2_gram1_checked : box13257_2_gram1.checkToFrom row13257Orientation.signs (fun _ => false) box13257_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box13257_2_gram1_run box13257_2_gram1_left_eq box13257_2_gram1_right_eq box13257_2_gram2_checked box13257_2_gram3_checked

private def box13257_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_2_gram0_right.bind (run row13257Orientation.signs 6 0x431040314310403143104031))).map Grid.toRows)
private def box13257_2_gram4_run0 : Option (Grid 12) := box13257_2_gram4_run0Rows.map Grid.ofRows
private theorem box13257_2_gram4_run0_eq : (box13257_2_gram0_right.bind (run row13257Orientation.signs 6 0x431040314310403143104031)) = box13257_2_gram4_run0 := by decide +kernel

private theorem box13257_2_gram4_run : box13257_2_gram0_right.bind (run row13257Orientation.signs 6 0x431040314310403143104031) = box13257_2_gram4_run0 :=
  box13257_2_gram4_run0_eq

private def box13257_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_2_gram4_run0 0 0 3 4 (91928503884149) false).map Grid.toRows)
private def box13257_2_gram4_left : Option (Grid 12) := box13257_2_gram4_leftRows.map Grid.ofRows
private theorem box13257_2_gram4_left_eq : splitChild? row13257Orientation.signs box13257_2_gram4_run0 0 0 3 4 (91928503884149) false = box13257_2_gram4_left := by decide +kernel

private def box13257_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13257Orientation.signs box13257_2_gram4_run0 0 0 3 4 (91928503884149) true).map Grid.toRows)
private def box13257_2_gram4_right : Option (Grid 12) := box13257_2_gram4_rightRows.map Grid.ofRows
private theorem box13257_2_gram4_right_eq : splitChild? row13257Orientation.signs box13257_2_gram4_run0 0 0 3 4 (91928503884149) true = box13257_2_gram4_right := by decide +kernel

private def box13257_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_2_gram4_left.bind (run row13257Orientation.signs 10 0x7643647174614361634064306130607470434031))).map Grid.toRows)
private def box13257_2_gram5_run0 : Option (Grid 12) := box13257_2_gram5_run0Rows.map Grid.ofRows
private theorem box13257_2_gram5_run0_eq : (box13257_2_gram4_left.bind (run row13257Orientation.signs 10 0x7643647174614361634064306130607470434031)) = box13257_2_gram5_run0 := by decide +kernel

private theorem box13257_2_gram5_run : box13257_2_gram4_left.bind (run row13257Orientation.signs 10 0x7643647174614361634064306130607470434031) = box13257_2_gram5_run0 :=
  box13257_2_gram5_run0_eq

def box13257_2_gram5 : Tree 12 := .close 10 0x7643647174614361634064306130607470434031
private theorem box13257_2_gram5_checked : box13257_2_gram5.checkToFrom row13257Orientation.signs (fun _ => false) box13257_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box13257_2_gram5_run (by decide +kernel)

private def box13257_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13257_2_gram4_right.bind (run row13257Orientation.signs 14 0xb097b094907470649783b04390437043904160414031874043104031))).map Grid.toRows)
private def box13257_2_gram6_run0 : Option (Grid 12) := box13257_2_gram6_run0Rows.map Grid.ofRows
private theorem box13257_2_gram6_run0_eq : (box13257_2_gram4_right.bind (run row13257Orientation.signs 14 0xb097b094907470649783b04390437043904160414031874043104031)) = box13257_2_gram6_run0 := by decide +kernel

private theorem box13257_2_gram6_run : box13257_2_gram4_right.bind (run row13257Orientation.signs 14 0xb097b094907470649783b04390437043904160414031874043104031) = box13257_2_gram6_run0 :=
  box13257_2_gram6_run0_eq

def box13257_2_gram6 : Tree 12 := .close 14 0xb097b094907470649783b04390437043904160414031874043104031
private theorem box13257_2_gram6_checked : box13257_2_gram6.checkToFrom row13257Orientation.signs (fun _ => false) box13257_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box13257_2_gram6_run (by decide +kernel)

def box13257_2_gram4 : Tree 12 := .split 6 0x431040314310403143104031 3 4 (91928503884149) box13257_2_gram5 box13257_2_gram6
private theorem box13257_2_gram4_checked : box13257_2_gram4.checkToFrom row13257Orientation.signs (fun _ => false) box13257_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box13257_2_gram4_run box13257_2_gram4_left_eq box13257_2_gram4_right_eq box13257_2_gram5_checked box13257_2_gram6_checked

def box13257_2_gram0 : Tree 12 := .split 14 0x4376637161202130321084a9617421303210a8b997b461a421303210 3 9 (111046945961443) box13257_2_gram1 box13257_2_gram4
private theorem box13257_2_gram0_checked : box13257_2_gram0.checkToFrom row13257Orientation.signs (fun _ => false) box13257_2_start = true :=
  Tree.checkToFrom_split_eq box13257_2_gram0_run box13257_2_gram0_left_eq box13257_2_gram0_right_eq box13257_2_gram1_checked box13257_2_gram4_checked

def box13257_2 : CoherenceTree 12 := .box box13257_2_gram0

theorem box13257_2_checked : box13257_2.withAngles row13257Pattern row13257Orientation.signs row13257Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13257Pattern) (s := row13257Orientation.signs) (cuts := row13257Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box13257_2_gram0)
    box13257_2_start_eq box13257_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
