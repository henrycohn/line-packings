module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18116Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18116Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18116 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18116_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18116Pattern row18116Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box18116_0_start : Option (Grid 12) := box18116_0_startRows.map Grid.ofRows
private theorem box18116_0_start_eq : (some (angleStart row18116Pattern row18116Cuts (203787883138514, 204157319045446))) = box18116_0_start := by decide +kernel

private def box18116_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_0_start.bind (run row18116Orientation.signs 15 0x215342312130321021534230213032102153904354a17481708183718041))).map Grid.toRows)
private def box18116_0_gram0_run0 : Option (Grid 12) := box18116_0_gram0_run0Rows.map Grid.ofRows
private theorem box18116_0_gram0_run0_eq : (box18116_0_start.bind (run row18116Orientation.signs 15 0x215342312130321021534230213032102153904354a17481708183718041)) = box18116_0_gram0_run0 := by decide +kernel

private theorem box18116_0_gram0_run : box18116_0_start.bind (run row18116Orientation.signs 15 0x215342312130321021534230213032102153904354a17481708183718041) = box18116_0_gram0_run0 :=
  box18116_0_gram0_run0_eq

private def box18116_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_0_gram0_run0 0 0 4 6 (-113794553694856) false).map Grid.toRows)
private def box18116_0_gram0_left : Option (Grid 12) := box18116_0_gram0_leftRows.map Grid.ofRows
private theorem box18116_0_gram0_left_eq : splitChild? row18116Orientation.signs box18116_0_gram0_run0 0 0 4 6 (-113794553694856) false = box18116_0_gram0_left := by decide +kernel

private def box18116_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_0_gram0_run0 0 0 4 6 (-113794553694856) true).map Grid.toRows)
private def box18116_0_gram0_right : Option (Grid 12) := box18116_0_gram0_rightRows.map Grid.ofRows
private theorem box18116_0_gram0_right_eq : splitChild? row18116Orientation.signs box18116_0_gram0_run0 0 0 4 6 (-113794553694856) true = box18116_0_gram0_right := by decide +kernel

private def box18116_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_0_gram0_left.bind (run row18116Orientation.signs 18 0x639054104210321063846052502121303210215321303210215321303210215321303210))).map Grid.toRows)
private def box18116_0_gram1_run0 : Option (Grid 12) := box18116_0_gram1_run0Rows.map Grid.ofRows
private theorem box18116_0_gram1_run0_eq : (box18116_0_gram0_left.bind (run row18116Orientation.signs 18 0x639054104210321063846052502121303210215321303210215321303210215321303210)) = box18116_0_gram1_run0 := by decide +kernel

private theorem box18116_0_gram1_run : box18116_0_gram0_left.bind (run row18116Orientation.signs 18 0x639054104210321063846052502121303210215321303210215321303210215321303210) = box18116_0_gram1_run0 :=
  box18116_0_gram1_run0_eq

private def box18116_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_0_gram1_run0 0 0 0 6 (96162143037582) false).map Grid.toRows)
private def box18116_0_gram1_left : Option (Grid 12) := box18116_0_gram1_leftRows.map Grid.ofRows
private theorem box18116_0_gram1_left_eq : splitChild? row18116Orientation.signs box18116_0_gram1_run0 0 0 0 6 (96162143037582) false = box18116_0_gram1_left := by decide +kernel

private def box18116_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_0_gram1_run0 0 0 0 6 (96162143037582) true).map Grid.toRows)
private def box18116_0_gram1_right : Option (Grid 12) := box18116_0_gram1_rightRows.map Grid.ofRows
private theorem box18116_0_gram1_right_eq : splitChild? row18116Orientation.signs box18116_0_gram1_run0 0 0 0 6 (96162143037582) true = box18116_0_gram1_right := by decide +kernel

private theorem box18116_0_gram2_run : box18116_0_gram1_left.bind (run row18116Orientation.signs 0 0x0) = box18116_0_gram1_left :=
  run_from_zero row18116Orientation.signs 0 box18116_0_gram1_left

private def box18116_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_0_gram1_left 0 0 4 6 (-158975936370151) false).map Grid.toRows)
private def box18116_0_gram2_left : Option (Grid 12) := box18116_0_gram2_leftRows.map Grid.ofRows
private theorem box18116_0_gram2_left_eq : splitChild? row18116Orientation.signs box18116_0_gram1_left 0 0 4 6 (-158975936370151) false = box18116_0_gram2_left := by decide +kernel

private def box18116_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_0_gram1_left 0 0 4 6 (-158975936370151) true).map Grid.toRows)
private def box18116_0_gram2_right : Option (Grid 12) := box18116_0_gram2_rightRows.map Grid.ofRows
private theorem box18116_0_gram2_right_eq : splitChild? row18116Orientation.signs box18116_0_gram1_left 0 0 4 6 (-158975936370151) true = box18116_0_gram2_right := by decide +kernel

private def box18116_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_0_gram2_left.bind (run row18116Orientation.signs 7 0x8640809660949084986490648064))).map Grid.toRows)
private def box18116_0_gram3_run0 : Option (Grid 12) := box18116_0_gram3_run0Rows.map Grid.ofRows
private theorem box18116_0_gram3_run0_eq : (box18116_0_gram2_left.bind (run row18116Orientation.signs 7 0x8640809660949084986490648064)) = box18116_0_gram3_run0 := by decide +kernel

private theorem box18116_0_gram3_run : box18116_0_gram2_left.bind (run row18116Orientation.signs 7 0x8640809660949084986490648064) = box18116_0_gram3_run0 :=
  box18116_0_gram3_run0_eq

def box18116_0_gram3 : Tree 12 := .close 7 0x8640809660949084986490648064
private theorem box18116_0_gram3_checked : box18116_0_gram3.checkToFrom row18116Orientation.signs (fun _ => false) box18116_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box18116_0_gram3_run (by decide +kernel)

private def box18116_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_0_gram2_right.bind (run row18116Orientation.signs 4 0x7643635274606540))).map Grid.toRows)
private def box18116_0_gram4_run0 : Option (Grid 12) := box18116_0_gram4_run0Rows.map Grid.ofRows
private theorem box18116_0_gram4_run0_eq : (box18116_0_gram2_right.bind (run row18116Orientation.signs 4 0x7643635274606540)) = box18116_0_gram4_run0 := by decide +kernel

private theorem box18116_0_gram4_run : box18116_0_gram2_right.bind (run row18116Orientation.signs 4 0x7643635274606540) = box18116_0_gram4_run0 :=
  box18116_0_gram4_run0_eq

def box18116_0_gram4 : Tree 12 := .close 4 0x7643635274606540
private theorem box18116_0_gram4_checked : box18116_0_gram4.checkToFrom row18116Orientation.signs (fun _ => false) box18116_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box18116_0_gram4_run (by decide +kernel)

def box18116_0_gram2 : Tree 12 := .split 0 0x0 4 6 (-158975936370151) box18116_0_gram3 box18116_0_gram4
private theorem box18116_0_gram2_checked : box18116_0_gram2.checkToFrom row18116Orientation.signs (fun _ => false) box18116_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box18116_0_gram2_run box18116_0_gram2_left_eq box18116_0_gram2_right_eq box18116_0_gram3_checked box18116_0_gram4_checked

private def box18116_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_0_gram1_right.bind (run row18116Orientation.signs 5 0x91329263615265326320))).map Grid.toRows)
private def box18116_0_gram5_run0 : Option (Grid 12) := box18116_0_gram5_run0Rows.map Grid.ofRows
private theorem box18116_0_gram5_run0_eq : (box18116_0_gram1_right.bind (run row18116Orientation.signs 5 0x91329263615265326320)) = box18116_0_gram5_run0 := by decide +kernel

private theorem box18116_0_gram5_run : box18116_0_gram1_right.bind (run row18116Orientation.signs 5 0x91329263615265326320) = box18116_0_gram5_run0 :=
  box18116_0_gram5_run0_eq

private def box18116_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_0_gram5_run0 0 0 4 6 (-158975936370151) false).map Grid.toRows)
private def box18116_0_gram5_left : Option (Grid 12) := box18116_0_gram5_leftRows.map Grid.ofRows
private theorem box18116_0_gram5_left_eq : splitChild? row18116Orientation.signs box18116_0_gram5_run0 0 0 4 6 (-158975936370151) false = box18116_0_gram5_left := by decide +kernel

private def box18116_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_0_gram5_run0 0 0 4 6 (-158975936370151) true).map Grid.toRows)
private def box18116_0_gram5_right : Option (Grid 12) := box18116_0_gram5_rightRows.map Grid.ofRows
private theorem box18116_0_gram5_right_eq : splitChild? row18116Orientation.signs box18116_0_gram5_run0 0 0 4 6 (-158975936370151) true = box18116_0_gram5_right := by decide +kernel

private def box18116_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_0_gram5_left.bind (run row18116Orientation.signs 20 0x21402130321042862186619482939263913232404286827683946394986492637263615265326340))).map Grid.toRows)
private def box18116_0_gram6_run0 : Option (Grid 12) := box18116_0_gram6_run0Rows.map Grid.ofRows
private theorem box18116_0_gram6_run0_eq : (box18116_0_gram5_left.bind (run row18116Orientation.signs 20 0x21402130321042862186619482939263913232404286827683946394986492637263615265326340)) = box18116_0_gram6_run0 := by decide +kernel

private theorem box18116_0_gram6_run : box18116_0_gram5_left.bind (run row18116Orientation.signs 20 0x21402130321042862186619482939263913232404286827683946394986492637263615265326340) = box18116_0_gram6_run0 :=
  box18116_0_gram6_run0_eq

def box18116_0_gram6 : Tree 12 := .close 20 0x21402130321042862186619482939263913232404286827683946394986492637263615265326340
private theorem box18116_0_gram6_checked : box18116_0_gram6.checkToFrom row18116Orientation.signs (fun _ => false) box18116_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box18116_0_gram6_run (by decide +kernel)

private def box18116_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_0_gram5_right.bind (run row18116Orientation.signs 10 0x4286827676817261619472639186619498646354))).map Grid.toRows)
private def box18116_0_gram7_run0 : Option (Grid 12) := box18116_0_gram7_run0Rows.map Grid.ofRows
private theorem box18116_0_gram7_run0_eq : (box18116_0_gram5_right.bind (run row18116Orientation.signs 10 0x4286827676817261619472639186619498646354)) = box18116_0_gram7_run0 := by decide +kernel

private theorem box18116_0_gram7_run : box18116_0_gram5_right.bind (run row18116Orientation.signs 10 0x4286827676817261619472639186619498646354) = box18116_0_gram7_run0 :=
  box18116_0_gram7_run0_eq

def box18116_0_gram7 : Tree 12 := .close 10 0x4286827676817261619472639186619498646354
private theorem box18116_0_gram7_checked : box18116_0_gram7.checkToFrom row18116Orientation.signs (fun _ => false) box18116_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box18116_0_gram7_run (by decide +kernel)

def box18116_0_gram5 : Tree 12 := .split 5 0x91329263615265326320 4 6 (-158975936370151) box18116_0_gram6 box18116_0_gram7
private theorem box18116_0_gram5_checked : box18116_0_gram5.checkToFrom row18116Orientation.signs (fun _ => false) box18116_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box18116_0_gram5_run box18116_0_gram5_left_eq box18116_0_gram5_right_eq box18116_0_gram6_checked box18116_0_gram7_checked

def box18116_0_gram1 : Tree 12 := .split 18 0x639054104210321063846052502121303210215321303210215321303210215321303210 0 6 (96162143037582) box18116_0_gram2 box18116_0_gram5
private theorem box18116_0_gram1_checked : box18116_0_gram1.checkToFrom row18116Orientation.signs (fun _ => false) box18116_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box18116_0_gram1_run box18116_0_gram1_left_eq box18116_0_gram1_right_eq box18116_0_gram2_checked box18116_0_gram5_checked

private def box18116_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_0_gram0_right.bind (run row18116Orientation.signs 23 0x42969286829492636372827172304210321042969286986470647263215363906497749663946052502121303210))).map Grid.toRows)
private def box18116_0_gram8_run0 : Option (Grid 12) := box18116_0_gram8_run0Rows.map Grid.ofRows
private theorem box18116_0_gram8_run0_eq : (box18116_0_gram0_right.bind (run row18116Orientation.signs 23 0x42969286829492636372827172304210321042969286986470647263215363906497749663946052502121303210)) = box18116_0_gram8_run0 := by decide +kernel

private theorem box18116_0_gram8_run : box18116_0_gram0_right.bind (run row18116Orientation.signs 23 0x42969286829492636372827172304210321042969286986470647263215363906497749663946052502121303210) = box18116_0_gram8_run0 :=
  box18116_0_gram8_run0_eq

def box18116_0_gram8 : Tree 12 := .close 23 0x42969286829492636372827172304210321042969286986470647263215363906497749663946052502121303210
private theorem box18116_0_gram8_checked : box18116_0_gram8.checkToFrom row18116Orientation.signs (fun _ => false) box18116_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box18116_0_gram8_run (by decide +kernel)

def box18116_0_gram0 : Tree 12 := .split 15 0x215342312130321021534230213032102153904354a17481708183718041 4 6 (-113794553694856) box18116_0_gram1 box18116_0_gram8
private theorem box18116_0_gram0_checked : box18116_0_gram0.checkToFrom row18116Orientation.signs (fun _ => false) box18116_0_start = true :=
  Tree.checkToFrom_split_eq box18116_0_gram0_run box18116_0_gram0_left_eq box18116_0_gram0_right_eq box18116_0_gram1_checked box18116_0_gram8_checked

def box18116_0 : CoherenceTree 12 := .box box18116_0_gram0

theorem box18116_0_checked : box18116_0.withAngles row18116Pattern row18116Orientation.signs row18116Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18116Pattern) (s := row18116Orientation.signs) (cuts := row18116Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box18116_0_gram0)
    box18116_0_start_eq box18116_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
