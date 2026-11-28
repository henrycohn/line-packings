module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17151Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17151Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17151 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17151_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17151Pattern row17151Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box17151_1_start : Option (Grid 12) := box17151_1_startRows.map Grid.ofRows
private theorem box17151_1_start_eq : (some (angleStart row17151Pattern row17151Cuts (205265626766245, 205635062673177))) = box17151_1_start := by decide +kernel

private def box17151_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_1_start.bind (run row17151Orientation.signs 19 0x74a676a440212140321074a6428676a484b274a6428676a484624021214082b674a684b27642))).map Grid.toRows)
private def box17151_1_gram0_run0 : Option (Grid 12) := box17151_1_gram0_run0Rows.map Grid.ofRows
private theorem box17151_1_gram0_run0_eq : (box17151_1_start.bind (run row17151Orientation.signs 19 0x74a676a440212140321074a6428676a484b274a6428676a484624021214082b674a684b27642)) = box17151_1_gram0_run0 := by decide +kernel

private theorem box17151_1_gram0_run : box17151_1_start.bind (run row17151Orientation.signs 19 0x74a676a440212140321074a6428676a484b274a6428676a484624021214082b674a684b27642) = box17151_1_gram0_run0 :=
  box17151_1_gram0_run0_eq

private def box17151_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_1_gram0_run0 0 0 2 9 (-113378615888700) false).map Grid.toRows)
private def box17151_1_gram0_left : Option (Grid 12) := box17151_1_gram0_leftRows.map Grid.ofRows
private theorem box17151_1_gram0_left_eq : splitChild? row17151Orientation.signs box17151_1_gram0_run0 0 0 2 9 (-113378615888700) false = box17151_1_gram0_left := by decide +kernel

private def box17151_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_1_gram0_run0 0 0 2 9 (-113378615888700) true).map Grid.toRows)
private def box17151_1_gram0_right : Option (Grid 12) := box17151_1_gram0_rightRows.map Grid.ofRows
private theorem box17151_1_gram0_right_eq : splitChild? row17151Orientation.signs box17151_1_gram0_run0 0 0 2 9 (-113378615888700) true = box17151_1_gram0_right := by decide +kernel

private def box17151_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_1_gram0_left.bind (run row17151Orientation.signs 10 0x4072709274a994b674a6b29576a49283b9823290))).map Grid.toRows)
private def box17151_1_gram1_run0 : Option (Grid 12) := box17151_1_gram1_run0Rows.map Grid.ofRows
private theorem box17151_1_gram1_run0_eq : (box17151_1_gram0_left.bind (run row17151Orientation.signs 10 0x4072709274a994b674a6b29576a49283b9823290)) = box17151_1_gram1_run0 := by decide +kernel

private theorem box17151_1_gram1_run : box17151_1_gram0_left.bind (run row17151Orientation.signs 10 0x4072709274a994b674a6b29576a49283b9823290) = box17151_1_gram1_run0 :=
  box17151_1_gram1_run0_eq

private def box17151_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_1_gram1_run0 0 0 2 3 (77161981001873) false).map Grid.toRows)
private def box17151_1_gram1_left : Option (Grid 12) := box17151_1_gram1_leftRows.map Grid.ofRows
private theorem box17151_1_gram1_left_eq : splitChild? row17151Orientation.signs box17151_1_gram1_run0 0 0 2 3 (77161981001873) false = box17151_1_gram1_left := by decide +kernel

private def box17151_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_1_gram1_run0 0 0 2 3 (77161981001873) true).map Grid.toRows)
private def box17151_1_gram1_right : Option (Grid 12) := box17151_1_gram1_rightRows.map Grid.ofRows
private theorem box17151_1_gram1_right_eq : splitChild? row17151Orientation.signs box17151_1_gram1_run0 0 0 2 3 (77161981001873) true = box17151_1_gram1_right := by decide +kernel

private def box17151_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_1_gram1_left.bind (run row17151Orientation.signs 9 0xa064a04140314310a09743b2a072a2812130))).map Grid.toRows)
private def box17151_1_gram2_run0 : Option (Grid 12) := box17151_1_gram2_run0Rows.map Grid.ofRows
private theorem box17151_1_gram2_run0_eq : (box17151_1_gram1_left.bind (run row17151Orientation.signs 9 0xa064a04140314310a09743b2a072a2812130)) = box17151_1_gram2_run0 := by decide +kernel

private theorem box17151_1_gram2_run : box17151_1_gram1_left.bind (run row17151Orientation.signs 9 0xa064a04140314310a09743b2a072a2812130) = box17151_1_gram2_run0 :=
  box17151_1_gram2_run0_eq

def box17151_1_gram2 : Tree 12 := .close 9 0xa064a04140314310a09743b2a072a2812130
private theorem box17151_1_gram2_checked : box17151_1_gram2.checkToFrom row17151Orientation.signs (fun _ => false) box17151_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box17151_1_gram2_run (by decide +kernel)

private def box17151_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_1_gram1_right.bind (run row17151Orientation.signs 10 0x428774a6428676a4764274328421432121304310))).map Grid.toRows)
private def box17151_1_gram3_run0 : Option (Grid 12) := box17151_1_gram3_run0Rows.map Grid.ofRows
private theorem box17151_1_gram3_run0_eq : (box17151_1_gram1_right.bind (run row17151Orientation.signs 10 0x428774a6428676a4764274328421432121304310)) = box17151_1_gram3_run0 := by decide +kernel

private theorem box17151_1_gram3_run : box17151_1_gram1_right.bind (run row17151Orientation.signs 10 0x428774a6428676a4764274328421432121304310) = box17151_1_gram3_run0 :=
  box17151_1_gram3_run0_eq

def box17151_1_gram3 : Tree 12 := .close 10 0x428774a6428676a4764274328421432121304310
private theorem box17151_1_gram3_checked : box17151_1_gram3.checkToFrom row17151Orientation.signs (fun _ => false) box17151_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box17151_1_gram3_run (by decide +kernel)

def box17151_1_gram1 : Tree 12 := .split 10 0x4072709274a994b674a6b29576a49283b9823290 2 3 (77161981001873) box17151_1_gram2 box17151_1_gram3
private theorem box17151_1_gram1_checked : box17151_1_gram1.checkToFrom row17151Orientation.signs (fun _ => false) box17151_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box17151_1_gram1_run box17151_1_gram1_left_eq box17151_1_gram1_right_eq box17151_1_gram2_checked box17151_1_gram3_checked

private theorem box17151_1_gram4_run : box17151_1_gram0_right.bind (run row17151Orientation.signs 0 0x0) = box17151_1_gram0_right :=
  run_from_zero row17151Orientation.signs 0 box17151_1_gram0_right

private def box17151_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_1_gram0_right 0 0 2 3 (81617973307738) false).map Grid.toRows)
private def box17151_1_gram4_left : Option (Grid 12) := box17151_1_gram4_leftRows.map Grid.ofRows
private theorem box17151_1_gram4_left_eq : splitChild? row17151Orientation.signs box17151_1_gram0_right 0 0 2 3 (81617973307738) false = box17151_1_gram4_left := by decide +kernel

private def box17151_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17151Orientation.signs box17151_1_gram0_right 0 0 2 3 (81617973307738) true).map Grid.toRows)
private def box17151_1_gram4_right : Option (Grid 12) := box17151_1_gram4_rightRows.map Grid.ofRows
private theorem box17151_1_gram4_right_eq : splitChild? row17151Orientation.signs box17151_1_gram0_right 0 0 2 3 (81617973307738) true = box17151_1_gram4_right := by decide +kernel

private def box17151_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_1_gram4_left.bind (run row17151Orientation.signs 22 0x432121303210329882a742a6a2b421844382ba628462a842a281842182a742a6a821a2979283b253a2812130))).map Grid.toRows)
private def box17151_1_gram5_run0 : Option (Grid 12) := box17151_1_gram5_run0Rows.map Grid.ofRows
private theorem box17151_1_gram5_run0_eq : (box17151_1_gram4_left.bind (run row17151Orientation.signs 22 0x432121303210329882a742a6a2b421844382ba628462a842a281842182a742a6a821a2979283b253a2812130)) = box17151_1_gram5_run0 := by decide +kernel

private theorem box17151_1_gram5_run : box17151_1_gram4_left.bind (run row17151Orientation.signs 22 0x432121303210329882a742a6a2b421844382ba628462a842a281842182a742a6a821a2979283b253a2812130) = box17151_1_gram5_run0 :=
  box17151_1_gram5_run0_eq

def box17151_1_gram5 : Tree 12 := .close 22 0x432121303210329882a742a6a2b421844382ba628462a842a281842182a742a6a821a2979283b253a2812130
private theorem box17151_1_gram5_checked : box17151_1_gram5.checkToFrom row17151Orientation.signs (fun _ => false) box17151_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box17151_1_gram5_run (by decide +kernel)

private def box17151_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17151_1_gram4_right.bind (run row17151Orientation.signs 12 0x428774a6428676a482648642743232418421432121304320))).map Grid.toRows)
private def box17151_1_gram6_run0 : Option (Grid 12) := box17151_1_gram6_run0Rows.map Grid.ofRows
private theorem box17151_1_gram6_run0_eq : (box17151_1_gram4_right.bind (run row17151Orientation.signs 12 0x428774a6428676a482648642743232418421432121304320)) = box17151_1_gram6_run0 := by decide +kernel

private theorem box17151_1_gram6_run : box17151_1_gram4_right.bind (run row17151Orientation.signs 12 0x428774a6428676a482648642743232418421432121304320) = box17151_1_gram6_run0 :=
  box17151_1_gram6_run0_eq

def box17151_1_gram6 : Tree 12 := .close 12 0x428774a6428676a482648642743232418421432121304320
private theorem box17151_1_gram6_checked : box17151_1_gram6.checkToFrom row17151Orientation.signs (fun _ => false) box17151_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box17151_1_gram6_run (by decide +kernel)

def box17151_1_gram4 : Tree 12 := .split 0 0x0 2 3 (81617973307738) box17151_1_gram5 box17151_1_gram6
private theorem box17151_1_gram4_checked : box17151_1_gram4.checkToFrom row17151Orientation.signs (fun _ => false) box17151_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box17151_1_gram4_run box17151_1_gram4_left_eq box17151_1_gram4_right_eq box17151_1_gram5_checked box17151_1_gram6_checked

def box17151_1_gram0 : Tree 12 := .split 19 0x74a676a440212140321074a6428676a484b274a6428676a484624021214082b674a684b27642 2 9 (-113378615888700) box17151_1_gram1 box17151_1_gram4
private theorem box17151_1_gram0_checked : box17151_1_gram0.checkToFrom row17151Orientation.signs (fun _ => false) box17151_1_start = true :=
  Tree.checkToFrom_split_eq box17151_1_gram0_run box17151_1_gram0_left_eq box17151_1_gram0_right_eq box17151_1_gram1_checked box17151_1_gram4_checked

def box17151_1 : CoherenceTree 12 := .box box17151_1_gram0

theorem box17151_1_checked : box17151_1.withAngles row17151Pattern row17151Orientation.signs row17151Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17151Pattern) (s := row17151Orientation.signs) (cuts := row17151Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box17151_1_gram0)
    box17151_1_start_eq box17151_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
