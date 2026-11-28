module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11107 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11107_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11107Pattern row11107Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box11107_4_start : Option (Grid 12) := box11107_4_startRows.map Grid.ofRows
private theorem box11107_4_start_eq : (some (angleStart row11107Pattern row11107Cuts (205635062673177, 206004498580110))) = box11107_4_start := by decide +kernel

private def box11107_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_4_start.bind (run row11107Orientation.signs 9 0xa041a3b791a7a197b387b8a791a7a7b9a6b9))).map Grid.toRows)
private def box11107_4_gram0_run0 : Option (Grid 12) := box11107_4_gram0_run0Rows.map Grid.ofRows
private theorem box11107_4_gram0_run0_eq : (box11107_4_start.bind (run row11107Orientation.signs 9 0xa041a3b791a7a197b387b8a791a7a7b9a6b9)) = box11107_4_gram0_run0 := by decide +kernel

private theorem box11107_4_gram0_run : box11107_4_start.bind (run row11107Orientation.signs 9 0xa041a3b791a7a197b387b8a791a7a7b9a6b9) = box11107_4_gram0_run0 :=
  box11107_4_gram0_run0_eq

private def box11107_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_4_gram0_run0 0 0 3 9 (114756288986714) false).map Grid.toRows)
private def box11107_4_gram0_left : Option (Grid 12) := box11107_4_gram0_leftRows.map Grid.ofRows
private theorem box11107_4_gram0_left_eq : splitChild? row11107Orientation.signs box11107_4_gram0_run0 0 0 3 9 (114756288986714) false = box11107_4_gram0_left := by decide +kernel

private def box11107_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_4_gram0_run0 0 0 3 9 (114756288986714) true).map Grid.toRows)
private def box11107_4_gram0_right : Option (Grid 12) := box11107_4_gram0_rightRows.map Grid.ofRows
private theorem box11107_4_gram0_right_eq : splitChild? row11107Orientation.signs box11107_4_gram0_run0 0 0 3 9 (114756288986714) true = box11107_4_gram0_right := by decide +kernel

private def box11107_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_4_gram0_left.bind (run row11107Orientation.signs 27 0xa471a74174a571a4a17474a1749154ba74a57483b45354ba75a884a3a893b45343a1a34154bab5a3b49343a1a341b397a39775934391))).map Grid.toRows)
private def box11107_4_gram1_run0 : Option (Grid 12) := box11107_4_gram1_run0Rows.map Grid.ofRows
private theorem box11107_4_gram1_run0_eq : (box11107_4_gram0_left.bind (run row11107Orientation.signs 27 0xa471a74174a571a4a17474a1749154ba74a57483b45354ba75a884a3a893b45343a1a34154bab5a3b49343a1a341b397a39775934391)) = box11107_4_gram1_run0 := by decide +kernel

private theorem box11107_4_gram1_run : box11107_4_gram0_left.bind (run row11107Orientation.signs 27 0xa471a74174a571a4a17474a1749154ba74a57483b45354ba75a884a3a893b45343a1a34154bab5a3b49343a1a341b397a39775934391) = box11107_4_gram1_run0 :=
  box11107_4_gram1_run0_eq

def box11107_4_gram1 : Tree 12 := .close 27 0xa471a74174a571a4a17474a1749154ba74a57483b45354ba75a884a3a893b45343a1a34154bab5a3b49343a1a341b397a39775934391
private theorem box11107_4_gram1_checked : box11107_4_gram1.checkToFrom row11107Orientation.signs (fun _ => false) box11107_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box11107_4_gram1_run (by decide +kernel)

private theorem box11107_4_gram2_run : box11107_4_gram0_right.bind (run row11107Orientation.signs 0 0x0) = box11107_4_gram0_right :=
  run_from_zero row11107Orientation.signs 0 box11107_4_gram0_right

private def box11107_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_4_gram0_right 0 0 3 9 (160380393783412) false).map Grid.toRows)
private def box11107_4_gram2_left : Option (Grid 12) := box11107_4_gram2_leftRows.map Grid.ofRows
private theorem box11107_4_gram2_left_eq : splitChild? row11107Orientation.signs box11107_4_gram0_right 0 0 3 9 (160380393783412) false = box11107_4_gram2_left := by decide +kernel

private def box11107_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_4_gram0_right 0 0 3 9 (160380393783412) true).map Grid.toRows)
private def box11107_4_gram2_right : Option (Grid 12) := box11107_4_gram2_rightRows.map Grid.ofRows
private theorem box11107_4_gram2_right_eq : splitChild? row11107Orientation.signs box11107_4_gram0_right 0 0 3 9 (160380393783412) true = box11107_4_gram2_right := by decide +kernel

private def box11107_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_4_gram2_left.bind (run row11107Orientation.signs 32 0xb197b964b16497a3b4a3b45343a1a34154bab38743b6b1a463946194b5a3b45343a1a31054ba63a9b8a791a7a397a197a097b5a3b493b87343a19031a310a7b991a7b397a397a197a097978343919031))).map Grid.toRows)
private def box11107_4_gram3_run0 : Option (Grid 12) := box11107_4_gram3_run0Rows.map Grid.ofRows
private theorem box11107_4_gram3_run0_eq : (box11107_4_gram2_left.bind (run row11107Orientation.signs 32 0xb197b964b16497a3b4a3b45343a1a34154bab38743b6b1a463946194b5a3b45343a1a31054ba63a9b8a791a7a397a197a097b5a3b493b87343a19031a310a7b991a7b397a397a197a097978343919031)) = box11107_4_gram3_run0 := by decide +kernel

private def box11107_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_4_gram3_run0.bind (run row11107Orientation.signs 8 0xb197b964b16497a3b4a3b45343a1a341))).map Grid.toRows)
private def box11107_4_gram3_run32 : Option (Grid 12) := box11107_4_gram3_run32Rows.map Grid.ofRows
private theorem box11107_4_gram3_run32_eq : (box11107_4_gram3_run0.bind (run row11107Orientation.signs 8 0xb197b964b16497a3b4a3b45343a1a341)) = box11107_4_gram3_run32 := by decide +kernel

private theorem box11107_4_gram3_run : box11107_4_gram2_left.bind (run row11107Orientation.signs 40 0xb197b964b16497a3b4a3b45343a1a34154bab38743b6b1a463946194b5a3b45343a1a31054ba63a9b8a791a7a397a197a097b5a3b493b87343a19031a310a7b991a7b397a397a197a097978343919031) = box11107_4_gram3_run32 :=
  run_from_eq row11107Orientation.signs 32 8 0xb197b964b16497a3b4a3b45343a1a34154bab38743b6b1a463946194b5a3b45343a1a31054ba63a9b8a791a7a397a197a097b5a3b493b87343a19031a310a7b991a7b397a397a197a097978343919031 box11107_4_gram3_run0_eq (box11107_4_gram3_run32_eq)

def box11107_4_gram3 : Tree 12 := .close 40 0xb197b964b16497a3b4a3b45343a1a34154bab38743b6b1a463946194b5a3b45343a1a31054ba63a9b8a791a7a397a197a097b5a3b493b87343a19031a310a7b991a7b397a397a197a097978343919031
private theorem box11107_4_gram3_checked : box11107_4_gram3.checkToFrom row11107Orientation.signs (fun _ => false) box11107_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box11107_4_gram3_run (by decide +kernel)

private def box11107_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_4_gram2_right.bind (run row11107Orientation.signs 7 0xb387b873b387b873b387b8738193))).map Grid.toRows)
private def box11107_4_gram4_run0 : Option (Grid 12) := box11107_4_gram4_run0Rows.map Grid.ofRows
private theorem box11107_4_gram4_run0_eq : (box11107_4_gram2_right.bind (run row11107Orientation.signs 7 0xb387b873b387b873b387b8738193)) = box11107_4_gram4_run0 := by decide +kernel

private theorem box11107_4_gram4_run : box11107_4_gram2_right.bind (run row11107Orientation.signs 7 0xb387b873b387b873b387b8738193) = box11107_4_gram4_run0 :=
  box11107_4_gram4_run0_eq

private def box11107_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_4_gram4_run0 0 0 1 9 (173057859420771) false).map Grid.toRows)
private def box11107_4_gram4_left : Option (Grid 12) := box11107_4_gram4_leftRows.map Grid.ofRows
private theorem box11107_4_gram4_left_eq : splitChild? row11107Orientation.signs box11107_4_gram4_run0 0 0 1 9 (173057859420771) false = box11107_4_gram4_left := by decide +kernel

private def box11107_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11107Orientation.signs box11107_4_gram4_run0 0 0 1 9 (173057859420771) true).map Grid.toRows)
private def box11107_4_gram4_right : Option (Grid 12) := box11107_4_gram4_rightRows.map Grid.ofRows
private theorem box11107_4_gram4_right_eq : splitChild? row11107Orientation.signs box11107_4_gram4_run0 0 0 1 9 (173057859420771) true = box11107_4_gram4_right := by decide +kernel

private def box11107_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_4_gram4_left.bind (run row11107Orientation.signs 2 0x938797a1))).map Grid.toRows)
private def box11107_4_gram5_run0 : Option (Grid 12) := box11107_4_gram5_run0Rows.map Grid.ofRows
private theorem box11107_4_gram5_run0_eq : (box11107_4_gram4_left.bind (run row11107Orientation.signs 2 0x938797a1)) = box11107_4_gram5_run0 := by decide +kernel

private theorem box11107_4_gram5_run : box11107_4_gram4_left.bind (run row11107Orientation.signs 2 0x938797a1) = box11107_4_gram5_run0 :=
  box11107_4_gram5_run0_eq

def box11107_4_gram5 : Tree 12 := .close 2 0x938797a1
private theorem box11107_4_gram5_checked : box11107_4_gram5.checkToFrom row11107Orientation.signs (fun _ => false) box11107_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box11107_4_gram5_run (by decide +kernel)

private def box11107_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11107_4_gram4_right.bind (run row11107Orientation.signs 14 0x83b993b8b398b8a7b387b983b871a871b38781b3b871b196b873b173))).map Grid.toRows)
private def box11107_4_gram6_run0 : Option (Grid 12) := box11107_4_gram6_run0Rows.map Grid.ofRows
private theorem box11107_4_gram6_run0_eq : (box11107_4_gram4_right.bind (run row11107Orientation.signs 14 0x83b993b8b398b8a7b387b983b871a871b38781b3b871b196b873b173)) = box11107_4_gram6_run0 := by decide +kernel

private theorem box11107_4_gram6_run : box11107_4_gram4_right.bind (run row11107Orientation.signs 14 0x83b993b8b398b8a7b387b983b871a871b38781b3b871b196b873b173) = box11107_4_gram6_run0 :=
  box11107_4_gram6_run0_eq

def box11107_4_gram6 : Tree 12 := .close 14 0x83b993b8b398b8a7b387b983b871a871b38781b3b871b196b873b173
private theorem box11107_4_gram6_checked : box11107_4_gram6.checkToFrom row11107Orientation.signs (fun _ => false) box11107_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box11107_4_gram6_run (by decide +kernel)

def box11107_4_gram4 : Tree 12 := .split 7 0xb387b873b387b873b387b8738193 1 9 (173057859420771) box11107_4_gram5 box11107_4_gram6
private theorem box11107_4_gram4_checked : box11107_4_gram4.checkToFrom row11107Orientation.signs (fun _ => false) box11107_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box11107_4_gram4_run box11107_4_gram4_left_eq box11107_4_gram4_right_eq box11107_4_gram5_checked box11107_4_gram6_checked

def box11107_4_gram2 : Tree 12 := .split 0 0x0 3 9 (160380393783412) box11107_4_gram3 box11107_4_gram4
private theorem box11107_4_gram2_checked : box11107_4_gram2.checkToFrom row11107Orientation.signs (fun _ => false) box11107_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box11107_4_gram2_run box11107_4_gram2_left_eq box11107_4_gram2_right_eq box11107_4_gram3_checked box11107_4_gram4_checked

def box11107_4_gram0 : Tree 12 := .split 9 0xa041a3b791a7a197b387b8a791a7a7b9a6b9 3 9 (114756288986714) box11107_4_gram1 box11107_4_gram2
private theorem box11107_4_gram0_checked : box11107_4_gram0.checkToFrom row11107Orientation.signs (fun _ => false) box11107_4_start = true :=
  Tree.checkToFrom_split_eq box11107_4_gram0_run box11107_4_gram0_left_eq box11107_4_gram0_right_eq box11107_4_gram1_checked box11107_4_gram2_checked

def box11107_4 : CoherenceTree 12 := .box box11107_4_gram0

theorem box11107_4_checked : box11107_4.withAngles row11107Pattern row11107Orientation.signs row11107Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11107Pattern) (s := row11107Orientation.signs) (cuts := row11107Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box11107_4_gram0)
    box11107_4_start_eq box11107_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
