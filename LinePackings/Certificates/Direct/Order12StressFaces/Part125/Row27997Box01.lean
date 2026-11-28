module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27997Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27997 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27997_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27997Pattern row27997Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box27997_1_start : Option (Grid 12) := box27997_1_startRows.map Grid.ofRows
private theorem box27997_1_start_eq : (some (angleStart row27997Pattern row27997Cuts (204157319045446, 204526754952379))) = box27997_1_start := by decide +kernel

private def box27997_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_1_start.bind (run row27997Orientation.signs 12 0x634097646092703292613270216076408691639160918640))).map Grid.toRows)
private def box27997_1_gram0_run0 : Option (Grid 12) := box27997_1_gram0_run0Rows.map Grid.ofRows
private theorem box27997_1_gram0_run0_eq : (box27997_1_start.bind (run row27997Orientation.signs 12 0x634097646092703292613270216076408691639160918640)) = box27997_1_gram0_run0 := by decide +kernel

private theorem box27997_1_gram0_run : box27997_1_start.bind (run row27997Orientation.signs 12 0x634097646092703292613270216076408691639160918640) = box27997_1_gram0_run0 :=
  box27997_1_gram0_run0_eq

private def box27997_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_1_gram0_run0 0 0 3 11 (-109603744591010) false).map Grid.toRows)
private def box27997_1_gram0_left : Option (Grid 12) := box27997_1_gram0_leftRows.map Grid.ofRows
private theorem box27997_1_gram0_left_eq : splitChild? row27997Orientation.signs box27997_1_gram0_run0 0 0 3 11 (-109603744591010) false = box27997_1_gram0_left := by decide +kernel

private def box27997_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_1_gram0_run0 0 0 3 11 (-109603744591010) true).map Grid.toRows)
private def box27997_1_gram0_right : Option (Grid 12) := box27997_1_gram0_rightRows.map Grid.ofRows
private theorem box27997_1_gram0_right_eq : splitChild? row27997Orientation.signs box27997_1_gram0_run0 0 0 3 11 (-109603744591010) true = box27997_1_gram0_right := by decide +kernel

private def box27997_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_1_gram0_left.bind (run row27997Orientation.signs 16 0xb195b084957387939783b043b49087a375a3b043b490a3b8b084b493b083ba53))).map Grid.toRows)
private def box27997_1_gram1_run0 : Option (Grid 12) := box27997_1_gram1_run0Rows.map Grid.ofRows
private theorem box27997_1_gram1_run0_eq : (box27997_1_gram0_left.bind (run row27997Orientation.signs 16 0xb195b084957387939783b043b49087a375a3b043b490a3b8b084b493b083ba53)) = box27997_1_gram1_run0 := by decide +kernel

private theorem box27997_1_gram1_run : box27997_1_gram0_left.bind (run row27997Orientation.signs 16 0xb195b084957387939783b043b49087a375a3b043b490a3b8b084b493b083ba53) = box27997_1_gram1_run0 :=
  box27997_1_gram1_run0_eq

private def box27997_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_1_gram1_run0 0 0 1 11 (78622436435214) false).map Grid.toRows)
private def box27997_1_gram1_left : Option (Grid 12) := box27997_1_gram1_leftRows.map Grid.ofRows
private theorem box27997_1_gram1_left_eq : splitChild? row27997Orientation.signs box27997_1_gram1_run0 0 0 1 11 (78622436435214) false = box27997_1_gram1_left := by decide +kernel

private def box27997_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_1_gram1_run0 0 0 1 11 (78622436435214) true).map Grid.toRows)
private def box27997_1_gram1_right : Option (Grid 12) := box27997_1_gram1_rightRows.map Grid.ofRows
private theorem box27997_1_gram1_right_eq : splitChild? row27997Orientation.signs box27997_1_gram1_run0 0 0 1 11 (78622436435214) true = box27997_1_gram1_right := by decide +kernel

private def box27997_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_1_gram1_left.bind (run row27997Orientation.signs 24 0x97609740764097207620941070b991b8b7a8b09880b4b784b08490846084879384938193978398b186b1b691b091b490))).map Grid.toRows)
private def box27997_1_gram2_run0 : Option (Grid 12) := box27997_1_gram2_run0Rows.map Grid.ofRows
private theorem box27997_1_gram2_run0_eq : (box27997_1_gram1_left.bind (run row27997Orientation.signs 24 0x97609740764097207620941070b991b8b7a8b09880b4b784b08490846084879384938193978398b186b1b691b091b490)) = box27997_1_gram2_run0 := by decide +kernel

private theorem box27997_1_gram2_run : box27997_1_gram1_left.bind (run row27997Orientation.signs 24 0x97609740764097207620941070b991b8b7a8b09880b4b784b08490846084879384938193978398b186b1b691b091b490) = box27997_1_gram2_run0 :=
  box27997_1_gram2_run0_eq

def box27997_1_gram2 : Tree 12 := .close 24 0x97609740764097207620941070b991b8b7a8b09880b4b784b08490846084879384938193978398b186b1b691b091b490
private theorem box27997_1_gram2_checked : box27997_1_gram2.checkToFrom row27997Orientation.signs (fun _ => false) box27997_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box27997_1_gram2_run (by decide +kernel)

private def box27997_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_1_gram1_right.bind (run row27997Orientation.signs 32 0x90b5b0839573b391509195b0975091b597649573765395b165916391509191b59764978395737653b04395b16591b19587a375a395b1a3b8b195b49395b1b381b051))).map Grid.toRows)
private def box27997_1_gram3_run0 : Option (Grid 12) := box27997_1_gram3_run0Rows.map Grid.ofRows
private theorem box27997_1_gram3_run0_eq : (box27997_1_gram1_right.bind (run row27997Orientation.signs 32 0x90b5b0839573b391509195b0975091b597649573765395b165916391509191b59764978395737653b04395b16591b19587a375a395b1a3b8b195b49395b1b381b051)) = box27997_1_gram3_run0 := by decide +kernel

private def box27997_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_1_gram3_run0.bind (run row27997Orientation.signs 1 0x90b5))).map Grid.toRows)
private def box27997_1_gram3_run32 : Option (Grid 12) := box27997_1_gram3_run32Rows.map Grid.ofRows
private theorem box27997_1_gram3_run32_eq : (box27997_1_gram3_run0.bind (run row27997Orientation.signs 1 0x90b5)) = box27997_1_gram3_run32 := by decide +kernel

private theorem box27997_1_gram3_run : box27997_1_gram1_right.bind (run row27997Orientation.signs 33 0x90b5b0839573b391509195b0975091b597649573765395b165916391509191b59764978395737653b04395b16591b19587a375a395b1a3b8b195b49395b1b381b051) = box27997_1_gram3_run32 :=
  run_from_eq row27997Orientation.signs 32 1 0x90b5b0839573b391509195b0975091b597649573765395b165916391509191b59764978395737653b04395b16591b19587a375a395b1a3b8b195b49395b1b381b051 box27997_1_gram3_run0_eq (box27997_1_gram3_run32_eq)

def box27997_1_gram3 : Tree 12 := .close 33 0x90b5b0839573b391509195b0975091b597649573765395b165916391509191b59764978395737653b04395b16591b19587a375a395b1a3b8b195b49395b1b381b051
private theorem box27997_1_gram3_checked : box27997_1_gram3.checkToFrom row27997Orientation.signs (fun _ => false) box27997_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box27997_1_gram3_run (by decide +kernel)

def box27997_1_gram1 : Tree 12 := .split 16 0xb195b084957387939783b043b49087a375a3b043b490a3b8b084b493b083ba53 1 11 (78622436435214) box27997_1_gram2 box27997_1_gram3
private theorem box27997_1_gram1_checked : box27997_1_gram1.checkToFrom row27997Orientation.signs (fun _ => false) box27997_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27997_1_gram1_run box27997_1_gram1_left_eq box27997_1_gram1_right_eq box27997_1_gram2_checked box27997_1_gram3_checked

private theorem box27997_1_gram4_run : box27997_1_gram0_right.bind (run row27997Orientation.signs 0 0x0) = box27997_1_gram0_right :=
  run_from_zero row27997Orientation.signs 0 box27997_1_gram0_right

private def box27997_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_1_gram0_right 0 0 1 11 (78666462167469) false).map Grid.toRows)
private def box27997_1_gram4_left : Option (Grid 12) := box27997_1_gram4_leftRows.map Grid.ofRows
private theorem box27997_1_gram4_left_eq : splitChild? row27997Orientation.signs box27997_1_gram0_right 0 0 1 11 (78666462167469) false = box27997_1_gram4_left := by decide +kernel

private def box27997_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_1_gram0_right 0 0 1 11 (78666462167469) true).map Grid.toRows)
private def box27997_1_gram4_right : Option (Grid 12) := box27997_1_gram4_rightRows.map Grid.ofRows
private theorem box27997_1_gram4_right_eq : splitChild? row27997Orientation.signs box27997_1_gram0_right 0 0 1 11 (78666462167469) true = box27997_1_gram4_right := by decide +kernel

private def box27997_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_1_gram4_left.bind (run row27997Orientation.signs 2 0xb98398b1))).map Grid.toRows)
private def box27997_1_gram5_run0 : Option (Grid 12) := box27997_1_gram5_run0Rows.map Grid.ofRows
private theorem box27997_1_gram5_run0_eq : (box27997_1_gram4_left.bind (run row27997Orientation.signs 2 0xb98398b1)) = box27997_1_gram5_run0 := by decide +kernel

private theorem box27997_1_gram5_run : box27997_1_gram4_left.bind (run row27997Orientation.signs 2 0xb98398b1) = box27997_1_gram5_run0 :=
  box27997_1_gram5_run0_eq

def box27997_1_gram5 : Tree 12 := .close 2 0xb98398b1
private theorem box27997_1_gram5_checked : box27997_1_gram5.checkToFrom row27997Orientation.signs (fun _ => false) box27997_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box27997_1_gram5_run (by decide +kernel)

private def box27997_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_1_gram4_right.bind (run row27997Orientation.signs 10 0x509195b1b091b19595b1b19595b1b19595b1b195))).map Grid.toRows)
private def box27997_1_gram6_run0 : Option (Grid 12) := box27997_1_gram6_run0Rows.map Grid.ofRows
private theorem box27997_1_gram6_run0_eq : (box27997_1_gram4_right.bind (run row27997Orientation.signs 10 0x509195b1b091b19595b1b19595b1b19595b1b195)) = box27997_1_gram6_run0 := by decide +kernel

private theorem box27997_1_gram6_run : box27997_1_gram4_right.bind (run row27997Orientation.signs 10 0x509195b1b091b19595b1b19595b1b19595b1b195) = box27997_1_gram6_run0 :=
  box27997_1_gram6_run0_eq

private def box27997_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_1_gram6_run0 0 0 3 11 (-62142239410325) false).map Grid.toRows)
private def box27997_1_gram6_left : Option (Grid 12) := box27997_1_gram6_leftRows.map Grid.ofRows
private theorem box27997_1_gram6_left_eq : splitChild? row27997Orientation.signs box27997_1_gram6_run0 0 0 3 11 (-62142239410325) false = box27997_1_gram6_left := by decide +kernel

private def box27997_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_1_gram6_run0 0 0 3 11 (-62142239410325) true).map Grid.toRows)
private def box27997_1_gram6_right : Option (Grid 12) := box27997_1_gram6_rightRows.map Grid.ofRows
private theorem box27997_1_gram6_right_eq : splitChild? row27997Orientation.signs box27997_1_gram6_run0 0 0 3 11 (-62142239410325) true = box27997_1_gram6_right := by decide +kernel

private def box27997_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_1_gram6_left.bind (run row27997Orientation.signs 3 0xb493b0835410))).map Grid.toRows)
private def box27997_1_gram7_run0 : Option (Grid 12) := box27997_1_gram7_run0Rows.map Grid.ofRows
private theorem box27997_1_gram7_run0_eq : (box27997_1_gram6_left.bind (run row27997Orientation.signs 3 0xb493b0835410)) = box27997_1_gram7_run0 := by decide +kernel

private theorem box27997_1_gram7_run : box27997_1_gram6_left.bind (run row27997Orientation.signs 3 0xb493b0835410) = box27997_1_gram7_run0 :=
  box27997_1_gram7_run0_eq

private def box27997_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_1_gram7_run0 0 0 1 11 (107703901491159) false).map Grid.toRows)
private def box27997_1_gram7_left : Option (Grid 12) := box27997_1_gram7_leftRows.map Grid.ofRows
private theorem box27997_1_gram7_left_eq : splitChild? row27997Orientation.signs box27997_1_gram7_run0 0 0 1 11 (107703901491159) false = box27997_1_gram7_left := by decide +kernel

private def box27997_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27997Orientation.signs box27997_1_gram7_run0 0 0 1 11 (107703901491159) true).map Grid.toRows)
private def box27997_1_gram7_right : Option (Grid 12) := box27997_1_gram7_rightRows.map Grid.ofRows
private theorem box27997_1_gram7_right_eq : splitChild? row27997Orientation.signs box27997_1_gram7_run0 0 0 1 11 (107703901491159) true = box27997_1_gram7_right := by decide +kernel

private def box27997_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_1_gram7_left.bind (run row27997Orientation.signs 23 0x75a885a787a58793756397536591854195b063b47593849354939783b053b04398b195b150b1b691b091b481b451))).map Grid.toRows)
private def box27997_1_gram8_run0 : Option (Grid 12) := box27997_1_gram8_run0Rows.map Grid.ofRows
private theorem box27997_1_gram8_run0_eq : (box27997_1_gram7_left.bind (run row27997Orientation.signs 23 0x75a885a787a58793756397536591854195b063b47593849354939783b053b04398b195b150b1b691b091b481b451)) = box27997_1_gram8_run0 := by decide +kernel

private theorem box27997_1_gram8_run : box27997_1_gram7_left.bind (run row27997Orientation.signs 23 0x75a885a787a58793756397536591854195b063b47593849354939783b053b04398b195b150b1b691b091b481b451) = box27997_1_gram8_run0 :=
  box27997_1_gram8_run0_eq

def box27997_1_gram8 : Tree 12 := .close 23 0x75a885a787a58793756397536591854195b063b47593849354939783b053b04398b195b150b1b691b091b481b451
private theorem box27997_1_gram8_checked : box27997_1_gram8.checkToFrom row27997Orientation.signs (fun _ => false) box27997_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box27997_1_gram8_run (by decide +kernel)

private def box27997_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_1_gram7_right.bind (run row27997Orientation.signs 27 0xa6727642a691a291a9619261a651216042a760b4a67265b1b6916591a291a981a481b4515410a9b8a1b591b5b19595b150b1ba81b051))).map Grid.toRows)
private def box27997_1_gram9_run0 : Option (Grid 12) := box27997_1_gram9_run0Rows.map Grid.ofRows
private theorem box27997_1_gram9_run0_eq : (box27997_1_gram7_right.bind (run row27997Orientation.signs 27 0xa6727642a691a291a9619261a651216042a760b4a67265b1b6916591a291a981a481b4515410a9b8a1b591b5b19595b150b1ba81b051)) = box27997_1_gram9_run0 := by decide +kernel

private theorem box27997_1_gram9_run : box27997_1_gram7_right.bind (run row27997Orientation.signs 27 0xa6727642a691a291a9619261a651216042a760b4a67265b1b6916591a291a981a481b4515410a9b8a1b591b5b19595b150b1ba81b051) = box27997_1_gram9_run0 :=
  box27997_1_gram9_run0_eq

def box27997_1_gram9 : Tree 12 := .close 27 0xa6727642a691a291a9619261a651216042a760b4a67265b1b6916591a291a981a481b4515410a9b8a1b591b5b19595b150b1ba81b051
private theorem box27997_1_gram9_checked : box27997_1_gram9.checkToFrom row27997Orientation.signs (fun _ => false) box27997_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box27997_1_gram9_run (by decide +kernel)

def box27997_1_gram7 : Tree 12 := .split 3 0xb493b0835410 1 11 (107703901491159) box27997_1_gram8 box27997_1_gram9
private theorem box27997_1_gram7_checked : box27997_1_gram7.checkToFrom row27997Orientation.signs (fun _ => false) box27997_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box27997_1_gram7_run box27997_1_gram7_left_eq box27997_1_gram7_right_eq box27997_1_gram8_checked box27997_1_gram9_checked

private def box27997_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27997_1_gram6_right.bind (run row27997Orientation.signs 26 0x8053534150415431541085b953b950b995b890b598b385b380b350b3b0538541b041504154b085b9b39898b3b093b483b4515410))).map Grid.toRows)
private def box27997_1_gram10_run0 : Option (Grid 12) := box27997_1_gram10_run0Rows.map Grid.ofRows
private theorem box27997_1_gram10_run0_eq : (box27997_1_gram6_right.bind (run row27997Orientation.signs 26 0x8053534150415431541085b953b950b995b890b598b385b380b350b3b0538541b041504154b085b9b39898b3b093b483b4515410)) = box27997_1_gram10_run0 := by decide +kernel

private theorem box27997_1_gram10_run : box27997_1_gram6_right.bind (run row27997Orientation.signs 26 0x8053534150415431541085b953b950b995b890b598b385b380b350b3b0538541b041504154b085b9b39898b3b093b483b4515410) = box27997_1_gram10_run0 :=
  box27997_1_gram10_run0_eq

def box27997_1_gram10 : Tree 12 := .close 26 0x8053534150415431541085b953b950b995b890b598b385b380b350b3b0538541b041504154b085b9b39898b3b093b483b4515410
private theorem box27997_1_gram10_checked : box27997_1_gram10.checkToFrom row27997Orientation.signs (fun _ => false) box27997_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box27997_1_gram10_run (by decide +kernel)

def box27997_1_gram6 : Tree 12 := .split 10 0x509195b1b091b19595b1b19595b1b19595b1b195 3 11 (-62142239410325) box27997_1_gram7 box27997_1_gram10
private theorem box27997_1_gram6_checked : box27997_1_gram6.checkToFrom row27997Orientation.signs (fun _ => false) box27997_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box27997_1_gram6_run box27997_1_gram6_left_eq box27997_1_gram6_right_eq box27997_1_gram7_checked box27997_1_gram10_checked

def box27997_1_gram4 : Tree 12 := .split 0 0x0 1 11 (78666462167469) box27997_1_gram5 box27997_1_gram6
private theorem box27997_1_gram4_checked : box27997_1_gram4.checkToFrom row27997Orientation.signs (fun _ => false) box27997_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27997_1_gram4_run box27997_1_gram4_left_eq box27997_1_gram4_right_eq box27997_1_gram5_checked box27997_1_gram6_checked

def box27997_1_gram0 : Tree 12 := .split 12 0x634097646092703292613270216076408691639160918640 3 11 (-109603744591010) box27997_1_gram1 box27997_1_gram4
private theorem box27997_1_gram0_checked : box27997_1_gram0.checkToFrom row27997Orientation.signs (fun _ => false) box27997_1_start = true :=
  Tree.checkToFrom_split_eq box27997_1_gram0_run box27997_1_gram0_left_eq box27997_1_gram0_right_eq box27997_1_gram1_checked box27997_1_gram4_checked

def box27997_1 : CoherenceTree 12 := .box box27997_1_gram0

theorem box27997_1_checked : box27997_1.withAngles row27997Pattern row27997Orientation.signs row27997Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27997Pattern) (s := row27997Orientation.signs) (cuts := row27997Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box27997_1_gram0)
    box27997_1_start_eq box27997_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
