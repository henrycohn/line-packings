module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21991Box14.Bounds

/-! # Gram checks for row 21991 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21991_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram0_left.bind (run row21991Orientation.signs 21 0x703271307320321082a7a253215321303210215321303210215321303210215321303210215321303210))).map Grid.toRows)
private def box21991_14_gram1_run0 : Option (Grid 12) := box21991_14_gram1_run0Rows.map Grid.ofRows
private theorem box21991_14_gram1_run0_eq : (box21991_14_gram0_left.bind (run row21991Orientation.signs 21 0x703271307320321082a7a253215321303210215321303210215321303210215321303210215321303210)) = box21991_14_gram1_run0 := by decide +kernel

private theorem box21991_14_gram1_run : box21991_14_gram0_left.bind (run row21991Orientation.signs 21 0x703271307320321082a7a253215321303210215321303210215321303210215321303210215321303210) = box21991_14_gram1_run0 :=
  box21991_14_gram1_run0_eq

private def box21991_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram1_run0 0 0 0 8 (146946454810280) false).map Grid.toRows)
private def box21991_14_gram1_left : Option (Grid 12) := box21991_14_gram1_leftRows.map Grid.ofRows
private theorem box21991_14_gram1_left_eq : splitChild? row21991Orientation.signs box21991_14_gram1_run0 0 0 0 8 (146946454810280) false = box21991_14_gram1_left := by decide +kernel

private def box21991_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21991Orientation.signs box21991_14_gram1_run0 0 0 0 8 (146946454810280) true).map Grid.toRows)
private def box21991_14_gram1_right : Option (Grid 12) := box21991_14_gram1_rightRows.map Grid.ofRows
private theorem box21991_14_gram1_right_eq : splitChild? row21991Orientation.signs box21991_14_gram1_run0 0 0 0 8 (146946454810280) true = box21991_14_gram1_right := by decide +kernel

private def box21991_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram1_left.bind (run row21991Orientation.signs 32 0x307173515370713071b87385b17570537581537173517130738570325371735171307320321073852153537170515021218071307320321082a77385a273215353718271735170517130732032105081705150212180))).map Grid.toRows)
private def box21991_14_gram2_run0 : Option (Grid 12) := box21991_14_gram2_run0Rows.map Grid.ofRows
private theorem box21991_14_gram2_run0_eq : (box21991_14_gram1_left.bind (run row21991Orientation.signs 32 0x307173515370713071b87385b17570537581537173517130738570325371735171307320321073852153537170515021218071307320321082a77385a273215353718271735170517130732032105081705150212180)) = box21991_14_gram2_run0 := by decide +kernel

private def box21991_14_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram2_run0.bind (run row21991Orientation.signs 11 0x307173515370713071b87385b1757053758153717351))).map Grid.toRows)
private def box21991_14_gram2_run32 : Option (Grid 12) := box21991_14_gram2_run32Rows.map Grid.ofRows
private theorem box21991_14_gram2_run32_eq : (box21991_14_gram2_run0.bind (run row21991Orientation.signs 11 0x307173515370713071b87385b1757053758153717351)) = box21991_14_gram2_run32 := by decide +kernel

private theorem box21991_14_gram2_run : box21991_14_gram1_left.bind (run row21991Orientation.signs 43 0x307173515370713071b87385b17570537581537173517130738570325371735171307320321073852153537170515021218071307320321082a77385a273215353718271735170517130732032105081705150212180) = box21991_14_gram2_run32 :=
  run_from_eq row21991Orientation.signs 32 11 0x307173515370713071b87385b17570537581537173517130738570325371735171307320321073852153537170515021218071307320321082a77385a273215353718271735170517130732032105081705150212180 box21991_14_gram2_run0_eq (box21991_14_gram2_run32_eq)

def box21991_14_gram2 : Tree 12 := .close 43 0x307173515370713071b87385b17570537581537173517130738570325371735171307320321073852153537170515021218071307320321082a77385a273215353718271735170517130732032105081705150212180
private theorem box21991_14_gram2_checked : box21991_14_gram2.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box21991_14_gram2_run (by decide +kernel)

private def box21991_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram1_right.bind (run row21991Orientation.signs 32 0x307173515370713071b87385b17570838073758153717351713081b77385b1757083807253717351713082a7a287738570838072537173518270713082a7a287738570838072537173518270713082a7a28773858072537173518270713082a7a28770838270))).map Grid.toRows)
private def box21991_14_gram3_run0 : Option (Grid 12) := box21991_14_gram3_run0Rows.map Grid.ofRows
private theorem box21991_14_gram3_run0_eq : (box21991_14_gram1_right.bind (run row21991Orientation.signs 32 0x307173515370713071b87385b17570838073758153717351713081b77385b1757083807253717351713082a7a287738570838072537173518270713082a7a287738570838072537173518270713082a7a28773858072537173518270713082a7a28770838270)) = box21991_14_gram3_run0 := by decide +kernel

private def box21991_14_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21991_14_gram3_run0.bind (run row21991Orientation.signs 19 0x307173515370713071b87385b17570838073758153717351713081b77385b175708380725371))).map Grid.toRows)
private def box21991_14_gram3_run32 : Option (Grid 12) := box21991_14_gram3_run32Rows.map Grid.ofRows
private theorem box21991_14_gram3_run32_eq : (box21991_14_gram3_run0.bind (run row21991Orientation.signs 19 0x307173515370713071b87385b17570838073758153717351713081b77385b175708380725371)) = box21991_14_gram3_run32 := by decide +kernel

private theorem box21991_14_gram3_run : box21991_14_gram1_right.bind (run row21991Orientation.signs 51 0x307173515370713071b87385b17570838073758153717351713081b77385b1757083807253717351713082a7a287738570838072537173518270713082a7a287738570838072537173518270713082a7a28773858072537173518270713082a7a28770838270) = box21991_14_gram3_run32 :=
  run_from_eq row21991Orientation.signs 32 19 0x307173515370713071b87385b17570838073758153717351713081b77385b1757083807253717351713082a7a287738570838072537173518270713082a7a287738570838072537173518270713082a7a28773858072537173518270713082a7a28770838270 box21991_14_gram3_run0_eq (box21991_14_gram3_run32_eq)

def box21991_14_gram3 : Tree 12 := .close 51 0x307173515370713071b87385b17570838073758153717351713081b77385b1757083807253717351713082a7a287738570838072537173518270713082a7a287738570838072537173518270713082a7a28773858072537173518270713082a7a28770838270
private theorem box21991_14_gram3_checked : box21991_14_gram3.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box21991_14_gram3_run (by decide +kernel)

def box21991_14_gram1 : Tree 12 := .split 21 0x703271307320321082a7a253215321303210215321303210215321303210215321303210215321303210 0 8 (146946454810280) box21991_14_gram2 box21991_14_gram3
theorem box21991_14_gram1_checked : box21991_14_gram1.checkToFrom row21991Orientation.signs (fun _ => false) box21991_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box21991_14_gram1_run box21991_14_gram1_left_eq box21991_14_gram1_right_eq box21991_14_gram2_checked box21991_14_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
