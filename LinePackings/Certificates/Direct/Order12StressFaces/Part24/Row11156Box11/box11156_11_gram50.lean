module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11156Box11.Bounds

/-! # Gram checks for row 11156 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11156_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram20_right.bind (run row11156Orientation.signs 4 0x9243324093644031))).map Grid.toRows)
private def box11156_11_gram50_run0 : Option (Grid 12) := box11156_11_gram50_run0Rows.map Grid.ofRows
private theorem box11156_11_gram50_run0_eq : (box11156_11_gram20_right.bind (run row11156Orientation.signs 4 0x9243324093644031)) = box11156_11_gram50_run0 := by decide +kernel

private theorem box11156_11_gram50_run : box11156_11_gram20_right.bind (run row11156Orientation.signs 4 0x9243324093644031) = box11156_11_gram50_run0 :=
  box11156_11_gram50_run0_eq

private def box11156_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram50_run0 0 0 3 6 (91134809365039) false).map Grid.toRows)
private def box11156_11_gram50_left : Option (Grid 12) := box11156_11_gram50_leftRows.map Grid.ofRows
private theorem box11156_11_gram50_left_eq : splitChild? row11156Orientation.signs box11156_11_gram50_run0 0 0 3 6 (91134809365039) false = box11156_11_gram50_left := by decide +kernel

private def box11156_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram50_run0 0 0 3 6 (91134809365039) true).map Grid.toRows)
private def box11156_11_gram50_right : Option (Grid 12) := box11156_11_gram50_rightRows.map Grid.ofRows
private theorem box11156_11_gram50_right_eq : splitChild? row11156Orientation.signs box11156_11_gram50_run0 0 0 3 6 (91134809365039) true = box11156_11_gram50_right := by decide +kernel

private def box11156_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram50_left.bind (run row11156Orientation.signs 5 0xb4a59264546342636031))).map Grid.toRows)
private def box11156_11_gram51_run0 : Option (Grid 12) := box11156_11_gram51_run0Rows.map Grid.ofRows
private theorem box11156_11_gram51_run0_eq : (box11156_11_gram50_left.bind (run row11156Orientation.signs 5 0xb4a59264546342636031)) = box11156_11_gram51_run0 := by decide +kernel

private theorem box11156_11_gram51_run : box11156_11_gram50_left.bind (run row11156Orientation.signs 5 0xb4a59264546342636031) = box11156_11_gram51_run0 :=
  box11156_11_gram51_run0_eq

private def box11156_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram51_run0 0 0 3 4 (84481397294578) false).map Grid.toRows)
private def box11156_11_gram51_left : Option (Grid 12) := box11156_11_gram51_leftRows.map Grid.ofRows
private theorem box11156_11_gram51_left_eq : splitChild? row11156Orientation.signs box11156_11_gram51_run0 0 0 3 4 (84481397294578) false = box11156_11_gram51_left := by decide +kernel

private def box11156_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11156Orientation.signs box11156_11_gram51_run0 0 0 3 4 (84481397294578) true).map Grid.toRows)
private def box11156_11_gram51_right : Option (Grid 12) := box11156_11_gram51_rightRows.map Grid.ofRows
private theorem box11156_11_gram51_right_eq : splitChild? row11156Orientation.signs box11156_11_gram51_run0 0 0 3 4 (84481397294578) true = box11156_11_gram51_right := by decide +kernel

private def box11156_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram51_left.bind (run row11156Orientation.signs 32 0xb372b3427261213032b7b4a5b2858243b3428490b84054bab4a5b0737263706380439062b342b0426042b4328490324054ba9264b073426370639043804390626042b4328490324093649264426390439062b342603240313240))).map Grid.toRows)
private def box11156_11_gram52_run0 : Option (Grid 12) := box11156_11_gram52_run0Rows.map Grid.ofRows
private theorem box11156_11_gram52_run0_eq : (box11156_11_gram51_left.bind (run row11156Orientation.signs 32 0xb372b3427261213032b7b4a5b2858243b3428490b84054bab4a5b0737263706380439062b342b0426042b4328490324054ba9264b073426370639043804390626042b4328490324093649264426390439062b342603240313240)) = box11156_11_gram52_run0 := by decide +kernel

private def box11156_11_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram52_run0.bind (run row11156Orientation.signs 13 0xb372b3427261213032b7b4a5b2858243b3428490b84054bab4a5))).map Grid.toRows)
private def box11156_11_gram52_run32 : Option (Grid 12) := box11156_11_gram52_run32Rows.map Grid.ofRows
private theorem box11156_11_gram52_run32_eq : (box11156_11_gram52_run0.bind (run row11156Orientation.signs 13 0xb372b3427261213032b7b4a5b2858243b3428490b84054bab4a5)) = box11156_11_gram52_run32 := by decide +kernel

private theorem box11156_11_gram52_run : box11156_11_gram51_left.bind (run row11156Orientation.signs 45 0xb372b3427261213032b7b4a5b2858243b3428490b84054bab4a5b0737263706380439062b342b0426042b4328490324054ba9264b073426370639043804390626042b4328490324093649264426390439062b342603240313240) = box11156_11_gram52_run32 :=
  run_from_eq row11156Orientation.signs 32 13 0xb372b3427261213032b7b4a5b2858243b3428490b84054bab4a5b0737263706380439062b342b0426042b4328490324054ba9264b073426370639043804390626042b4328490324093649264426390439062b342603240313240 box11156_11_gram52_run0_eq (box11156_11_gram52_run32_eq)

def box11156_11_gram52 : Tree 12 := .close 45 0xb372b3427261213032b7b4a5b2858243b3428490b84054bab4a5b0737263706380439062b342b0426042b4328490324054ba9264b073426370639043804390626042b4328490324093649264426390439062b342603240313240
private theorem box11156_11_gram52_checked : box11156_11_gram52.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram51_left = true :=
  Tree.checkToFrom_close_eq box11156_11_gram52_run (by decide +kernel)

private def box11156_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram51_right.bind (run row11156Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11156_11_gram53_run0 : Option (Grid 12) := box11156_11_gram53_run0Rows.map Grid.ofRows
private theorem box11156_11_gram53_run0_eq : (box11156_11_gram51_right.bind (run row11156Orientation.signs 3 0x432032644031)) = box11156_11_gram53_run0 := by decide +kernel

private theorem box11156_11_gram53_run : box11156_11_gram51_right.bind (run row11156Orientation.signs 3 0x432032644031) = box11156_11_gram53_run0 :=
  box11156_11_gram53_run0_eq

def box11156_11_gram53 : Tree 12 := .close 3 0x432032644031
private theorem box11156_11_gram53_checked : box11156_11_gram53.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram51_right = true :=
  Tree.checkToFrom_close_eq box11156_11_gram53_run (by decide +kernel)

def box11156_11_gram51 : Tree 12 := .split 5 0xb4a59264546342636031 3 4 (84481397294578) box11156_11_gram52 box11156_11_gram53
private theorem box11156_11_gram51_checked : box11156_11_gram51.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram50_left = true :=
  Tree.checkToFrom_split_eq box11156_11_gram51_run box11156_11_gram51_left_eq box11156_11_gram51_right_eq box11156_11_gram52_checked box11156_11_gram53_checked

private def box11156_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11156_11_gram50_right.bind (run row11156Orientation.signs 4 0x3120326421434362))).map Grid.toRows)
private def box11156_11_gram54_run0 : Option (Grid 12) := box11156_11_gram54_run0Rows.map Grid.ofRows
private theorem box11156_11_gram54_run0_eq : (box11156_11_gram50_right.bind (run row11156Orientation.signs 4 0x3120326421434362)) = box11156_11_gram54_run0 := by decide +kernel

private theorem box11156_11_gram54_run : box11156_11_gram50_right.bind (run row11156Orientation.signs 4 0x3120326421434362) = box11156_11_gram54_run0 :=
  box11156_11_gram54_run0_eq

def box11156_11_gram54 : Tree 12 := .close 4 0x3120326421434362
private theorem box11156_11_gram54_checked : box11156_11_gram54.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram50_right = true :=
  Tree.checkToFrom_close_eq box11156_11_gram54_run (by decide +kernel)

def box11156_11_gram50 : Tree 12 := .split 4 0x9243324093644031 3 6 (91134809365039) box11156_11_gram51 box11156_11_gram54
theorem box11156_11_gram50_checked : box11156_11_gram50.checkToFrom row11156Orientation.signs (fun _ => false) box11156_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box11156_11_gram50_run box11156_11_gram50_left_eq box11156_11_gram50_right_eq box11156_11_gram51_checked box11156_11_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
