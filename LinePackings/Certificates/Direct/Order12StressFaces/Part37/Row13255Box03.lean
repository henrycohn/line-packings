module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13255Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13255Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13255 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13255_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13255Pattern row13255Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box13255_3_start : Option (Grid 12) := box13255_3_startRows.map Grid.ofRows
private theorem box13255_3_start_eq : (some (angleStart row13255Pattern row13255Cuts (205265626766245, 205635062673177))) = box13255_3_start := by decide +kernel

private def box13255_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_3_start.bind (run row13255Orientation.signs 15 0x612072a6a27663712130612032102130321061a772a6a27661a421303210))).map Grid.toRows)
private def box13255_3_gram0_run0 : Option (Grid 12) := box13255_3_gram0_run0Rows.map Grid.ofRows
private theorem box13255_3_gram0_run0_eq : (box13255_3_start.bind (run row13255Orientation.signs 15 0x612072a6a27663712130612032102130321061a772a6a27661a421303210)) = box13255_3_gram0_run0 := by decide +kernel

private theorem box13255_3_gram0_run : box13255_3_start.bind (run row13255Orientation.signs 15 0x612072a6a27663712130612032102130321061a772a6a27661a421303210) = box13255_3_gram0_run0 :=
  box13255_3_gram0_run0_eq

private def box13255_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_3_gram0_run0 0 0 3 4 (103735707105751) false).map Grid.toRows)
private def box13255_3_gram0_left : Option (Grid 12) := box13255_3_gram0_leftRows.map Grid.ofRows
private theorem box13255_3_gram0_left_eq : splitChild? row13255Orientation.signs box13255_3_gram0_run0 0 0 3 4 (103735707105751) false = box13255_3_gram0_left := by decide +kernel

private def box13255_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_3_gram0_run0 0 0 3 4 (103735707105751) true).map Grid.toRows)
private def box13255_3_gram0_right : Option (Grid 12) := box13255_3_gram0_rightRows.map Grid.ofRows
private theorem box13255_3_gram0_right_eq : splitChild? row13255Orientation.signs box13255_3_gram0_run0 0 0 3 4 (103735707105751) true = box13255_3_gram0_right := by decide +kernel

private theorem box13255_3_gram1_run : box13255_3_gram0_left.bind (run row13255Orientation.signs 0 0x0) = box13255_3_gram0_left :=
  run_from_zero row13255Orientation.signs 0 box13255_3_gram0_left

private def box13255_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_3_gram0_left 0 0 4 7 (-124692501956673) false).map Grid.toRows)
private def box13255_3_gram1_left : Option (Grid 12) := box13255_3_gram1_leftRows.map Grid.ofRows
private theorem box13255_3_gram1_left_eq : splitChild? row13255Orientation.signs box13255_3_gram0_left 0 0 4 7 (-124692501956673) false = box13255_3_gram1_left := by decide +kernel

private def box13255_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_3_gram0_left 0 0 4 7 (-124692501956673) true).map Grid.toRows)
private def box13255_3_gram1_right : Option (Grid 12) := box13255_3_gram1_rightRows.map Grid.ofRows
private theorem box13255_3_gram1_right_eq : splitChild? row13255Orientation.signs box13255_3_gram0_left 0 0 4 7 (-124692501956673) true = box13255_3_gram1_right := by decide +kernel

private theorem box13255_3_gram2_run : box13255_3_gram1_left.bind (run row13255Orientation.signs 0 0x0) = box13255_3_gram1_left :=
  run_from_zero row13255Orientation.signs 0 box13255_3_gram1_left

private def box13255_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_3_gram1_left 0 0 3 4 (60820323516830) false).map Grid.toRows)
private def box13255_3_gram2_left : Option (Grid 12) := box13255_3_gram2_leftRows.map Grid.ofRows
private theorem box13255_3_gram2_left_eq : splitChild? row13255Orientation.signs box13255_3_gram1_left 0 0 3 4 (60820323516830) false = box13255_3_gram2_left := by decide +kernel

private def box13255_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_3_gram1_left 0 0 3 4 (60820323516830) true).map Grid.toRows)
private def box13255_3_gram2_right : Option (Grid 12) := box13255_3_gram2_rightRows.map Grid.ofRows
private theorem box13255_3_gram2_right_eq : splitChild? row13255Orientation.signs box13255_3_gram1_left 0 0 3 4 (60820323516830) true = box13255_3_gram2_right := by decide +kernel

private def box13255_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_3_gram2_left.bind (run row13255Orientation.signs 3 0x914393a44031))).map Grid.toRows)
private def box13255_3_gram3_run0 : Option (Grid 12) := box13255_3_gram3_run0Rows.map Grid.ofRows
private theorem box13255_3_gram3_run0_eq : (box13255_3_gram2_left.bind (run row13255Orientation.signs 3 0x914393a44031)) = box13255_3_gram3_run0 := by decide +kernel

private theorem box13255_3_gram3_run : box13255_3_gram2_left.bind (run row13255Orientation.signs 3 0x914393a44031) = box13255_3_gram3_run0 :=
  box13255_3_gram3_run0_eq

private def box13255_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_3_gram3_run0 0 0 4 7 (-165163782314925) false).map Grid.toRows)
private def box13255_3_gram3_left : Option (Grid 12) := box13255_3_gram3_leftRows.map Grid.ofRows
private theorem box13255_3_gram3_left_eq : splitChild? row13255Orientation.signs box13255_3_gram3_run0 0 0 4 7 (-165163782314925) false = box13255_3_gram3_left := by decide +kernel

private def box13255_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_3_gram3_run0 0 0 4 7 (-165163782314925) true).map Grid.toRows)
private def box13255_3_gram3_right : Option (Grid 12) := box13255_3_gram3_rightRows.map Grid.ofRows
private theorem box13255_3_gram3_right_eq : splitChild? row13255Orientation.signs box13255_3_gram3_run0 0 0 4 7 (-165163782314925) true = box13255_3_gram3_right := by decide +kernel

private def box13255_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_3_gram3_left.bind (run row13255Orientation.signs 21 0x63106031612060b9b697b964903193b7b697b964b043b04196ba64a7b3a7ba9797a4b1a4ba7463749174))).map Grid.toRows)
private def box13255_3_gram4_run0 : Option (Grid 12) := box13255_3_gram4_run0Rows.map Grid.ofRows
private theorem box13255_3_gram4_run0_eq : (box13255_3_gram3_left.bind (run row13255Orientation.signs 21 0x63106031612060b9b697b964903193b7b697b964b043b04196ba64a7b3a7ba9797a4b1a4ba7463749174)) = box13255_3_gram4_run0 := by decide +kernel

private theorem box13255_3_gram4_run : box13255_3_gram3_left.bind (run row13255Orientation.signs 21 0x63106031612060b9b697b964903193b7b697b964b043b04196ba64a7b3a7ba9797a4b1a4ba7463749174) = box13255_3_gram4_run0 :=
  box13255_3_gram4_run0_eq

def box13255_3_gram4 : Tree 12 := .close 21 0x63106031612060b9b697b964903193b7b697b964b043b04196ba64a7b3a7ba9797a4b1a4ba7463749174
private theorem box13255_3_gram4_checked : box13255_3_gram4.checkToFrom row13255Orientation.signs (fun _ => false) box13255_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box13255_3_gram4_run (by decide +kernel)

private def box13255_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_3_gram3_right.bind (run row13255Orientation.signs 5 0xb36496ba64a7ba749674))).map Grid.toRows)
private def box13255_3_gram5_run0 : Option (Grid 12) := box13255_3_gram5_run0Rows.map Grid.ofRows
private theorem box13255_3_gram5_run0_eq : (box13255_3_gram3_right.bind (run row13255Orientation.signs 5 0xb36496ba64a7ba749674)) = box13255_3_gram5_run0 := by decide +kernel

private theorem box13255_3_gram5_run : box13255_3_gram3_right.bind (run row13255Orientation.signs 5 0xb36496ba64a7ba749674) = box13255_3_gram5_run0 :=
  box13255_3_gram5_run0_eq

private def box13255_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_3_gram5_run0 0 0 3 4 (39362631722370) false).map Grid.toRows)
private def box13255_3_gram5_left : Option (Grid 12) := box13255_3_gram5_leftRows.map Grid.ofRows
private theorem box13255_3_gram5_left_eq : splitChild? row13255Orientation.signs box13255_3_gram5_run0 0 0 3 4 (39362631722370) false = box13255_3_gram5_left := by decide +kernel

private def box13255_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_3_gram5_run0 0 0 3 4 (39362631722370) true).map Grid.toRows)
private def box13255_3_gram5_right : Option (Grid 12) := box13255_3_gram5_rightRows.map Grid.ofRows
private theorem box13255_3_gram5_right_eq : splitChild? row13255Orientation.signs box13255_3_gram5_run0 0 0 3 4 (39362631722370) true = box13255_3_gram5_right := by decide +kernel

private def box13255_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_3_gram5_left.bind (run row13255Orientation.signs 16 0xa062a2717261a0316031613060b963a7a143b0439043a341b041a04190414031))).map Grid.toRows)
private def box13255_3_gram6_run0 : Option (Grid 12) := box13255_3_gram6_run0Rows.map Grid.ofRows
private theorem box13255_3_gram6_run0_eq : (box13255_3_gram5_left.bind (run row13255Orientation.signs 16 0xa062a2717261a0316031613060b963a7a143b0439043a341b041a04190414031)) = box13255_3_gram6_run0 := by decide +kernel

private theorem box13255_3_gram6_run : box13255_3_gram5_left.bind (run row13255Orientation.signs 16 0xa062a2717261a0316031613060b963a7a143b0439043a341b041a04190414031) = box13255_3_gram6_run0 :=
  box13255_3_gram6_run0_eq

def box13255_3_gram6 : Tree 12 := .close 16 0xa062a2717261a0316031613060b963a7a143b0439043a341b041a04190414031
private theorem box13255_3_gram6_checked : box13255_3_gram6.checkToFrom row13255Orientation.signs (fun _ => false) box13255_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box13255_3_gram6_run (by decide +kernel)

private def box13255_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_3_gram5_right.bind (run row13255Orientation.signs 6 0x604363406094904390414031))).map Grid.toRows)
private def box13255_3_gram7_run0 : Option (Grid 12) := box13255_3_gram7_run0Rows.map Grid.ofRows
private theorem box13255_3_gram7_run0_eq : (box13255_3_gram5_right.bind (run row13255Orientation.signs 6 0x604363406094904390414031)) = box13255_3_gram7_run0 := by decide +kernel

private theorem box13255_3_gram7_run : box13255_3_gram5_right.bind (run row13255Orientation.signs 6 0x604363406094904390414031) = box13255_3_gram7_run0 :=
  box13255_3_gram7_run0_eq

def box13255_3_gram7 : Tree 12 := .close 6 0x604363406094904390414031
private theorem box13255_3_gram7_checked : box13255_3_gram7.checkToFrom row13255Orientation.signs (fun _ => false) box13255_3_gram5_right = true :=
  Tree.checkToFrom_close_eq box13255_3_gram7_run (by decide +kernel)

def box13255_3_gram5 : Tree 12 := .split 5 0xb36496ba64a7ba749674 3 4 (39362631722370) box13255_3_gram6 box13255_3_gram7
private theorem box13255_3_gram5_checked : box13255_3_gram5.checkToFrom row13255Orientation.signs (fun _ => false) box13255_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box13255_3_gram5_run box13255_3_gram5_left_eq box13255_3_gram5_right_eq box13255_3_gram6_checked box13255_3_gram7_checked

def box13255_3_gram3 : Tree 12 := .split 3 0x914393a44031 4 7 (-165163782314925) box13255_3_gram4 box13255_3_gram5
private theorem box13255_3_gram3_checked : box13255_3_gram3.checkToFrom row13255Orientation.signs (fun _ => false) box13255_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box13255_3_gram3_run box13255_3_gram3_left_eq box13255_3_gram3_right_eq box13255_3_gram4_checked box13255_3_gram5_checked

private def box13255_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_3_gram2_right.bind (run row13255Orientation.signs 7 0x3061603161306310607370434031))).map Grid.toRows)
private def box13255_3_gram8_run0 : Option (Grid 12) := box13255_3_gram8_run0Rows.map Grid.ofRows
private theorem box13255_3_gram8_run0_eq : (box13255_3_gram2_right.bind (run row13255Orientation.signs 7 0x3061603161306310607370434031)) = box13255_3_gram8_run0 := by decide +kernel

private theorem box13255_3_gram8_run : box13255_3_gram2_right.bind (run row13255Orientation.signs 7 0x3061603161306310607370434031) = box13255_3_gram8_run0 :=
  box13255_3_gram8_run0_eq

def box13255_3_gram8 : Tree 12 := .close 7 0x3061603161306310607370434031
private theorem box13255_3_gram8_checked : box13255_3_gram8.checkToFrom row13255Orientation.signs (fun _ => false) box13255_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box13255_3_gram8_run (by decide +kernel)

def box13255_3_gram2 : Tree 12 := .split 0 0x0 3 4 (60820323516830) box13255_3_gram3 box13255_3_gram8
private theorem box13255_3_gram2_checked : box13255_3_gram2.checkToFrom row13255Orientation.signs (fun _ => false) box13255_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box13255_3_gram2_run box13255_3_gram2_left_eq box13255_3_gram2_right_eq box13255_3_gram3_checked box13255_3_gram8_checked

private theorem box13255_3_gram9_run : box13255_3_gram1_right.bind (run row13255Orientation.signs 0 0x0) = box13255_3_gram1_right :=
  run_from_zero row13255Orientation.signs 0 box13255_3_gram1_right

private def box13255_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_3_gram1_right 0 0 3 4 (60820323516830) false).map Grid.toRows)
private def box13255_3_gram9_left : Option (Grid 12) := box13255_3_gram9_leftRows.map Grid.ofRows
private theorem box13255_3_gram9_left_eq : splitChild? row13255Orientation.signs box13255_3_gram1_right 0 0 3 4 (60820323516830) false = box13255_3_gram9_left := by decide +kernel

private def box13255_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13255Orientation.signs box13255_3_gram1_right 0 0 3 4 (60820323516830) true).map Grid.toRows)
private def box13255_3_gram9_right : Option (Grid 12) := box13255_3_gram9_rightRows.map Grid.ofRows
private theorem box13255_3_gram9_right_eq : splitChild? row13255Orientation.signs box13255_3_gram1_right 0 0 3 4 (60820323516830) true = box13255_3_gram9_right := by decide +kernel

private def box13255_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_3_gram9_left.bind (run row13255Orientation.signs 15 0x10a3a062a032603232a1a23121303210a27621a3a27172617194914393a4))).map Grid.toRows)
private def box13255_3_gram10_run0 : Option (Grid 12) := box13255_3_gram10_run0Rows.map Grid.ofRows
private theorem box13255_3_gram10_run0_eq : (box13255_3_gram9_left.bind (run row13255Orientation.signs 15 0x10a3a062a032603232a1a23121303210a27621a3a27172617194914393a4)) = box13255_3_gram10_run0 := by decide +kernel

private theorem box13255_3_gram10_run : box13255_3_gram9_left.bind (run row13255Orientation.signs 15 0x10a3a062a032603232a1a23121303210a27621a3a27172617194914393a4) = box13255_3_gram10_run0 :=
  box13255_3_gram10_run0_eq

def box13255_3_gram10 : Tree 12 := .close 15 0x10a3a062a032603232a1a23121303210a27621a3a27172617194914393a4
private theorem box13255_3_gram10_checked : box13255_3_gram10.checkToFrom row13255Orientation.signs (fun _ => false) box13255_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box13255_3_gram10_run (by decide +kernel)

private def box13255_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_3_gram9_right.bind (run row13255Orientation.signs 8 0xa0766031634070a360a1a031a0414031))).map Grid.toRows)
private def box13255_3_gram11_run0 : Option (Grid 12) := box13255_3_gram11_run0Rows.map Grid.ofRows
private theorem box13255_3_gram11_run0_eq : (box13255_3_gram9_right.bind (run row13255Orientation.signs 8 0xa0766031634070a360a1a031a0414031)) = box13255_3_gram11_run0 := by decide +kernel

private theorem box13255_3_gram11_run : box13255_3_gram9_right.bind (run row13255Orientation.signs 8 0xa0766031634070a360a1a031a0414031) = box13255_3_gram11_run0 :=
  box13255_3_gram11_run0_eq

def box13255_3_gram11 : Tree 12 := .close 8 0xa0766031634070a360a1a031a0414031
private theorem box13255_3_gram11_checked : box13255_3_gram11.checkToFrom row13255Orientation.signs (fun _ => false) box13255_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box13255_3_gram11_run (by decide +kernel)

def box13255_3_gram9 : Tree 12 := .split 0 0x0 3 4 (60820323516830) box13255_3_gram10 box13255_3_gram11
private theorem box13255_3_gram9_checked : box13255_3_gram9.checkToFrom row13255Orientation.signs (fun _ => false) box13255_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box13255_3_gram9_run box13255_3_gram9_left_eq box13255_3_gram9_right_eq box13255_3_gram10_checked box13255_3_gram11_checked

def box13255_3_gram1 : Tree 12 := .split 0 0x0 4 7 (-124692501956673) box13255_3_gram2 box13255_3_gram9
private theorem box13255_3_gram1_checked : box13255_3_gram1.checkToFrom row13255Orientation.signs (fun _ => false) box13255_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box13255_3_gram1_run box13255_3_gram1_left_eq box13255_3_gram1_right_eq box13255_3_gram2_checked box13255_3_gram9_checked

private def box13255_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13255_3_gram0_right.bind (run row13255Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13255_3_gram12_run0 : Option (Grid 12) := box13255_3_gram12_run0Rows.map Grid.ofRows
private theorem box13255_3_gram12_run0_eq : (box13255_3_gram0_right.bind (run row13255Orientation.signs 1 0x3041)) = box13255_3_gram12_run0 := by decide +kernel

private theorem box13255_3_gram12_run : box13255_3_gram0_right.bind (run row13255Orientation.signs 1 0x3041) = box13255_3_gram12_run0 :=
  box13255_3_gram12_run0_eq

def box13255_3_gram12 : Tree 12 := .close 1 0x3041
private theorem box13255_3_gram12_checked : box13255_3_gram12.checkToFrom row13255Orientation.signs (fun _ => false) box13255_3_gram0_right = true :=
  Tree.checkToFrom_close_eq box13255_3_gram12_run (by decide +kernel)

def box13255_3_gram0 : Tree 12 := .split 15 0x612072a6a27663712130612032102130321061a772a6a27661a421303210 3 4 (103735707105751) box13255_3_gram1 box13255_3_gram12
private theorem box13255_3_gram0_checked : box13255_3_gram0.checkToFrom row13255Orientation.signs (fun _ => false) box13255_3_start = true :=
  Tree.checkToFrom_split_eq box13255_3_gram0_run box13255_3_gram0_left_eq box13255_3_gram0_right_eq box13255_3_gram1_checked box13255_3_gram12_checked

def box13255_3 : CoherenceTree 12 := .box box13255_3_gram0

theorem box13255_3_checked : box13255_3.withAngles row13255Pattern row13255Orientation.signs row13255Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13255Pattern) (s := row13255Orientation.signs) (cuts := row13255Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box13255_3_gram0)
    box13255_3_start_eq box13255_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
