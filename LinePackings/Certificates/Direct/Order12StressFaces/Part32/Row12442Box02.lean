module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12442 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12442_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12442Pattern row12442Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box12442_2_start : Option (Grid 12) := box12442_2_startRows.map Grid.ofRows
private theorem box12442_2_start_eq : (some (angleStart row12442Pattern row12442Cuts (204526754952379, 204896190859312))) = box12442_2_start := by decide +kernel

private def box12442_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_2_start.bind (run row12442Orientation.signs 3 0x2130b1a43270))).map Grid.toRows)
private def box12442_2_gram0_run0 : Option (Grid 12) := box12442_2_gram0_run0Rows.map Grid.ofRows
private theorem box12442_2_gram0_run0_eq : (box12442_2_start.bind (run row12442Orientation.signs 3 0x2130b1a43270)) = box12442_2_gram0_run0 := by decide +kernel

private theorem box12442_2_gram0_run : box12442_2_start.bind (run row12442Orientation.signs 3 0x2130b1a43270) = box12442_2_gram0_run0 :=
  box12442_2_gram0_run0_eq

private def box12442_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_2_gram0_run0 0 0 4 6 (-110324860391599) false).map Grid.toRows)
private def box12442_2_gram0_left : Option (Grid 12) := box12442_2_gram0_leftRows.map Grid.ofRows
private theorem box12442_2_gram0_left_eq : splitChild? row12442Orientation.signs box12442_2_gram0_run0 0 0 4 6 (-110324860391599) false = box12442_2_gram0_left := by decide +kernel

private def box12442_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_2_gram0_run0 0 0 4 6 (-110324860391599) true).map Grid.toRows)
private def box12442_2_gram0_right : Option (Grid 12) := box12442_2_gram0_rightRows.map Grid.ofRows
private theorem box12442_2_gram0_right_eq : splitChild? row12442Orientation.signs box12442_2_gram0_run0 0 0 4 6 (-110324860391599) true = box12442_2_gram0_right := by decide +kernel

private def box12442_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_2_gram0_left.bind (run row12442Orientation.signs 2 0x6594b264))).map Grid.toRows)
private def box12442_2_gram1_run0 : Option (Grid 12) := box12442_2_gram1_run0Rows.map Grid.ofRows
private theorem box12442_2_gram1_run0_eq : (box12442_2_gram0_left.bind (run row12442Orientation.signs 2 0x6594b264)) = box12442_2_gram1_run0 := by decide +kernel

private theorem box12442_2_gram1_run : box12442_2_gram0_left.bind (run row12442Orientation.signs 2 0x6594b264) = box12442_2_gram1_run0 :=
  box12442_2_gram1_run0_eq

private def box12442_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_2_gram1_run0 0 0 5 6 (82005977891477) false).map Grid.toRows)
private def box12442_2_gram1_left : Option (Grid 12) := box12442_2_gram1_leftRows.map Grid.ofRows
private theorem box12442_2_gram1_left_eq : splitChild? row12442Orientation.signs box12442_2_gram1_run0 0 0 5 6 (82005977891477) false = box12442_2_gram1_left := by decide +kernel

private def box12442_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_2_gram1_run0 0 0 5 6 (82005977891477) true).map Grid.toRows)
private def box12442_2_gram1_right : Option (Grid 12) := box12442_2_gram1_rightRows.map Grid.ofRows
private theorem box12442_2_gram1_right_eq : splitChild? row12442Orientation.signs box12442_2_gram1_run0 0 0 5 6 (82005977891477) true = box12442_2_gram1_right := by decide +kernel

private def box12442_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_2_gram1_left.bind (run row12442Orientation.signs 2 0x97657465))).map Grid.toRows)
private def box12442_2_gram2_run0 : Option (Grid 12) := box12442_2_gram2_run0Rows.map Grid.ofRows
private theorem box12442_2_gram2_run0_eq : (box12442_2_gram1_left.bind (run row12442Orientation.signs 2 0x97657465)) = box12442_2_gram2_run0 := by decide +kernel

private theorem box12442_2_gram2_run : box12442_2_gram1_left.bind (run row12442Orientation.signs 2 0x97657465) = box12442_2_gram2_run0 :=
  box12442_2_gram2_run0_eq

private def box12442_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_2_gram2_run0 0 0 4 6 (-157610525625456) false).map Grid.toRows)
private def box12442_2_gram2_left : Option (Grid 12) := box12442_2_gram2_leftRows.map Grid.ofRows
private theorem box12442_2_gram2_left_eq : splitChild? row12442Orientation.signs box12442_2_gram2_run0 0 0 4 6 (-157610525625456) false = box12442_2_gram2_left := by decide +kernel

private def box12442_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_2_gram2_run0 0 0 4 6 (-157610525625456) true).map Grid.toRows)
private def box12442_2_gram2_right : Option (Grid 12) := box12442_2_gram2_rightRows.map Grid.ofRows
private theorem box12442_2_gram2_right_eq : splitChild? row12442Orientation.signs box12442_2_gram2_run0 0 0 4 6 (-157610525625456) true = box12442_2_gram2_right := by decide +kernel

private def box12442_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_2_gram2_left.bind (run row12442Orientation.signs 3 0x605465b2b264))).map Grid.toRows)
private def box12442_2_gram3_run0 : Option (Grid 12) := box12442_2_gram3_run0Rows.map Grid.ofRows
private theorem box12442_2_gram3_run0_eq : (box12442_2_gram2_left.bind (run row12442Orientation.signs 3 0x605465b2b264)) = box12442_2_gram3_run0 := by decide +kernel

private theorem box12442_2_gram3_run : box12442_2_gram2_left.bind (run row12442Orientation.signs 3 0x605465b2b264) = box12442_2_gram3_run0 :=
  box12442_2_gram3_run0_eq

def box12442_2_gram3 : Tree 12 := .close 3 0x605465b2b264
private theorem box12442_2_gram3_checked : box12442_2_gram3.checkToFrom row12442Orientation.signs (fun _ => false) box12442_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box12442_2_gram3_run (by decide +kernel)

private def box12442_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_2_gram2_right.bind (run row12442Orientation.signs 5 0xb1646194917297a4a964))).map Grid.toRows)
private def box12442_2_gram4_run0 : Option (Grid 12) := box12442_2_gram4_run0Rows.map Grid.ofRows
private theorem box12442_2_gram4_run0_eq : (box12442_2_gram2_right.bind (run row12442Orientation.signs 5 0xb1646194917297a4a964)) = box12442_2_gram4_run0 := by decide +kernel

private theorem box12442_2_gram4_run : box12442_2_gram2_right.bind (run row12442Orientation.signs 5 0xb1646194917297a4a964) = box12442_2_gram4_run0 :=
  box12442_2_gram4_run0_eq

private def box12442_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_2_gram4_run0 0 0 5 6 (48879753907681) false).map Grid.toRows)
private def box12442_2_gram4_left : Option (Grid 12) := box12442_2_gram4_leftRows.map Grid.ofRows
private theorem box12442_2_gram4_left_eq : splitChild? row12442Orientation.signs box12442_2_gram4_run0 0 0 5 6 (48879753907681) false = box12442_2_gram4_left := by decide +kernel

private def box12442_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_2_gram4_run0 0 0 5 6 (48879753907681) true).map Grid.toRows)
private def box12442_2_gram4_right : Option (Grid 12) := box12442_2_gram4_rightRows.map Grid.ofRows
private theorem box12442_2_gram4_right_eq : splitChild? row12442Orientation.signs box12442_2_gram4_run0 0 0 5 6 (48879753907681) true = box12442_2_gram4_right := by decide +kernel

private def box12442_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_2_gram4_left.bind (run row12442Orientation.signs 1 0xb652))).map Grid.toRows)
private def box12442_2_gram5_run0 : Option (Grid 12) := box12442_2_gram5_run0Rows.map Grid.ofRows
private theorem box12442_2_gram5_run0_eq : (box12442_2_gram4_left.bind (run row12442Orientation.signs 1 0xb652)) = box12442_2_gram5_run0 := by decide +kernel

private theorem box12442_2_gram5_run : box12442_2_gram4_left.bind (run row12442Orientation.signs 1 0xb652) = box12442_2_gram5_run0 :=
  box12442_2_gram5_run0_eq

def box12442_2_gram5 : Tree 12 := .close 1 0xb652
private theorem box12442_2_gram5_checked : box12442_2_gram5.checkToFrom row12442Orientation.signs (fun _ => false) box12442_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box12442_2_gram5_run (by decide +kernel)

private def box12442_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_2_gram4_right.bind (run row12442Orientation.signs 32 0xb39893a66394a9646493b983b9a293a2a972a3726372b342973276a1a271a2619321632143212130321021b661b463944293b1a2b152a271a2612130321093b8619491725172b3424321213032102197a27697a4b952437197657465b2654265))).map Grid.toRows)
private def box12442_2_gram6_run0 : Option (Grid 12) := box12442_2_gram6_run0Rows.map Grid.ofRows
private theorem box12442_2_gram6_run0_eq : (box12442_2_gram4_right.bind (run row12442Orientation.signs 32 0xb39893a66394a9646493b983b9a293a2a972a3726372b342973276a1a271a2619321632143212130321021b661b463944293b1a2b152a271a2612130321093b8619491725172b3424321213032102197a27697a4b952437197657465b2654265)) = box12442_2_gram6_run0 := by decide +kernel

private def box12442_2_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_2_gram6_run0.bind (run row12442Orientation.signs 16 0xb39893a66394a9646493b983b9a293a2a972a3726372b342973276a1a271a261))).map Grid.toRows)
private def box12442_2_gram6_run32 : Option (Grid 12) := box12442_2_gram6_run32Rows.map Grid.ofRows
private theorem box12442_2_gram6_run32_eq : (box12442_2_gram6_run0.bind (run row12442Orientation.signs 16 0xb39893a66394a9646493b983b9a293a2a972a3726372b342973276a1a271a261)) = box12442_2_gram6_run32 := by decide +kernel

private theorem box12442_2_gram6_run : box12442_2_gram4_right.bind (run row12442Orientation.signs 48 0xb39893a66394a9646493b983b9a293a2a972a3726372b342973276a1a271a2619321632143212130321021b661b463944293b1a2b152a271a2612130321093b8619491725172b3424321213032102197a27697a4b952437197657465b2654265) = box12442_2_gram6_run32 :=
  run_from_eq row12442Orientation.signs 32 16 0xb39893a66394a9646493b983b9a293a2a972a3726372b342973276a1a271a2619321632143212130321021b661b463944293b1a2b152a271a2612130321093b8619491725172b3424321213032102197a27697a4b952437197657465b2654265 box12442_2_gram6_run0_eq (box12442_2_gram6_run32_eq)

def box12442_2_gram6 : Tree 12 := .close 48 0xb39893a66394a9646493b983b9a293a2a972a3726372b342973276a1a271a2619321632143212130321021b661b463944293b1a2b152a271a2612130321093b8619491725172b3424321213032102197a27697a4b952437197657465b2654265
private theorem box12442_2_gram6_checked : box12442_2_gram6.checkToFrom row12442Orientation.signs (fun _ => false) box12442_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box12442_2_gram6_run (by decide +kernel)

def box12442_2_gram4 : Tree 12 := .split 5 0xb1646194917297a4a964 5 6 (48879753907681) box12442_2_gram5 box12442_2_gram6
private theorem box12442_2_gram4_checked : box12442_2_gram4.checkToFrom row12442Orientation.signs (fun _ => false) box12442_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box12442_2_gram4_run box12442_2_gram4_left_eq box12442_2_gram4_right_eq box12442_2_gram5_checked box12442_2_gram6_checked

def box12442_2_gram2 : Tree 12 := .split 2 0x97657465 4 6 (-157610525625456) box12442_2_gram3 box12442_2_gram4
private theorem box12442_2_gram2_checked : box12442_2_gram2.checkToFrom row12442Orientation.signs (fun _ => false) box12442_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box12442_2_gram2_run box12442_2_gram2_left_eq box12442_2_gram2_right_eq box12442_2_gram3_checked box12442_2_gram4_checked

private def box12442_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_2_gram1_right.bind (run row12442Orientation.signs 32 0x21544293937251622130321093b821b6b97597a46194b1a2b1526152b3426541a92197214321213032105176217664954265615276a165412130321051762176615276a121303210a2762176615276a121303210615221303210219797a451642130a96561949172a571324051a7b7a497a451a4a5644371403164954375a96574654265))).map Grid.toRows)
private def box12442_2_gram7_run0 : Option (Grid 12) := box12442_2_gram7_run0Rows.map Grid.ofRows
private theorem box12442_2_gram7_run0_eq : (box12442_2_gram1_right.bind (run row12442Orientation.signs 32 0x21544293937251622130321093b821b6b97597a46194b1a2b1526152b3426541a92197214321213032105176217664954265615276a165412130321051762176615276a121303210a2762176615276a121303210615221303210219797a451642130a96561949172a571324051a7b7a497a451a4a5644371403164954375a96574654265)) = box12442_2_gram7_run0 := by decide +kernel

private def box12442_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_2_gram7_run0.bind (run row12442Orientation.signs 32 0x21544293937251622130321093b821b6b97597a46194b1a2b1526152b3426541a92197214321213032105176217664954265615276a165412130321051762176615276a1))).map Grid.toRows)
private def box12442_2_gram7_run32 : Option (Grid 12) := box12442_2_gram7_run32Rows.map Grid.ofRows
private theorem box12442_2_gram7_run32_eq : (box12442_2_gram7_run0.bind (run row12442Orientation.signs 32 0x21544293937251622130321093b821b6b97597a46194b1a2b1526152b3426541a92197214321213032105176217664954265615276a165412130321051762176615276a1)) = box12442_2_gram7_run32 := by decide +kernel

private def box12442_2_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_2_gram7_run32.bind (run row12442Orientation.signs 2 0x21544293))).map Grid.toRows)
private def box12442_2_gram7_run64 : Option (Grid 12) := box12442_2_gram7_run64Rows.map Grid.ofRows
private theorem box12442_2_gram7_run64_eq : (box12442_2_gram7_run32.bind (run row12442Orientation.signs 2 0x21544293)) = box12442_2_gram7_run64 := by decide +kernel

private theorem box12442_2_gram7_run : box12442_2_gram1_right.bind (run row12442Orientation.signs 66 0x21544293937251622130321093b821b6b97597a46194b1a2b1526152b3426541a92197214321213032105176217664954265615276a165412130321051762176615276a121303210a2762176615276a121303210615221303210219797a451642130a96561949172a571324051a7b7a497a451a4a5644371403164954375a96574654265) = box12442_2_gram7_run64 :=
  run_from_eq row12442Orientation.signs 32 34 0x21544293937251622130321093b821b6b97597a46194b1a2b1526152b3426541a92197214321213032105176217664954265615276a165412130321051762176615276a121303210a2762176615276a121303210615221303210219797a451642130a96561949172a571324051a7b7a497a451a4a5644371403164954375a96574654265 box12442_2_gram7_run0_eq (run_from_eq row12442Orientation.signs 32 2 0x21544293937251622130321093b821b6b97597a46194b1a2b1526152b3426541a92197214321213032105176217664954265615276a165412130321051762176615276a1 box12442_2_gram7_run32_eq (box12442_2_gram7_run64_eq))

def box12442_2_gram7 : Tree 12 := .close 66 0x21544293937251622130321093b821b6b97597a46194b1a2b1526152b3426541a92197214321213032105176217664954265615276a165412130321051762176615276a121303210a2762176615276a121303210615221303210219797a451642130a96561949172a571324051a7b7a497a451a4a5644371403164954375a96574654265
private theorem box12442_2_gram7_checked : box12442_2_gram7.checkToFrom row12442Orientation.signs (fun _ => false) box12442_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box12442_2_gram7_run (by decide +kernel)

def box12442_2_gram1 : Tree 12 := .split 2 0x6594b264 5 6 (82005977891477) box12442_2_gram2 box12442_2_gram7
private theorem box12442_2_gram1_checked : box12442_2_gram1.checkToFrom row12442Orientation.signs (fun _ => false) box12442_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box12442_2_gram1_run box12442_2_gram1_left_eq box12442_2_gram1_right_eq box12442_2_gram2_checked box12442_2_gram7_checked

private theorem box12442_2_gram8_run : box12442_2_gram0_right.bind (run row12442Orientation.signs 0 0x0) = box12442_2_gram0_right :=
  run_from_zero row12442Orientation.signs 0 box12442_2_gram0_right

private def box12442_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_2_gram0_right 0 0 5 6 (110324860391599) false).map Grid.toRows)
private def box12442_2_gram8_left : Option (Grid 12) := box12442_2_gram8_leftRows.map Grid.ofRows
private theorem box12442_2_gram8_left_eq : splitChild? row12442Orientation.signs box12442_2_gram0_right 0 0 5 6 (110324860391599) false = box12442_2_gram8_left := by decide +kernel

private def box12442_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_2_gram0_right 0 0 5 6 (110324860391599) true).map Grid.toRows)
private def box12442_2_gram8_right : Option (Grid 12) := box12442_2_gram8_rightRows.map Grid.ofRows
private theorem box12442_2_gram8_right_eq : splitChild? row12442Orientation.signs box12442_2_gram0_right 0 0 5 6 (110324860391599) true = box12442_2_gram8_right := by decide +kernel

private theorem box12442_2_gram9_run : box12442_2_gram8_left.bind (run row12442Orientation.signs 0 0x0) = box12442_2_gram8_left :=
  run_from_zero row12442Orientation.signs 0 box12442_2_gram8_left

private def box12442_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_2_gram8_left 0 0 4 6 (-63039195157743) false).map Grid.toRows)
private def box12442_2_gram9_left : Option (Grid 12) := box12442_2_gram9_leftRows.map Grid.ofRows
private theorem box12442_2_gram9_left_eq : splitChild? row12442Orientation.signs box12442_2_gram8_left 0 0 4 6 (-63039195157743) false = box12442_2_gram9_left := by decide +kernel

private def box12442_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_2_gram8_left 0 0 4 6 (-63039195157743) true).map Grid.toRows)
private def box12442_2_gram9_right : Option (Grid 12) := box12442_2_gram9_rightRows.map Grid.ofRows
private theorem box12442_2_gram9_right_eq : splitChild? row12442Orientation.signs box12442_2_gram8_left 0 0 4 6 (-63039195157743) true = box12442_2_gram9_right := by decide +kernel

private def box12442_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_2_gram9_left.bind (run row12442Orientation.signs 2 0xb9a4a964))).map Grid.toRows)
private def box12442_2_gram10_run0 : Option (Grid 12) := box12442_2_gram10_run0Rows.map Grid.ofRows
private theorem box12442_2_gram10_run0_eq : (box12442_2_gram9_left.bind (run row12442Orientation.signs 2 0xb9a4a964)) = box12442_2_gram10_run0 := by decide +kernel

private theorem box12442_2_gram10_run : box12442_2_gram9_left.bind (run row12442Orientation.signs 2 0xb9a4a964) = box12442_2_gram10_run0 :=
  box12442_2_gram10_run0_eq

private def box12442_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_2_gram10_run0 0 0 5 6 (63039195157742) false).map Grid.toRows)
private def box12442_2_gram10_left : Option (Grid 12) := box12442_2_gram10_leftRows.map Grid.ofRows
private theorem box12442_2_gram10_left_eq : splitChild? row12442Orientation.signs box12442_2_gram10_run0 0 0 5 6 (63039195157742) false = box12442_2_gram10_left := by decide +kernel

private def box12442_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_2_gram10_run0 0 0 5 6 (63039195157742) true).map Grid.toRows)
private def box12442_2_gram10_right : Option (Grid 12) := box12442_2_gram10_rightRows.map Grid.ofRows
private theorem box12442_2_gram10_right_eq : splitChild? row12442Orientation.signs box12442_2_gram10_run0 0 0 5 6 (63039195157742) true = box12442_2_gram10_right := by decide +kernel

private def box12442_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_2_gram10_left.bind (run row12442Orientation.signs 32 0x9321219021309120321090b8219792b672b5b965b765976595a4908365b29172b0626052504276a1903140312130432093b8b398a59672b5b965b765b265426595a465b2917261525142b7a176a132414031b3402130432092b6ba96a596b965b1a2b06261526052514250423241403121304320b2654265a2b497a495a465b2b15251423241403121304320ba96b965b4657465b265426565b2324140314320b265426565b2403143ba42b6ba96a596b965b465b265619476b265b29172b26565b251a7b26597a4a56465b2a5967465b265))).map Grid.toRows)
private def box12442_2_gram11_run0 : Option (Grid 12) := box12442_2_gram11_run0Rows.map Grid.ofRows
private theorem box12442_2_gram11_run0_eq : (box12442_2_gram10_left.bind (run row12442Orientation.signs 32 0x9321219021309120321090b8219792b672b5b965b765976595a4908365b29172b0626052504276a1903140312130432093b8b398a59672b5b965b765b265426595a465b2917261525142b7a176a132414031b3402130432092b6ba96a596b965b1a2b06261526052514250423241403121304320b2654265a2b497a495a465b2b15251423241403121304320ba96b965b4657465b265426565b2324140314320b265426565b2403143ba42b6ba96a596b965b465b265619476b265b29172b26565b251a7b26597a4a56465b2a5967465b265)) = box12442_2_gram11_run0 := by decide +kernel

private def box12442_2_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_2_gram11_run0.bind (run row12442Orientation.signs 32 0x9321219021309120321090b8219792b672b5b965b765976595a4908365b29172b0626052504276a1903140312130432093b8b398a59672b5b965b765b265426595a465b2917261525142b7a176a132414031b3402130432092b6ba96a596b965b1a2b06261526052514250423241403121304320b2654265a2b497a495a465b2b15251423241403121304320ba96b965b465))).map Grid.toRows)
private def box12442_2_gram11_run32 : Option (Grid 12) := box12442_2_gram11_run32Rows.map Grid.ofRows
private theorem box12442_2_gram11_run32_eq : (box12442_2_gram11_run0.bind (run row12442Orientation.signs 32 0x9321219021309120321090b8219792b672b5b965b765976595a4908365b29172b0626052504276a1903140312130432093b8b398a59672b5b965b765b265426595a465b2917261525142b7a176a132414031b3402130432092b6ba96a596b965b1a2b06261526052514250423241403121304320b2654265a2b497a495a465b2b15251423241403121304320ba96b965b465)) = box12442_2_gram11_run32 := by decide +kernel

private def box12442_2_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_2_gram11_run32.bind (run row12442Orientation.signs 32 0x9321219021309120321090b8219792b672b5b965b765976595a4908365b29172b0626052504276a1903140312130432093b8b398a59672b5b965b765b265426595a465b2917261525142b7a176a132414031))).map Grid.toRows)
private def box12442_2_gram11_run64 : Option (Grid 12) := box12442_2_gram11_run64Rows.map Grid.ofRows
private theorem box12442_2_gram11_run64_eq : (box12442_2_gram11_run32.bind (run row12442Orientation.signs 32 0x9321219021309120321090b8219792b672b5b965b765976595a4908365b29172b0626052504276a1903140312130432093b8b398a59672b5b965b765b265426595a465b2917261525142b7a176a132414031)) = box12442_2_gram11_run64 := by decide +kernel

private def box12442_2_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_2_gram11_run64.bind (run row12442Orientation.signs 9 0x9321219021309120321090b8219792b672b5))).map Grid.toRows)
private def box12442_2_gram11_run96 : Option (Grid 12) := box12442_2_gram11_run96Rows.map Grid.ofRows
private theorem box12442_2_gram11_run96_eq : (box12442_2_gram11_run64.bind (run row12442Orientation.signs 9 0x9321219021309120321090b8219792b672b5)) = box12442_2_gram11_run96 := by decide +kernel

private theorem box12442_2_gram11_run : box12442_2_gram10_left.bind (run row12442Orientation.signs 105 0x9321219021309120321090b8219792b672b5b965b765976595a4908365b29172b0626052504276a1903140312130432093b8b398a59672b5b965b765b265426595a465b2917261525142b7a176a132414031b3402130432092b6ba96a596b965b1a2b06261526052514250423241403121304320b2654265a2b497a495a465b2b15251423241403121304320ba96b965b4657465b265426565b2324140314320b265426565b2403143ba42b6ba96a596b965b465b265619476b265b29172b26565b251a7b26597a4a56465b2a5967465b265) = box12442_2_gram11_run96 :=
  run_from_eq row12442Orientation.signs 32 73 0x9321219021309120321090b8219792b672b5b965b765976595a4908365b29172b0626052504276a1903140312130432093b8b398a59672b5b965b765b265426595a465b2917261525142b7a176a132414031b3402130432092b6ba96a596b965b1a2b06261526052514250423241403121304320b2654265a2b497a495a465b2b15251423241403121304320ba96b965b4657465b265426565b2324140314320b265426565b2403143ba42b6ba96a596b965b465b265619476b265b29172b26565b251a7b26597a4a56465b2a5967465b265 box12442_2_gram11_run0_eq (run_from_eq row12442Orientation.signs 32 41 0x9321219021309120321090b8219792b672b5b965b765976595a4908365b29172b0626052504276a1903140312130432093b8b398a59672b5b965b765b265426595a465b2917261525142b7a176a132414031b3402130432092b6ba96a596b965b1a2b06261526052514250423241403121304320b2654265a2b497a495a465b2b15251423241403121304320ba96b965b465 box12442_2_gram11_run32_eq (run_from_eq row12442Orientation.signs 32 9 0x9321219021309120321090b8219792b672b5b965b765976595a4908365b29172b0626052504276a1903140312130432093b8b398a59672b5b965b765b265426595a465b2917261525142b7a176a132414031 box12442_2_gram11_run64_eq (box12442_2_gram11_run96_eq)))

def box12442_2_gram11 : Tree 12 := .close 105 0x9321219021309120321090b8219792b672b5b965b765976595a4908365b29172b0626052504276a1903140312130432093b8b398a59672b5b965b765b265426595a465b2917261525142b7a176a132414031b3402130432092b6ba96a596b965b1a2b06261526052514250423241403121304320b2654265a2b497a495a465b2b15251423241403121304320ba96b965b4657465b265426565b2324140314320b265426565b2403143ba42b6ba96a596b965b465b265619476b265b29172b26565b251a7b26597a4a56465b2a5967465b265
private theorem box12442_2_gram11_checked : box12442_2_gram11.checkToFrom row12442Orientation.signs (fun _ => false) box12442_2_gram10_left = true :=
  Tree.checkToFrom_close_eq box12442_2_gram11_run (by decide +kernel)

private theorem box12442_2_gram12_run : box12442_2_gram10_right.bind (run row12442Orientation.signs 0 0x0) = box12442_2_gram10_right :=
  run_from_zero row12442Orientation.signs 0 box12442_2_gram10_right

private def box12442_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_2_gram10_right 0 0 5 6 (86682027774670) false).map Grid.toRows)
private def box12442_2_gram12_left : Option (Grid 12) := box12442_2_gram12_leftRows.map Grid.ofRows
private theorem box12442_2_gram12_left_eq : splitChild? row12442Orientation.signs box12442_2_gram10_right 0 0 5 6 (86682027774670) false = box12442_2_gram12_left := by decide +kernel

private def box12442_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_2_gram10_right 0 0 5 6 (86682027774670) true).map Grid.toRows)
private def box12442_2_gram12_right : Option (Grid 12) := box12442_2_gram12_rightRows.map Grid.ofRows
private theorem box12442_2_gram12_right_eq : splitChild? row12442Orientation.signs box12442_2_gram10_right 0 0 5 6 (86682027774670) true = box12442_2_gram12_right := by decide +kernel

private def box12442_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_2_gram12_left.bind (run row12442Orientation.signs 6 0x6194917297a497657465b265))).map Grid.toRows)
private def box12442_2_gram13_run0 : Option (Grid 12) := box12442_2_gram13_run0Rows.map Grid.ofRows
private theorem box12442_2_gram13_run0_eq : (box12442_2_gram12_left.bind (run row12442Orientation.signs 6 0x6194917297a497657465b265)) = box12442_2_gram13_run0 := by decide +kernel

private theorem box12442_2_gram13_run : box12442_2_gram12_left.bind (run row12442Orientation.signs 6 0x6194917297a497657465b265) = box12442_2_gram13_run0 :=
  box12442_2_gram13_run0_eq

private def box12442_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_2_gram13_run0 0 0 4 6 (-86682027774671) false).map Grid.toRows)
private def box12442_2_gram13_left : Option (Grid 12) := box12442_2_gram13_leftRows.map Grid.ofRows
private theorem box12442_2_gram13_left_eq : splitChild? row12442Orientation.signs box12442_2_gram13_run0 0 0 4 6 (-86682027774671) false = box12442_2_gram13_left := by decide +kernel

private def box12442_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_2_gram13_run0 0 0 4 6 (-86682027774671) true).map Grid.toRows)
private def box12442_2_gram13_right : Option (Grid 12) := box12442_2_gram13_rightRows.map Grid.ofRows
private theorem box12442_2_gram13_right_eq : splitChild? row12442Orientation.signs box12442_2_gram13_run0 0 0 4 6 (-86682027774671) true = box12442_2_gram13_right := by decide +kernel

private def box12442_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_2_gram13_left.bind (run row12442Orientation.signs 27 0x32a993b8b398b3a2a372a271a261213032102197a27697a461522130321051a72197ba96b9657465b9a497a4a1946194a964a5645164))).map Grid.toRows)
private def box12442_2_gram14_run0 : Option (Grid 12) := box12442_2_gram14_run0Rows.map Grid.ofRows
private theorem box12442_2_gram14_run0_eq : (box12442_2_gram13_left.bind (run row12442Orientation.signs 27 0x32a993b8b398b3a2a372a271a261213032102197a27697a461522130321051a72197ba96b9657465b9a497a4a1946194a964a5645164)) = box12442_2_gram14_run0 := by decide +kernel

private theorem box12442_2_gram14_run : box12442_2_gram13_left.bind (run row12442Orientation.signs 27 0x32a993b8b398b3a2a372a271a261213032102197a27697a461522130321051a72197ba96b9657465b9a497a4a1946194a964a5645164) = box12442_2_gram14_run0 :=
  box12442_2_gram14_run0_eq

def box12442_2_gram14 : Tree 12 := .close 27 0x32a993b8b398b3a2a372a271a261213032102197a27697a461522130321051a72197ba96b9657465b9a497a4a1946194a964a5645164
private theorem box12442_2_gram14_checked : box12442_2_gram14.checkToFrom row12442Orientation.signs (fun _ => false) box12442_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box12442_2_gram14_run (by decide +kernel)

private def box12442_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_2_gram13_right.bind (run row12442Orientation.signs 32 0x93a2a392a372a271a2612130321093b82165a19491645164b3a2a3726152a261213032102195916451646152514221303210a2542154b39851a7b965426595a4a56442b6a5966194a964))).map Grid.toRows)
private def box12442_2_gram15_run0 : Option (Grid 12) := box12442_2_gram15_run0Rows.map Grid.ofRows
private theorem box12442_2_gram15_run0_eq : (box12442_2_gram13_right.bind (run row12442Orientation.signs 32 0x93a2a392a372a271a2612130321093b82165a19491645164b3a2a3726152a261213032102195916451646152514221303210a2542154b39851a7b965426595a4a56442b6a5966194a964)) = box12442_2_gram15_run0 := by decide +kernel

private def box12442_2_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_2_gram15_run0.bind (run row12442Orientation.signs 5 0x93a2a392a372a271a261))).map Grid.toRows)
private def box12442_2_gram15_run32 : Option (Grid 12) := box12442_2_gram15_run32Rows.map Grid.ofRows
private theorem box12442_2_gram15_run32_eq : (box12442_2_gram15_run0.bind (run row12442Orientation.signs 5 0x93a2a392a372a271a261)) = box12442_2_gram15_run32 := by decide +kernel

private theorem box12442_2_gram15_run : box12442_2_gram13_right.bind (run row12442Orientation.signs 37 0x93a2a392a372a271a2612130321093b82165a19491645164b3a2a3726152a261213032102195916451646152514221303210a2542154b39851a7b965426595a4a56442b6a5966194a964) = box12442_2_gram15_run32 :=
  run_from_eq row12442Orientation.signs 32 5 0x93a2a392a372a271a2612130321093b82165a19491645164b3a2a3726152a261213032102195916451646152514221303210a2542154b39851a7b965426595a4a56442b6a5966194a964 box12442_2_gram15_run0_eq (box12442_2_gram15_run32_eq)

def box12442_2_gram15 : Tree 12 := .close 37 0x93a2a392a372a271a2612130321093b82165a19491645164b3a2a3726152a261213032102195916451646152514221303210a2542154b39851a7b965426595a4a56442b6a5966194a964
private theorem box12442_2_gram15_checked : box12442_2_gram15.checkToFrom row12442Orientation.signs (fun _ => false) box12442_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box12442_2_gram15_run (by decide +kernel)

def box12442_2_gram13 : Tree 12 := .split 6 0x6194917297a497657465b265 4 6 (-86682027774671) box12442_2_gram14 box12442_2_gram15
private theorem box12442_2_gram13_checked : box12442_2_gram13.checkToFrom row12442Orientation.signs (fun _ => false) box12442_2_gram12_left = true :=
  Tree.checkToFrom_split_eq box12442_2_gram13_run box12442_2_gram13_left_eq box12442_2_gram13_right_eq box12442_2_gram14_checked box12442_2_gram15_checked

private def box12442_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_2_gram12_right.bind (run row12442Orientation.signs 32 0x321032b8b398b29882b621b6b965b183b9a2b3a28672a372937281726152873276a1a271a26182312130321021b65176b1a281726172b15276a1a2618230213032102176617276a1213032102176617276a121303210a2762176617276a1213032102176617276a1617276a1213032106152213032106194917221303210219797a451a792b682b686957465b26551a4a564))).map Grid.toRows)
private def box12442_2_gram16_run0 : Option (Grid 12) := box12442_2_gram16_run0Rows.map Grid.ofRows
private theorem box12442_2_gram16_run0_eq : (box12442_2_gram12_right.bind (run row12442Orientation.signs 32 0x321032b8b398b29882b621b6b965b183b9a2b3a28672a372937281726152873276a1a271a26182312130321021b65176b1a281726172b15276a1a2618230213032102176617276a1213032102176617276a121303210a2762176617276a1213032102176617276a1617276a1213032106152213032106194917221303210219797a451a792b682b686957465b26551a4a564)) = box12442_2_gram16_run0 := by decide +kernel

private def box12442_2_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_2_gram16_run0.bind (run row12442Orientation.signs 32 0x321032b8b398b29882b621b6b965b183b9a2b3a28672a372937281726152873276a1a271a26182312130321021b65176b1a281726172b15276a1a2618230213032102176617276a1213032102176617276a1))).map Grid.toRows)
private def box12442_2_gram16_run32 : Option (Grid 12) := box12442_2_gram16_run32Rows.map Grid.ofRows
private theorem box12442_2_gram16_run32_eq : (box12442_2_gram16_run0.bind (run row12442Orientation.signs 32 0x321032b8b398b29882b621b6b965b183b9a2b3a28672a372937281726152873276a1a271a26182312130321021b65176b1a281726172b15276a1a2618230213032102176617276a1213032102176617276a1)) = box12442_2_gram16_run32 := by decide +kernel

private def box12442_2_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_2_gram16_run32.bind (run row12442Orientation.signs 9 0x321032b8b398b29882b621b6b965b183b9a2))).map Grid.toRows)
private def box12442_2_gram16_run64 : Option (Grid 12) := box12442_2_gram16_run64Rows.map Grid.ofRows
private theorem box12442_2_gram16_run64_eq : (box12442_2_gram16_run32.bind (run row12442Orientation.signs 9 0x321032b8b398b29882b621b6b965b183b9a2)) = box12442_2_gram16_run64 := by decide +kernel

private theorem box12442_2_gram16_run : box12442_2_gram12_right.bind (run row12442Orientation.signs 73 0x321032b8b398b29882b621b6b965b183b9a2b3a28672a372937281726152873276a1a271a26182312130321021b65176b1a281726172b15276a1a2618230213032102176617276a1213032102176617276a121303210a2762176617276a1213032102176617276a1617276a1213032106152213032106194917221303210219797a451a792b682b686957465b26551a4a564) = box12442_2_gram16_run64 :=
  run_from_eq row12442Orientation.signs 32 41 0x321032b8b398b29882b621b6b965b183b9a2b3a28672a372937281726152873276a1a271a26182312130321021b65176b1a281726172b15276a1a2618230213032102176617276a1213032102176617276a121303210a2762176617276a1213032102176617276a1617276a1213032106152213032106194917221303210219797a451a792b682b686957465b26551a4a564 box12442_2_gram16_run0_eq (run_from_eq row12442Orientation.signs 32 9 0x321032b8b398b29882b621b6b965b183b9a2b3a28672a372937281726152873276a1a271a26182312130321021b65176b1a281726172b15276a1a2618230213032102176617276a1213032102176617276a1 box12442_2_gram16_run32_eq (box12442_2_gram16_run64_eq))

def box12442_2_gram16 : Tree 12 := .close 73 0x321032b8b398b29882b621b6b965b183b9a2b3a28672a372937281726152873276a1a271a26182312130321021b65176b1a281726172b15276a1a2618230213032102176617276a1213032102176617276a121303210a2762176617276a1213032102176617276a1617276a1213032106152213032106194917221303210219797a451a792b682b686957465b26551a4a564
private theorem box12442_2_gram16_checked : box12442_2_gram16.checkToFrom row12442Orientation.signs (fun _ => false) box12442_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box12442_2_gram16_run (by decide +kernel)

def box12442_2_gram12 : Tree 12 := .split 0 0x0 5 6 (86682027774670) box12442_2_gram13 box12442_2_gram16
private theorem box12442_2_gram12_checked : box12442_2_gram12.checkToFrom row12442Orientation.signs (fun _ => false) box12442_2_gram10_right = true :=
  Tree.checkToFrom_split_eq box12442_2_gram12_run box12442_2_gram12_left_eq box12442_2_gram12_right_eq box12442_2_gram13_checked box12442_2_gram16_checked

def box12442_2_gram10 : Tree 12 := .split 2 0xb9a4a964 5 6 (63039195157742) box12442_2_gram11 box12442_2_gram12
private theorem box12442_2_gram10_checked : box12442_2_gram10.checkToFrom row12442Orientation.signs (fun _ => false) box12442_2_gram9_left = true :=
  Tree.checkToFrom_split_eq box12442_2_gram10_run box12442_2_gram10_left_eq box12442_2_gram10_right_eq box12442_2_gram11_checked box12442_2_gram12_checked

private def box12442_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_2_gram9_right.bind (run row12442Orientation.signs 16 0x64a9a96464a9a96464a9a96464a9a96464a9a96464a9a96464a9b9a461a4a964))).map Grid.toRows)
private def box12442_2_gram17_run0 : Option (Grid 12) := box12442_2_gram17_run0Rows.map Grid.ofRows
private theorem box12442_2_gram17_run0_eq : (box12442_2_gram9_right.bind (run row12442Orientation.signs 16 0x64a9a96464a9a96464a9a96464a9a96464a9a96464a9a96464a9b9a461a4a964)) = box12442_2_gram17_run0 := by decide +kernel

private theorem box12442_2_gram17_run : box12442_2_gram9_right.bind (run row12442Orientation.signs 16 0x64a9a96464a9a96464a9a96464a9a96464a9a96464a9a96464a9b9a461a4a964) = box12442_2_gram17_run0 :=
  box12442_2_gram17_run0_eq

private def box12442_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_2_gram17_run0 0 0 5 6 (63039195157742) false).map Grid.toRows)
private def box12442_2_gram17_left : Option (Grid 12) := box12442_2_gram17_leftRows.map Grid.ofRows
private theorem box12442_2_gram17_left_eq : splitChild? row12442Orientation.signs box12442_2_gram17_run0 0 0 5 6 (63039195157742) false = box12442_2_gram17_left := by decide +kernel

private def box12442_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_2_gram17_run0 0 0 5 6 (63039195157742) true).map Grid.toRows)
private def box12442_2_gram17_right : Option (Grid 12) := box12442_2_gram17_rightRows.map Grid.ofRows
private theorem box12442_2_gram17_right_eq : splitChild? row12442Orientation.signs box12442_2_gram17_run0 0 0 5 6 (63039195157742) true = box12442_2_gram17_right := by decide +kernel

private def box12442_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_2_gram17_left.bind (run row12442Orientation.signs 28 0xba21213032102197ba9697a5a295b965926597a495a4a964a564b1649164615465b274a2b152514251a792b642b6a596b265b964a5649564))).map Grid.toRows)
private def box12442_2_gram18_run0 : Option (Grid 12) := box12442_2_gram18_run0Rows.map Grid.ofRows
private theorem box12442_2_gram18_run0_eq : (box12442_2_gram17_left.bind (run row12442Orientation.signs 28 0xba21213032102197ba9697a5a295b965926597a495a4a964a564b1649164615465b274a2b152514251a792b642b6a596b265b964a5649564)) = box12442_2_gram18_run0 := by decide +kernel

private theorem box12442_2_gram18_run : box12442_2_gram17_left.bind (run row12442Orientation.signs 28 0xba21213032102197ba9697a5a295b965926597a495a4a964a564b1649164615465b274a2b152514251a792b642b6a596b265b964a5649564) = box12442_2_gram18_run0 :=
  box12442_2_gram18_run0_eq

def box12442_2_gram18 : Tree 12 := .close 28 0xba21213032102197ba9697a5a295b965926597a495a4a964a564b1649164615465b274a2b152514251a792b642b6a596b265b964a5649564
private theorem box12442_2_gram18_checked : box12442_2_gram18.checkToFrom row12442Orientation.signs (fun _ => false) box12442_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box12442_2_gram18_run (by decide +kernel)

private def box12442_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_2_gram17_right.bind (run row12442Orientation.signs 26 0x5162615221303210219551649172615221303210219792b697a597a495a4b964a5645164615251a7a59674a5b26551a4a5649564))).map Grid.toRows)
private def box12442_2_gram19_run0 : Option (Grid 12) := box12442_2_gram19_run0Rows.map Grid.ofRows
private theorem box12442_2_gram19_run0_eq : (box12442_2_gram17_right.bind (run row12442Orientation.signs 26 0x5162615221303210219551649172615221303210219792b697a597a495a4b964a5645164615251a7a59674a5b26551a4a5649564)) = box12442_2_gram19_run0 := by decide +kernel

private theorem box12442_2_gram19_run : box12442_2_gram17_right.bind (run row12442Orientation.signs 26 0x5162615221303210219551649172615221303210219792b697a597a495a4b964a5645164615251a7a59674a5b26551a4a5649564) = box12442_2_gram19_run0 :=
  box12442_2_gram19_run0_eq

def box12442_2_gram19 : Tree 12 := .close 26 0x5162615221303210219551649172615221303210219792b697a597a495a4b964a5645164615251a7a59674a5b26551a4a5649564
private theorem box12442_2_gram19_checked : box12442_2_gram19.checkToFrom row12442Orientation.signs (fun _ => false) box12442_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box12442_2_gram19_run (by decide +kernel)

def box12442_2_gram17 : Tree 12 := .split 16 0x64a9a96464a9a96464a9a96464a9a96464a9a96464a9a96464a9b9a461a4a964 5 6 (63039195157742) box12442_2_gram18 box12442_2_gram19
private theorem box12442_2_gram17_checked : box12442_2_gram17.checkToFrom row12442Orientation.signs (fun _ => false) box12442_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box12442_2_gram17_run box12442_2_gram17_left_eq box12442_2_gram17_right_eq box12442_2_gram18_checked box12442_2_gram19_checked

def box12442_2_gram9 : Tree 12 := .split 0 0x0 4 6 (-63039195157743) box12442_2_gram10 box12442_2_gram17
private theorem box12442_2_gram9_checked : box12442_2_gram9.checkToFrom row12442Orientation.signs (fun _ => false) box12442_2_gram8_left = true :=
  Tree.checkToFrom_split_eq box12442_2_gram9_run box12442_2_gram9_left_eq box12442_2_gram9_right_eq box12442_2_gram10_checked box12442_2_gram17_checked

private theorem box12442_2_gram20_run : box12442_2_gram8_right.bind (run row12442Orientation.signs 0 0x0) = box12442_2_gram8_right :=
  run_from_zero row12442Orientation.signs 0 box12442_2_gram8_right

private def box12442_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_2_gram8_right 0 0 4 6 (-63039195157743) false).map Grid.toRows)
private def box12442_2_gram20_left : Option (Grid 12) := box12442_2_gram20_leftRows.map Grid.ofRows
private theorem box12442_2_gram20_left_eq : splitChild? row12442Orientation.signs box12442_2_gram8_right 0 0 4 6 (-63039195157743) false = box12442_2_gram20_left := by decide +kernel

private def box12442_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_2_gram8_right 0 0 4 6 (-63039195157743) true).map Grid.toRows)
private def box12442_2_gram20_right : Option (Grid 12) := box12442_2_gram20_rightRows.map Grid.ofRows
private theorem box12442_2_gram20_right_eq : splitChild? row12442Orientation.signs box12442_2_gram8_right 0 0 4 6 (-63039195157743) true = box12442_2_gram20_right := by decide +kernel

private def box12442_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_2_gram20_left.bind (run row12442Orientation.signs 26 0x7651652121303210517621765162615276a151767695619491726152213032106597219797a451a79765746565b451a4a964a564))).map Grid.toRows)
private def box12442_2_gram21_run0 : Option (Grid 12) := box12442_2_gram21_run0Rows.map Grid.ofRows
private theorem box12442_2_gram21_run0_eq : (box12442_2_gram20_left.bind (run row12442Orientation.signs 26 0x7651652121303210517621765162615276a151767695619491726152213032106597219797a451a79765746565b451a4a964a564)) = box12442_2_gram21_run0 := by decide +kernel

private theorem box12442_2_gram21_run : box12442_2_gram20_left.bind (run row12442Orientation.signs 26 0x7651652121303210517621765162615276a151767695619491726152213032106597219797a451a79765746565b451a4a964a564) = box12442_2_gram21_run0 :=
  box12442_2_gram21_run0_eq

def box12442_2_gram21 : Tree 12 := .close 26 0x7651652121303210517621765162615276a151767695619491726152213032106597219797a451a79765746565b451a4a964a564
private theorem box12442_2_gram21_checked : box12442_2_gram21.checkToFrom row12442Orientation.signs (fun _ => false) box12442_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box12442_2_gram21_run (by decide +kernel)

private def box12442_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_2_gram20_right.bind (run row12442Orientation.signs 21 0x61755162615276212130321065a951a72176a964a56476546152a57165a964a951a761a451a4a964a564))).map Grid.toRows)
private def box12442_2_gram22_run0 : Option (Grid 12) := box12442_2_gram22_run0Rows.map Grid.ofRows
private theorem box12442_2_gram22_run0_eq : (box12442_2_gram20_right.bind (run row12442Orientation.signs 21 0x61755162615276212130321065a951a72176a964a56476546152a57165a964a951a761a451a4a964a564)) = box12442_2_gram22_run0 := by decide +kernel

private theorem box12442_2_gram22_run : box12442_2_gram20_right.bind (run row12442Orientation.signs 21 0x61755162615276212130321065a951a72176a964a56476546152a57165a964a951a761a451a4a964a564) = box12442_2_gram22_run0 :=
  box12442_2_gram22_run0_eq

def box12442_2_gram22 : Tree 12 := .close 21 0x61755162615276212130321065a951a72176a964a56476546152a57165a964a951a761a451a4a964a564
private theorem box12442_2_gram22_checked : box12442_2_gram22.checkToFrom row12442Orientation.signs (fun _ => false) box12442_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box12442_2_gram22_run (by decide +kernel)

def box12442_2_gram20 : Tree 12 := .split 0 0x0 4 6 (-63039195157743) box12442_2_gram21 box12442_2_gram22
private theorem box12442_2_gram20_checked : box12442_2_gram20.checkToFrom row12442Orientation.signs (fun _ => false) box12442_2_gram8_right = true :=
  Tree.checkToFrom_split_eq box12442_2_gram20_run box12442_2_gram20_left_eq box12442_2_gram20_right_eq box12442_2_gram21_checked box12442_2_gram22_checked

def box12442_2_gram8 : Tree 12 := .split 0 0x0 5 6 (110324860391599) box12442_2_gram9 box12442_2_gram20
private theorem box12442_2_gram8_checked : box12442_2_gram8.checkToFrom row12442Orientation.signs (fun _ => false) box12442_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box12442_2_gram8_run box12442_2_gram8_left_eq box12442_2_gram8_right_eq box12442_2_gram9_checked box12442_2_gram20_checked

def box12442_2_gram0 : Tree 12 := .split 3 0x2130b1a43270 4 6 (-110324860391599) box12442_2_gram1 box12442_2_gram8
private theorem box12442_2_gram0_checked : box12442_2_gram0.checkToFrom row12442Orientation.signs (fun _ => false) box12442_2_start = true :=
  Tree.checkToFrom_split_eq box12442_2_gram0_run box12442_2_gram0_left_eq box12442_2_gram0_right_eq box12442_2_gram1_checked box12442_2_gram8_checked

def box12442_2 : CoherenceTree 12 := .box box12442_2_gram0

theorem box12442_2_checked : box12442_2.withAngles row12442Pattern row12442Orientation.signs row12442Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12442Pattern) (s := row12442Orientation.signs) (cuts := row12442Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box12442_2_gram0)
    box12442_2_start_eq box12442_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
