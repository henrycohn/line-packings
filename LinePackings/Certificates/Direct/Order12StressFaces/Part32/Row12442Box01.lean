module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12442 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12442_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12442Pattern row12442Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box12442_1_start : Option (Grid 12) := box12442_1_startRows.map Grid.ofRows
private theorem box12442_1_start_eq : (some (angleStart row12442Pattern row12442Cuts (204157319045446, 204526754952379))) = box12442_1_start := by decide +kernel

private def box12442_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_1_start.bind (run row12442Orientation.signs 5 0x4031213043bab1a43270))).map Grid.toRows)
private def box12442_1_gram0_run0 : Option (Grid 12) := box12442_1_gram0_run0Rows.map Grid.ofRows
private theorem box12442_1_gram0_run0_eq : (box12442_1_start.bind (run row12442Orientation.signs 5 0x4031213043bab1a43270)) = box12442_1_gram0_run0 := by decide +kernel

private theorem box12442_1_gram0_run : box12442_1_start.bind (run row12442Orientation.signs 5 0x4031213043bab1a43270) = box12442_1_gram0_run0 :=
  box12442_1_gram0_run0_eq

private def box12442_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_1_gram0_run0 0 0 4 6 (-109603744591010) false).map Grid.toRows)
private def box12442_1_gram0_left : Option (Grid 12) := box12442_1_gram0_leftRows.map Grid.ofRows
private theorem box12442_1_gram0_left_eq : splitChild? row12442Orientation.signs box12442_1_gram0_run0 0 0 4 6 (-109603744591010) false = box12442_1_gram0_left := by decide +kernel

private def box12442_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_1_gram0_run0 0 0 4 6 (-109603744591010) true).map Grid.toRows)
private def box12442_1_gram0_right : Option (Grid 12) := box12442_1_gram0_rightRows.map Grid.ofRows
private theorem box12442_1_gram0_right_eq : splitChild? row12442Orientation.signs box12442_1_gram0_run0 0 0 4 6 (-109603744591010) true = box12442_1_gram0_right := by decide +kernel

private def box12442_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_1_gram0_left.bind (run row12442Orientation.signs 2 0x86b46594))).map Grid.toRows)
private def box12442_1_gram1_run0 : Option (Grid 12) := box12442_1_gram1_run0Rows.map Grid.ofRows
private theorem box12442_1_gram1_run0_eq : (box12442_1_gram0_left.bind (run row12442Orientation.signs 2 0x86b46594)) = box12442_1_gram1_run0 := by decide +kernel

private theorem box12442_1_gram1_run : box12442_1_gram0_left.bind (run row12442Orientation.signs 2 0x86b46594) = box12442_1_gram1_run0 :=
  box12442_1_gram1_run0_eq

private def box12442_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_1_gram1_run0 0 0 5 6 (82113814793138) false).map Grid.toRows)
private def box12442_1_gram1_left : Option (Grid 12) := box12442_1_gram1_leftRows.map Grid.ofRows
private theorem box12442_1_gram1_left_eq : splitChild? row12442Orientation.signs box12442_1_gram1_run0 0 0 5 6 (82113814793138) false = box12442_1_gram1_left := by decide +kernel

private def box12442_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_1_gram1_run0 0 0 5 6 (82113814793138) true).map Grid.toRows)
private def box12442_1_gram1_right : Option (Grid 12) := box12442_1_gram1_rightRows.map Grid.ofRows
private theorem box12442_1_gram1_right_eq : splitChild? row12442Orientation.signs box12442_1_gram1_run0 0 0 5 6 (82113814793138) true = box12442_1_gram1_right := by decide +kernel

private def box12442_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_1_gram1_left.bind (run row12442Orientation.signs 5 0xa9b4b95297657465b265))).map Grid.toRows)
private def box12442_1_gram2_run0 : Option (Grid 12) := box12442_1_gram2_run0Rows.map Grid.ofRows
private theorem box12442_1_gram2_run0_eq : (box12442_1_gram1_left.bind (run row12442Orientation.signs 5 0xa9b4b95297657465b265)) = box12442_1_gram2_run0 := by decide +kernel

private theorem box12442_1_gram2_run : box12442_1_gram1_left.bind (run row12442Orientation.signs 5 0xa9b4b95297657465b265) = box12442_1_gram2_run0 :=
  box12442_1_gram2_run0_eq

private def box12442_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_1_gram2_run0 0 0 4 6 (-157065249771695) false).map Grid.toRows)
private def box12442_1_gram2_left : Option (Grid 12) := box12442_1_gram2_leftRows.map Grid.ofRows
private theorem box12442_1_gram2_left_eq : splitChild? row12442Orientation.signs box12442_1_gram2_run0 0 0 4 6 (-157065249771695) false = box12442_1_gram2_left := by decide +kernel

private def box12442_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_1_gram2_run0 0 0 4 6 (-157065249771695) true).map Grid.toRows)
private def box12442_1_gram2_right : Option (Grid 12) := box12442_1_gram2_rightRows.map Grid.ofRows
private theorem box12442_1_gram2_right_eq : splitChild? row12442Orientation.signs box12442_1_gram2_run0 0 0 4 6 (-157065249771695) true = box12442_1_gram2_right := by decide +kernel

private def box12442_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_1_gram2_left.bind (run row12442Orientation.signs 23 0xb264b48342838492b3428432432182402130321021a992b682b642b68496a296a27686b4b9a476a491a4a964b264))).map Grid.toRows)
private def box12442_1_gram3_run0 : Option (Grid 12) := box12442_1_gram3_run0Rows.map Grid.ofRows
private theorem box12442_1_gram3_run0_eq : (box12442_1_gram2_left.bind (run row12442Orientation.signs 23 0xb264b48342838492b3428432432182402130321021a992b682b642b68496a296a27686b4b9a476a491a4a964b264)) = box12442_1_gram3_run0 := by decide +kernel

private theorem box12442_1_gram3_run : box12442_1_gram2_left.bind (run row12442Orientation.signs 23 0xb264b48342838492b3428432432182402130321021a992b682b642b68496a296a27686b4b9a476a491a4a964b264) = box12442_1_gram3_run0 :=
  box12442_1_gram3_run0_eq

def box12442_1_gram3 : Tree 12 := .close 23 0xb264b48342838492b3428432432182402130321021a992b682b642b68496a296a27686b4b9a476a491a4a964b264
private theorem box12442_1_gram3_checked : box12442_1_gram3.checkToFrom row12442Orientation.signs (fun _ => false) box12442_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box12442_1_gram3_run (by decide +kernel)

private def box12442_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_1_gram2_right.bind (run row12442Orientation.signs 5 0xb1646194917297a4a964))).map Grid.toRows)
private def box12442_1_gram4_run0 : Option (Grid 12) := box12442_1_gram4_run0Rows.map Grid.ofRows
private theorem box12442_1_gram4_run0_eq : (box12442_1_gram2_right.bind (run row12442Orientation.signs 5 0xb1646194917297a4a964)) = box12442_1_gram4_run0 := by decide +kernel

private theorem box12442_1_gram4_run : box12442_1_gram2_right.bind (run row12442Orientation.signs 5 0xb1646194917297a4a964) = box12442_1_gram4_run0 :=
  box12442_1_gram4_run0_eq

private def box12442_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_1_gram4_run0 0 0 5 6 (48397274511389) false).map Grid.toRows)
private def box12442_1_gram4_left : Option (Grid 12) := box12442_1_gram4_leftRows.map Grid.ofRows
private theorem box12442_1_gram4_left_eq : splitChild? row12442Orientation.signs box12442_1_gram4_run0 0 0 5 6 (48397274511389) false = box12442_1_gram4_left := by decide +kernel

private def box12442_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_1_gram4_run0 0 0 5 6 (48397274511389) true).map Grid.toRows)
private def box12442_1_gram4_right : Option (Grid 12) := box12442_1_gram4_rightRows.map Grid.ofRows
private theorem box12442_1_gram4_right_eq : splitChild? row12442Orientation.signs box12442_1_gram4_run0 0 0 5 6 (48397274511389) true = box12442_1_gram4_right := by decide +kernel

private def box12442_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_1_gram4_left.bind (run row12442Orientation.signs 1 0xb652))).map Grid.toRows)
private def box12442_1_gram5_run0 : Option (Grid 12) := box12442_1_gram5_run0Rows.map Grid.ofRows
private theorem box12442_1_gram5_run0_eq : (box12442_1_gram4_left.bind (run row12442Orientation.signs 1 0xb652)) = box12442_1_gram5_run0 := by decide +kernel

private theorem box12442_1_gram5_run : box12442_1_gram4_left.bind (run row12442Orientation.signs 1 0xb652) = box12442_1_gram5_run0 :=
  box12442_1_gram5_run0_eq

def box12442_1_gram5 : Tree 12 := .close 1 0xb652
private theorem box12442_1_gram5_checked : box12442_1_gram5.checkToFrom row12442Orientation.signs (fun _ => false) box12442_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box12442_1_gram5_run (by decide +kernel)

private def box12442_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_1_gram4_right.bind (run row12442Orientation.signs 32 0xb183b3a2b1a2a392a37281728732a271a2618231823021303210b39821b661b4a194b1a2a972b15293429732a271a2612130321093b86194917281725172b3424321213032102197a27697a4b95282b697657465b2654265))).map Grid.toRows)
private def box12442_1_gram6_run0 : Option (Grid 12) := box12442_1_gram6_run0Rows.map Grid.ofRows
private theorem box12442_1_gram6_run0_eq : (box12442_1_gram4_right.bind (run row12442Orientation.signs 32 0xb183b3a2b1a2a392a37281728732a271a2618231823021303210b39821b661b4a194b1a2a972b15293429732a271a2612130321093b86194917281725172b3424321213032102197a27697a4b95282b697657465b2654265)) = box12442_1_gram6_run0 := by decide +kernel

private def box12442_1_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_1_gram6_run0.bind (run row12442Orientation.signs 12 0xb183b3a2b1a2a392a37281728732a271a261823182302130))).map Grid.toRows)
private def box12442_1_gram6_run32 : Option (Grid 12) := box12442_1_gram6_run32Rows.map Grid.ofRows
private theorem box12442_1_gram6_run32_eq : (box12442_1_gram6_run0.bind (run row12442Orientation.signs 12 0xb183b3a2b1a2a392a37281728732a271a261823182302130)) = box12442_1_gram6_run32 := by decide +kernel

private theorem box12442_1_gram6_run : box12442_1_gram4_right.bind (run row12442Orientation.signs 44 0xb183b3a2b1a2a392a37281728732a271a2618231823021303210b39821b661b4a194b1a2a972b15293429732a271a2612130321093b86194917281725172b3424321213032102197a27697a4b95282b697657465b2654265) = box12442_1_gram6_run32 :=
  run_from_eq row12442Orientation.signs 32 12 0xb183b3a2b1a2a392a37281728732a271a2618231823021303210b39821b661b4a194b1a2a972b15293429732a271a2612130321093b86194917281725172b3424321213032102197a27697a4b95282b697657465b2654265 box12442_1_gram6_run0_eq (box12442_1_gram6_run32_eq)

def box12442_1_gram6 : Tree 12 := .close 44 0xb183b3a2b1a2a392a37281728732a271a2618231823021303210b39821b661b4a194b1a2a972b15293429732a271a2612130321093b86194917281725172b3424321213032102197a27697a4b95282b697657465b2654265
private theorem box12442_1_gram6_checked : box12442_1_gram6.checkToFrom row12442Orientation.signs (fun _ => false) box12442_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box12442_1_gram6_run (by decide +kernel)

def box12442_1_gram4 : Tree 12 := .split 5 0xb1646194917297a4a964 5 6 (48397274511389) box12442_1_gram5 box12442_1_gram6
private theorem box12442_1_gram4_checked : box12442_1_gram4.checkToFrom row12442Orientation.signs (fun _ => false) box12442_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box12442_1_gram4_run box12442_1_gram4_left_eq box12442_1_gram4_right_eq box12442_1_gram5_checked box12442_1_gram6_checked

def box12442_1_gram2 : Tree 12 := .split 5 0xa9b4b95297657465b265 4 6 (-157065249771695) box12442_1_gram3 box12442_1_gram4
private theorem box12442_1_gram2_checked : box12442_1_gram2.checkToFrom row12442Orientation.signs (fun _ => false) box12442_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box12442_1_gram2_run box12442_1_gram2_left_eq box12442_1_gram2_right_eq box12442_1_gram3_checked box12442_1_gram4_checked

private def box12442_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_1_gram1_right.bind (run row12442Orientation.signs 32 0x21544293516293212130321093b821769172b34276a1432121303210b9756152972121303210217676a1615221303210219797a4516421303210a96561949172a5712130321051a72197b7a497a451a4a5646495a965976574654265))).map Grid.toRows)
private def box12442_1_gram7_run0 : Option (Grid 12) := box12442_1_gram7_run0Rows.map Grid.ofRows
private theorem box12442_1_gram7_run0_eq : (box12442_1_gram1_right.bind (run row12442Orientation.signs 32 0x21544293516293212130321093b821769172b34276a1432121303210b9756152972121303210217676a1615221303210219797a4516421303210a96561949172a5712130321051a72197b7a497a451a4a5646495a965976574654265)) = box12442_1_gram7_run0 := by decide +kernel

private def box12442_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_1_gram7_run0.bind (run row12442Orientation.signs 14 0x21544293516293212130321093b821769172b34276a1432121303210))).map Grid.toRows)
private def box12442_1_gram7_run32 : Option (Grid 12) := box12442_1_gram7_run32Rows.map Grid.ofRows
private theorem box12442_1_gram7_run32_eq : (box12442_1_gram7_run0.bind (run row12442Orientation.signs 14 0x21544293516293212130321093b821769172b34276a1432121303210)) = box12442_1_gram7_run32 := by decide +kernel

private theorem box12442_1_gram7_run : box12442_1_gram1_right.bind (run row12442Orientation.signs 46 0x21544293516293212130321093b821769172b34276a1432121303210b9756152972121303210217676a1615221303210219797a4516421303210a96561949172a5712130321051a72197b7a497a451a4a5646495a965976574654265) = box12442_1_gram7_run32 :=
  run_from_eq row12442Orientation.signs 32 14 0x21544293516293212130321093b821769172b34276a1432121303210b9756152972121303210217676a1615221303210219797a4516421303210a96561949172a5712130321051a72197b7a497a451a4a5646495a965976574654265 box12442_1_gram7_run0_eq (box12442_1_gram7_run32_eq)

def box12442_1_gram7 : Tree 12 := .close 46 0x21544293516293212130321093b821769172b34276a1432121303210b9756152972121303210217676a1615221303210219797a4516421303210a96561949172a5712130321051a72197b7a497a451a4a5646495a965976574654265
private theorem box12442_1_gram7_checked : box12442_1_gram7.checkToFrom row12442Orientation.signs (fun _ => false) box12442_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box12442_1_gram7_run (by decide +kernel)

def box12442_1_gram1 : Tree 12 := .split 2 0x86b46594 5 6 (82113814793138) box12442_1_gram2 box12442_1_gram7
private theorem box12442_1_gram1_checked : box12442_1_gram1.checkToFrom row12442Orientation.signs (fun _ => false) box12442_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box12442_1_gram1_run box12442_1_gram1_left_eq box12442_1_gram1_right_eq box12442_1_gram2_checked box12442_1_gram7_checked

private theorem box12442_1_gram8_run : box12442_1_gram0_right.bind (run row12442Orientation.signs 0 0x0) = box12442_1_gram0_right :=
  run_from_zero row12442Orientation.signs 0 box12442_1_gram0_right

private def box12442_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_1_gram0_right 0 0 5 6 (109603744591009) false).map Grid.toRows)
private def box12442_1_gram8_left : Option (Grid 12) := box12442_1_gram8_leftRows.map Grid.ofRows
private theorem box12442_1_gram8_left_eq : splitChild? row12442Orientation.signs box12442_1_gram0_right 0 0 5 6 (109603744591009) false = box12442_1_gram8_left := by decide +kernel

private def box12442_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_1_gram0_right 0 0 5 6 (109603744591009) true).map Grid.toRows)
private def box12442_1_gram8_right : Option (Grid 12) := box12442_1_gram8_rightRows.map Grid.ofRows
private theorem box12442_1_gram8_right_eq : splitChild? row12442Orientation.signs box12442_1_gram0_right 0 0 5 6 (109603744591009) true = box12442_1_gram8_right := by decide +kernel

private def box12442_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_1_gram8_left.bind (run row12442Orientation.signs 1 0xb265))).map Grid.toRows)
private def box12442_1_gram9_run0 : Option (Grid 12) := box12442_1_gram9_run0Rows.map Grid.ofRows
private theorem box12442_1_gram9_run0_eq : (box12442_1_gram8_left.bind (run row12442Orientation.signs 1 0xb265)) = box12442_1_gram9_run0 := by decide +kernel

private theorem box12442_1_gram9_run : box12442_1_gram8_left.bind (run row12442Orientation.signs 1 0xb265) = box12442_1_gram9_run0 :=
  box12442_1_gram9_run0_eq

private def box12442_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_1_gram9_run0 0 0 4 6 (-62142239410325) false).map Grid.toRows)
private def box12442_1_gram9_left : Option (Grid 12) := box12442_1_gram9_leftRows.map Grid.ofRows
private theorem box12442_1_gram9_left_eq : splitChild? row12442Orientation.signs box12442_1_gram9_run0 0 0 4 6 (-62142239410325) false = box12442_1_gram9_left := by decide +kernel

private def box12442_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_1_gram9_run0 0 0 4 6 (-62142239410325) true).map Grid.toRows)
private def box12442_1_gram9_right : Option (Grid 12) := box12442_1_gram9_rightRows.map Grid.ofRows
private theorem box12442_1_gram9_right_eq : splitChild? row12442Orientation.signs box12442_1_gram9_run0 0 0 4 6 (-62142239410325) true = box12442_1_gram9_right := by decide +kernel

private def box12442_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_1_gram9_left.bind (run row12442Orientation.signs 1 0xa964))).map Grid.toRows)
private def box12442_1_gram10_run0 : Option (Grid 12) := box12442_1_gram10_run0Rows.map Grid.ofRows
private theorem box12442_1_gram10_run0_eq : (box12442_1_gram9_left.bind (run row12442Orientation.signs 1 0xa964)) = box12442_1_gram10_run0 := by decide +kernel

private theorem box12442_1_gram10_run : box12442_1_gram9_left.bind (run row12442Orientation.signs 1 0xa964) = box12442_1_gram10_run0 :=
  box12442_1_gram10_run0_eq

private def box12442_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_1_gram10_run0 0 0 5 6 (62142239410324) false).map Grid.toRows)
private def box12442_1_gram10_left : Option (Grid 12) := box12442_1_gram10_leftRows.map Grid.ofRows
private theorem box12442_1_gram10_left_eq : splitChild? row12442Orientation.signs box12442_1_gram10_run0 0 0 5 6 (62142239410324) false = box12442_1_gram10_left := by decide +kernel

private def box12442_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_1_gram10_run0 0 0 5 6 (62142239410324) true).map Grid.toRows)
private def box12442_1_gram10_right : Option (Grid 12) := box12442_1_gram10_rightRows.map Grid.ofRows
private theorem box12442_1_gram10_right_eq : splitChild? row12442Orientation.signs box12442_1_gram10_run0 0 0 5 6 (62142239410324) true = box12442_1_gram10_right := by decide +kernel

private def box12442_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_1_gram10_left.bind (run row12442Orientation.signs 32 0x32103297219792b672b5b965b765976595a465b29732b7a176a12130321093b8b398a596b965b265215465b2b1526152b342514232414321213043203210b265426595a46194215465b29172b265426597a465b242b6a596b4657465b26565b251a7b265a56465b2b952a596b265))).map Grid.toRows)
private def box12442_1_gram11_run0 : Option (Grid 12) := box12442_1_gram11_run0Rows.map Grid.ofRows
private theorem box12442_1_gram11_run0_eq : (box12442_1_gram10_left.bind (run row12442Orientation.signs 32 0x32103297219792b672b5b965b765976595a465b29732b7a176a12130321093b8b398a596b965b265215465b2b1526152b342514232414321213043203210b265426595a46194215465b29172b265426597a465b242b6a596b4657465b26565b251a7b265a56465b2b952a596b265)) = box12442_1_gram11_run0 := by decide +kernel

private def box12442_1_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_1_gram11_run0.bind (run row12442Orientation.signs 23 0x32103297219792b672b5b965b765976595a465b29732b7a176a12130321093b8b398a596b965b265215465b2b152))).map Grid.toRows)
private def box12442_1_gram11_run32 : Option (Grid 12) := box12442_1_gram11_run32Rows.map Grid.ofRows
private theorem box12442_1_gram11_run32_eq : (box12442_1_gram11_run0.bind (run row12442Orientation.signs 23 0x32103297219792b672b5b965b765976595a465b29732b7a176a12130321093b8b398a596b965b265215465b2b152)) = box12442_1_gram11_run32 := by decide +kernel

private theorem box12442_1_gram11_run : box12442_1_gram10_left.bind (run row12442Orientation.signs 55 0x32103297219792b672b5b965b765976595a465b29732b7a176a12130321093b8b398a596b965b265215465b2b1526152b342514232414321213043203210b265426595a46194215465b29172b265426597a465b242b6a596b4657465b26565b251a7b265a56465b2b952a596b265) = box12442_1_gram11_run32 :=
  run_from_eq row12442Orientation.signs 32 23 0x32103297219792b672b5b965b765976595a465b29732b7a176a12130321093b8b398a596b965b265215465b2b1526152b342514232414321213043203210b265426595a46194215465b29172b265426597a465b242b6a596b4657465b26565b251a7b265a56465b2b952a596b265 box12442_1_gram11_run0_eq (box12442_1_gram11_run32_eq)

def box12442_1_gram11 : Tree 12 := .close 55 0x32103297219792b672b5b965b765976595a465b29732b7a176a12130321093b8b398a596b965b265215465b2b1526152b342514232414321213043203210b265426595a46194215465b29172b265426597a465b242b6a596b4657465b26565b251a7b265a56465b2b952a596b265
private theorem box12442_1_gram11_checked : box12442_1_gram11.checkToFrom row12442Orientation.signs (fun _ => false) box12442_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box12442_1_gram11_run (by decide +kernel)

private def box12442_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_1_gram10_right.bind (run row12442Orientation.signs 3 0x917297a47465))).map Grid.toRows)
private def box12442_1_gram12_run0 : Option (Grid 12) := box12442_1_gram12_run0Rows.map Grid.ofRows
private theorem box12442_1_gram12_run0_eq : (box12442_1_gram10_right.bind (run row12442Orientation.signs 3 0x917297a47465)) = box12442_1_gram12_run0 := by decide +kernel

private theorem box12442_1_gram12_run : box12442_1_gram10_right.bind (run row12442Orientation.signs 3 0x917297a47465) = box12442_1_gram12_run0 :=
  box12442_1_gram12_run0_eq

private def box12442_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_1_gram12_run0 0 0 4 6 (-85872992000668) false).map Grid.toRows)
private def box12442_1_gram12_left : Option (Grid 12) := box12442_1_gram12_leftRows.map Grid.ofRows
private theorem box12442_1_gram12_left_eq : splitChild? row12442Orientation.signs box12442_1_gram12_run0 0 0 4 6 (-85872992000668) false = box12442_1_gram12_left := by decide +kernel

private def box12442_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_1_gram12_run0 0 0 4 6 (-85872992000668) true).map Grid.toRows)
private def box12442_1_gram12_right : Option (Grid 12) := box12442_1_gram12_rightRows.map Grid.ofRows
private theorem box12442_1_gram12_right_eq : splitChild? row12442Orientation.signs box12442_1_gram12_run0 0 0 4 6 (-85872992000668) true = box12442_1_gram12_right := by decide +kernel

private def box12442_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_1_gram12_left.bind (run row12442Orientation.signs 31 0xb432b2a142a14291a271a261432121303210b39821a6b16493729172b152615242a1a2712130321051a72197a27697a4a1946194b9647465b9a4a964a564))).map Grid.toRows)
private def box12442_1_gram13_run0 : Option (Grid 12) := box12442_1_gram13_run0Rows.map Grid.ofRows
private theorem box12442_1_gram13_run0_eq : (box12442_1_gram12_left.bind (run row12442Orientation.signs 31 0xb432b2a142a14291a271a261432121303210b39821a6b16493729172b152615242a1a2712130321051a72197a27697a4a1946194b9647465b9a4a964a564)) = box12442_1_gram13_run0 := by decide +kernel

private theorem box12442_1_gram13_run : box12442_1_gram12_left.bind (run row12442Orientation.signs 31 0xb432b2a142a14291a271a261432121303210b39821a6b16493729172b152615242a1a2712130321051a72197a27697a4a1946194b9647465b9a4a964a564) = box12442_1_gram13_run0 :=
  box12442_1_gram13_run0_eq

def box12442_1_gram13 : Tree 12 := .close 31 0xb432b2a142a14291a271a261432121303210b39821a6b16493729172b152615242a1a2712130321051a72197a27697a4a1946194b9647465b9a4a964a564
private theorem box12442_1_gram13_checked : box12442_1_gram13.checkToFrom row12442Orientation.signs (fun _ => false) box12442_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box12442_1_gram13_run (by decide +kernel)

private def box12442_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_1_gram12_right.bind (run row12442Orientation.signs 3 0xb9a46194a964))).map Grid.toRows)
private def box12442_1_gram14_run0 : Option (Grid 12) := box12442_1_gram14_run0Rows.map Grid.ofRows
private theorem box12442_1_gram14_run0_eq : (box12442_1_gram12_right.bind (run row12442Orientation.signs 3 0xb9a46194a964)) = box12442_1_gram14_run0 := by decide +kernel

private theorem box12442_1_gram14_run : box12442_1_gram12_right.bind (run row12442Orientation.signs 3 0xb9a46194a964) = box12442_1_gram14_run0 :=
  box12442_1_gram14_run0_eq

private def box12442_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_1_gram14_run0 0 0 5 6 (85872992000666) false).map Grid.toRows)
private def box12442_1_gram14_left : Option (Grid 12) := box12442_1_gram14_leftRows.map Grid.ofRows
private theorem box12442_1_gram14_left_eq : splitChild? row12442Orientation.signs box12442_1_gram14_run0 0 0 5 6 (85872992000666) false = box12442_1_gram14_left := by decide +kernel

private def box12442_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_1_gram14_run0 0 0 5 6 (85872992000666) true).map Grid.toRows)
private def box12442_1_gram14_right : Option (Grid 12) := box12442_1_gram14_rightRows.map Grid.ofRows
private theorem box12442_1_gram14_right_eq : splitChild? row12442Orientation.signs box12442_1_gram14_run0 0 0 5 6 (85872992000666) true = box12442_1_gram14_right := by decide +kernel

private def box12442_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_1_gram14_left.bind (run row12442Orientation.signs 16 0x615221303210216551646152514221303210215451a74265a56442b6a596b265))).map Grid.toRows)
private def box12442_1_gram15_run0 : Option (Grid 12) := box12442_1_gram15_run0Rows.map Grid.ofRows
private theorem box12442_1_gram15_run0_eq : (box12442_1_gram14_left.bind (run row12442Orientation.signs 16 0x615221303210216551646152514221303210215451a74265a56442b6a596b265)) = box12442_1_gram15_run0 := by decide +kernel

private theorem box12442_1_gram15_run : box12442_1_gram14_left.bind (run row12442Orientation.signs 16 0x615221303210216551646152514221303210215451a74265a56442b6a596b265) = box12442_1_gram15_run0 :=
  box12442_1_gram15_run0_eq

def box12442_1_gram15 : Tree 12 := .close 16 0x615221303210216551646152514221303210215451a74265a56442b6a596b265
private theorem box12442_1_gram15_checked : box12442_1_gram15.checkToFrom row12442Orientation.signs (fun _ => false) box12442_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box12442_1_gram15_run (by decide +kernel)

private def box12442_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_1_gram14_right.bind (run row12442Orientation.signs 14 0x216551645162615221303210219797a451a792b67465b265a5645164))).map Grid.toRows)
private def box12442_1_gram16_run0 : Option (Grid 12) := box12442_1_gram16_run0Rows.map Grid.ofRows
private theorem box12442_1_gram16_run0_eq : (box12442_1_gram14_right.bind (run row12442Orientation.signs 14 0x216551645162615221303210219797a451a792b67465b265a5645164)) = box12442_1_gram16_run0 := by decide +kernel

private theorem box12442_1_gram16_run : box12442_1_gram14_right.bind (run row12442Orientation.signs 14 0x216551645162615221303210219797a451a792b67465b265a5645164) = box12442_1_gram16_run0 :=
  box12442_1_gram16_run0_eq

def box12442_1_gram16 : Tree 12 := .close 14 0x216551645162615221303210219797a451a792b67465b265a5645164
private theorem box12442_1_gram16_checked : box12442_1_gram16.checkToFrom row12442Orientation.signs (fun _ => false) box12442_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box12442_1_gram16_run (by decide +kernel)

def box12442_1_gram14 : Tree 12 := .split 3 0xb9a46194a964 5 6 (85872992000666) box12442_1_gram15 box12442_1_gram16
private theorem box12442_1_gram14_checked : box12442_1_gram14.checkToFrom row12442Orientation.signs (fun _ => false) box12442_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box12442_1_gram14_run box12442_1_gram14_left_eq box12442_1_gram14_right_eq box12442_1_gram15_checked box12442_1_gram16_checked

def box12442_1_gram12 : Tree 12 := .split 3 0x917297a47465 4 6 (-85872992000668) box12442_1_gram13 box12442_1_gram14
private theorem box12442_1_gram12_checked : box12442_1_gram12.checkToFrom row12442Orientation.signs (fun _ => false) box12442_1_gram10_right = true :=
  Tree.checkToFrom_split_eq box12442_1_gram12_run box12442_1_gram12_left_eq box12442_1_gram12_right_eq box12442_1_gram13_checked box12442_1_gram14_checked

def box12442_1_gram10 : Tree 12 := .split 1 0xa964 5 6 (62142239410324) box12442_1_gram11 box12442_1_gram12
private theorem box12442_1_gram10_checked : box12442_1_gram10.checkToFrom row12442Orientation.signs (fun _ => false) box12442_1_gram9_left = true :=
  Tree.checkToFrom_split_eq box12442_1_gram10_run box12442_1_gram10_left_eq box12442_1_gram10_right_eq box12442_1_gram11_checked box12442_1_gram12_checked

private def box12442_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_1_gram9_right.bind (run row12442Orientation.signs 9 0x3241432064a942b6a96464a9b9a461a4a964))).map Grid.toRows)
private def box12442_1_gram17_run0 : Option (Grid 12) := box12442_1_gram17_run0Rows.map Grid.ofRows
private theorem box12442_1_gram17_run0_eq : (box12442_1_gram9_right.bind (run row12442Orientation.signs 9 0x3241432064a942b6a96464a9b9a461a4a964)) = box12442_1_gram17_run0 := by decide +kernel

private theorem box12442_1_gram17_run : box12442_1_gram9_right.bind (run row12442Orientation.signs 9 0x3241432064a942b6a96464a9b9a461a4a964) = box12442_1_gram17_run0 :=
  box12442_1_gram17_run0_eq

private def box12442_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_1_gram17_run0 0 0 5 6 (62142239410324) false).map Grid.toRows)
private def box12442_1_gram17_left : Option (Grid 12) := box12442_1_gram17_leftRows.map Grid.ofRows
private theorem box12442_1_gram17_left_eq : splitChild? row12442Orientation.signs box12442_1_gram17_run0 0 0 5 6 (62142239410324) false = box12442_1_gram17_left := by decide +kernel

private def box12442_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_1_gram17_run0 0 0 5 6 (62142239410324) true).map Grid.toRows)
private def box12442_1_gram17_right : Option (Grid 12) := box12442_1_gram17_rightRows.map Grid.ofRows
private theorem box12442_1_gram17_right_eq : splitChild? row12442Orientation.signs box12442_1_gram17_run0 0 0 5 6 (62142239410324) true = box12442_1_gram17_right := by decide +kernel

private def box12442_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_1_gram17_left.bind (run row12442Orientation.signs 7 0x3120215451a742b6a596b265a564))).map Grid.toRows)
private def box12442_1_gram18_run0 : Option (Grid 12) := box12442_1_gram18_run0Rows.map Grid.ofRows
private theorem box12442_1_gram18_run0_eq : (box12442_1_gram17_left.bind (run row12442Orientation.signs 7 0x3120215451a742b6a596b265a564)) = box12442_1_gram18_run0 := by decide +kernel

private theorem box12442_1_gram18_run : box12442_1_gram17_left.bind (run row12442Orientation.signs 7 0x3120215451a742b6a596b265a564) = box12442_1_gram18_run0 :=
  box12442_1_gram18_run0_eq

def box12442_1_gram18 : Tree 12 := .close 7 0x3120215451a742b6a596b265a564
private theorem box12442_1_gram18_checked : box12442_1_gram18.checkToFrom row12442Orientation.signs (fun _ => false) box12442_1_gram17_left = true :=
  Tree.checkToFrom_close_eq box12442_1_gram18_run (by decide +kernel)

private def box12442_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_1_gram17_right.bind (run row12442Orientation.signs 32 0x61522130321051a7219595a4a56491645164915261522130321064a951a792b6b964a964a564516421546152213064a951a7a596426551a4a964a564956432412130))).map Grid.toRows)
private def box12442_1_gram19_run0 : Option (Grid 12) := box12442_1_gram19_run0Rows.map Grid.ofRows
private theorem box12442_1_gram19_run0_eq : (box12442_1_gram17_right.bind (run row12442Orientation.signs 32 0x61522130321051a7219595a4a56491645164915261522130321064a951a792b6b964a964a564516421546152213064a951a7a596426551a4a964a564956432412130)) = box12442_1_gram19_run0 := by decide +kernel

private def box12442_1_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_1_gram19_run0.bind (run row12442Orientation.signs 1 0x6152))).map Grid.toRows)
private def box12442_1_gram19_run32 : Option (Grid 12) := box12442_1_gram19_run32Rows.map Grid.ofRows
private theorem box12442_1_gram19_run32_eq : (box12442_1_gram19_run0.bind (run row12442Orientation.signs 1 0x6152)) = box12442_1_gram19_run32 := by decide +kernel

private theorem box12442_1_gram19_run : box12442_1_gram17_right.bind (run row12442Orientation.signs 33 0x61522130321051a7219595a4a56491645164915261522130321064a951a792b6b964a964a564516421546152213064a951a7a596426551a4a964a564956432412130) = box12442_1_gram19_run32 :=
  run_from_eq row12442Orientation.signs 32 1 0x61522130321051a7219595a4a56491645164915261522130321064a951a792b6b964a964a564516421546152213064a951a7a596426551a4a964a564956432412130 box12442_1_gram19_run0_eq (box12442_1_gram19_run32_eq)

def box12442_1_gram19 : Tree 12 := .close 33 0x61522130321051a7219595a4a56491645164915261522130321064a951a792b6b964a964a564516421546152213064a951a7a596426551a4a964a564956432412130
private theorem box12442_1_gram19_checked : box12442_1_gram19.checkToFrom row12442Orientation.signs (fun _ => false) box12442_1_gram17_right = true :=
  Tree.checkToFrom_close_eq box12442_1_gram19_run (by decide +kernel)

def box12442_1_gram17 : Tree 12 := .split 9 0x3241432064a942b6a96464a9b9a461a4a964 5 6 (62142239410324) box12442_1_gram18 box12442_1_gram19
private theorem box12442_1_gram17_checked : box12442_1_gram17.checkToFrom row12442Orientation.signs (fun _ => false) box12442_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box12442_1_gram17_run box12442_1_gram17_left_eq box12442_1_gram17_right_eq box12442_1_gram18_checked box12442_1_gram19_checked

def box12442_1_gram9 : Tree 12 := .split 1 0xb265 4 6 (-62142239410325) box12442_1_gram10 box12442_1_gram17
private theorem box12442_1_gram9_checked : box12442_1_gram9.checkToFrom row12442Orientation.signs (fun _ => false) box12442_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box12442_1_gram9_run box12442_1_gram9_left_eq box12442_1_gram9_right_eq box12442_1_gram10_checked box12442_1_gram17_checked

private def box12442_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_1_gram8_right.bind (run row12442Orientation.signs 3 0xa57151a4a5b6))).map Grid.toRows)
private def box12442_1_gram20_run0 : Option (Grid 12) := box12442_1_gram20_run0Rows.map Grid.ofRows
private theorem box12442_1_gram20_run0_eq : (box12442_1_gram8_right.bind (run row12442Orientation.signs 3 0xa57151a4a5b6)) = box12442_1_gram20_run0 := by decide +kernel

private theorem box12442_1_gram20_run : box12442_1_gram8_right.bind (run row12442Orientation.signs 3 0xa57151a4a5b6) = box12442_1_gram20_run0 :=
  box12442_1_gram20_run0_eq

private def box12442_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_1_gram20_run0 0 0 4 6 (-62142239410325) false).map Grid.toRows)
private def box12442_1_gram20_left : Option (Grid 12) := box12442_1_gram20_leftRows.map Grid.ofRows
private theorem box12442_1_gram20_left_eq : splitChild? row12442Orientation.signs box12442_1_gram20_run0 0 0 4 6 (-62142239410325) false = box12442_1_gram20_left := by decide +kernel

private def box12442_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_1_gram20_run0 0 0 4 6 (-62142239410325) true).map Grid.toRows)
private def box12442_1_gram20_right : Option (Grid 12) := box12442_1_gram20_rightRows.map Grid.ofRows
private theorem box12442_1_gram20_right_eq : splitChild? row12442Orientation.signs box12442_1_gram20_run0 0 0 4 6 (-62142239410325) true = box12442_1_gram20_right := by decide +kernel

private def box12442_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_1_gram20_left.bind (run row12442Orientation.signs 28 0x76517621652121303210517621765162615276a121303210659751767695619491726152213032106597219797a451a797657465a964a564))).map Grid.toRows)
private def box12442_1_gram21_run0 : Option (Grid 12) := box12442_1_gram21_run0Rows.map Grid.ofRows
private theorem box12442_1_gram21_run0_eq : (box12442_1_gram20_left.bind (run row12442Orientation.signs 28 0x76517621652121303210517621765162615276a121303210659751767695619491726152213032106597219797a451a797657465a964a564)) = box12442_1_gram21_run0 := by decide +kernel

private theorem box12442_1_gram21_run : box12442_1_gram20_left.bind (run row12442Orientation.signs 28 0x76517621652121303210517621765162615276a121303210659751767695619491726152213032106597219797a451a797657465a964a564) = box12442_1_gram21_run0 :=
  box12442_1_gram21_run0_eq

def box12442_1_gram21 : Tree 12 := .close 28 0x76517621652121303210517621765162615276a121303210659751767695619491726152213032106597219797a451a797657465a964a564
private theorem box12442_1_gram21_checked : box12442_1_gram21.checkToFrom row12442Orientation.signs (fun _ => false) box12442_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box12442_1_gram21_run (by decide +kernel)

private def box12442_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_1_gram20_right.bind (run row12442Orientation.signs 21 0x61755162615276212130321065a951a72176a964a56476546152a57165a964a951a761a451a4a964a564))).map Grid.toRows)
private def box12442_1_gram22_run0 : Option (Grid 12) := box12442_1_gram22_run0Rows.map Grid.ofRows
private theorem box12442_1_gram22_run0_eq : (box12442_1_gram20_right.bind (run row12442Orientation.signs 21 0x61755162615276212130321065a951a72176a964a56476546152a57165a964a951a761a451a4a964a564)) = box12442_1_gram22_run0 := by decide +kernel

private theorem box12442_1_gram22_run : box12442_1_gram20_right.bind (run row12442Orientation.signs 21 0x61755162615276212130321065a951a72176a964a56476546152a57165a964a951a761a451a4a964a564) = box12442_1_gram22_run0 :=
  box12442_1_gram22_run0_eq

def box12442_1_gram22 : Tree 12 := .close 21 0x61755162615276212130321065a951a72176a964a56476546152a57165a964a951a761a451a4a964a564
private theorem box12442_1_gram22_checked : box12442_1_gram22.checkToFrom row12442Orientation.signs (fun _ => false) box12442_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box12442_1_gram22_run (by decide +kernel)

def box12442_1_gram20 : Tree 12 := .split 3 0xa57151a4a5b6 4 6 (-62142239410325) box12442_1_gram21 box12442_1_gram22
private theorem box12442_1_gram20_checked : box12442_1_gram20.checkToFrom row12442Orientation.signs (fun _ => false) box12442_1_gram8_right = true :=
  Tree.checkToFrom_split_eq box12442_1_gram20_run box12442_1_gram20_left_eq box12442_1_gram20_right_eq box12442_1_gram21_checked box12442_1_gram22_checked

def box12442_1_gram8 : Tree 12 := .split 0 0x0 5 6 (109603744591009) box12442_1_gram9 box12442_1_gram20
private theorem box12442_1_gram8_checked : box12442_1_gram8.checkToFrom row12442Orientation.signs (fun _ => false) box12442_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box12442_1_gram8_run box12442_1_gram8_left_eq box12442_1_gram8_right_eq box12442_1_gram9_checked box12442_1_gram20_checked

def box12442_1_gram0 : Tree 12 := .split 5 0x4031213043bab1a43270 4 6 (-109603744591010) box12442_1_gram1 box12442_1_gram8
private theorem box12442_1_gram0_checked : box12442_1_gram0.checkToFrom row12442Orientation.signs (fun _ => false) box12442_1_start = true :=
  Tree.checkToFrom_split_eq box12442_1_gram0_run box12442_1_gram0_left_eq box12442_1_gram0_right_eq box12442_1_gram1_checked box12442_1_gram8_checked

def box12442_1 : CoherenceTree 12 := .box box12442_1_gram0

theorem box12442_1_checked : box12442_1.withAngles row12442Pattern row12442Orientation.signs row12442Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12442Pattern) (s := row12442Orientation.signs) (cuts := row12442Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box12442_1_gram0)
    box12442_1_start_eq box12442_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
