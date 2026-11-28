module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12442 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12442_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12442Pattern row12442Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box12442_3_start : Option (Grid 12) := box12442_3_startRows.map Grid.ofRows
private theorem box12442_3_start_eq : (some (angleStart row12442Pattern row12442Cuts (204896190859312, 205265626766245))) = box12442_3_start := by decide +kernel

private def box12442_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_3_start.bind (run row12442Orientation.signs 4 0x2130b1a442533270))).map Grid.toRows)
private def box12442_3_gram0_run0 : Option (Grid 12) := box12442_3_gram0_run0Rows.map Grid.ofRows
private theorem box12442_3_gram0_run0_eq : (box12442_3_start.bind (run row12442Orientation.signs 4 0x2130b1a442533270)) = box12442_3_gram0_run0 := by decide +kernel

private theorem box12442_3_gram0_run : box12442_3_start.bind (run row12442Orientation.signs 4 0x2130b1a442533270) = box12442_3_gram0_run0 :=
  box12442_3_gram0_run0_eq

private def box12442_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_3_gram0_run0 0 0 4 6 (-111046945961444) false).map Grid.toRows)
private def box12442_3_gram0_left : Option (Grid 12) := box12442_3_gram0_leftRows.map Grid.ofRows
private theorem box12442_3_gram0_left_eq : splitChild? row12442Orientation.signs box12442_3_gram0_run0 0 0 4 6 (-111046945961444) false = box12442_3_gram0_left := by decide +kernel

private def box12442_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_3_gram0_run0 0 0 4 6 (-111046945961444) true).map Grid.toRows)
private def box12442_3_gram0_right : Option (Grid 12) := box12442_3_gram0_rightRows.map Grid.ofRows
private theorem box12442_3_gram0_right_eq : splitChild? row12442Orientation.signs box12442_3_gram0_run0 0 0 4 6 (-111046945961444) true = box12442_3_gram0_right := by decide +kernel

private def box12442_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_3_gram0_left.bind (run row12442Orientation.signs 2 0x6594b264))).map Grid.toRows)
private def box12442_3_gram1_run0 : Option (Grid 12) := box12442_3_gram1_run0Rows.map Grid.ofRows
private theorem box12442_3_gram1_run0_eq : (box12442_3_gram0_left.bind (run row12442Orientation.signs 2 0x6594b264)) = box12442_3_gram1_run0 := by decide +kernel

private theorem box12442_3_gram1_run : box12442_3_gram0_left.bind (run row12442Orientation.signs 2 0x6594b264) = box12442_3_gram1_run0 :=
  box12442_3_gram1_run0_eq

private def box12442_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_3_gram1_run0 0 0 5 6 (81895707081688) false).map Grid.toRows)
private def box12442_3_gram1_left : Option (Grid 12) := box12442_3_gram1_leftRows.map Grid.ofRows
private theorem box12442_3_gram1_left_eq : splitChild? row12442Orientation.signs box12442_3_gram1_run0 0 0 5 6 (81895707081688) false = box12442_3_gram1_left := by decide +kernel

private def box12442_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_3_gram1_run0 0 0 5 6 (81895707081688) true).map Grid.toRows)
private def box12442_3_gram1_right : Option (Grid 12) := box12442_3_gram1_rightRows.map Grid.ofRows
private theorem box12442_3_gram1_right_eq : splitChild? row12442Orientation.signs box12442_3_gram1_run0 0 0 5 6 (81895707081688) true = box12442_3_gram1_right := by decide +kernel

private def box12442_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_3_gram1_left.bind (run row12442Orientation.signs 2 0x97657465))).map Grid.toRows)
private def box12442_3_gram2_run0 : Option (Grid 12) := box12442_3_gram2_run0Rows.map Grid.ofRows
private theorem box12442_3_gram2_run0_eq : (box12442_3_gram1_left.bind (run row12442Orientation.signs 2 0x97657465)) = box12442_3_gram2_run0 := by decide +kernel

private theorem box12442_3_gram2_run : box12442_3_gram1_left.bind (run row12442Orientation.signs 2 0x97657465) = box12442_3_gram2_run0 :=
  box12442_3_gram2_run0_eq

private def box12442_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_3_gram2_run0 0 0 4 6 (-158156286363845) false).map Grid.toRows)
private def box12442_3_gram2_left : Option (Grid 12) := box12442_3_gram2_leftRows.map Grid.ofRows
private theorem box12442_3_gram2_left_eq : splitChild? row12442Orientation.signs box12442_3_gram2_run0 0 0 4 6 (-158156286363845) false = box12442_3_gram2_left := by decide +kernel

private def box12442_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_3_gram2_run0 0 0 4 6 (-158156286363845) true).map Grid.toRows)
private def box12442_3_gram2_right : Option (Grid 12) := box12442_3_gram2_rightRows.map Grid.ofRows
private theorem box12442_3_gram2_right_eq : splitChild? row12442Orientation.signs box12442_3_gram2_run0 0 0 4 6 (-158156286363845) true = box12442_3_gram2_right := by decide +kernel

private def box12442_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_3_gram2_left.bind (run row12442Orientation.signs 1 0xb264))).map Grid.toRows)
private def box12442_3_gram3_run0 : Option (Grid 12) := box12442_3_gram3_run0Rows.map Grid.ofRows
private theorem box12442_3_gram3_run0_eq : (box12442_3_gram2_left.bind (run row12442Orientation.signs 1 0xb264)) = box12442_3_gram3_run0 := by decide +kernel

private theorem box12442_3_gram3_run : box12442_3_gram2_left.bind (run row12442Orientation.signs 1 0xb264) = box12442_3_gram3_run0 :=
  box12442_3_gram3_run0_eq

def box12442_3_gram3 : Tree 12 := .close 1 0xb264
private theorem box12442_3_gram3_checked : box12442_3_gram3.checkToFrom row12442Orientation.signs (fun _ => false) box12442_3_gram2_left = true :=
  Tree.checkToFrom_close_eq box12442_3_gram3_run (by decide +kernel)

private def box12442_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_3_gram2_right.bind (run row12442Orientation.signs 5 0xb1646194917297a4a964))).map Grid.toRows)
private def box12442_3_gram4_run0 : Option (Grid 12) := box12442_3_gram4_run0Rows.map Grid.ofRows
private theorem box12442_3_gram4_run0_eq : (box12442_3_gram2_right.bind (run row12442Orientation.signs 5 0xb1646194917297a4a964)) = box12442_3_gram4_run0 := by decide +kernel

private theorem box12442_3_gram4_run : box12442_3_gram2_right.bind (run row12442Orientation.signs 5 0xb1646194917297a4a964) = box12442_3_gram4_run0 :=
  box12442_3_gram4_run0_eq

private def box12442_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_3_gram4_run0 0 0 5 6 (49361986119165) false).map Grid.toRows)
private def box12442_3_gram4_left : Option (Grid 12) := box12442_3_gram4_leftRows.map Grid.ofRows
private theorem box12442_3_gram4_left_eq : splitChild? row12442Orientation.signs box12442_3_gram4_run0 0 0 5 6 (49361986119165) false = box12442_3_gram4_left := by decide +kernel

private def box12442_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_3_gram4_run0 0 0 5 6 (49361986119165) true).map Grid.toRows)
private def box12442_3_gram4_right : Option (Grid 12) := box12442_3_gram4_rightRows.map Grid.ofRows
private theorem box12442_3_gram4_right_eq : splitChild? row12442Orientation.signs box12442_3_gram4_run0 0 0 5 6 (49361986119165) true = box12442_3_gram4_right := by decide +kernel

private def box12442_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_3_gram4_left.bind (run row12442Orientation.signs 1 0xb652))).map Grid.toRows)
private def box12442_3_gram5_run0 : Option (Grid 12) := box12442_3_gram5_run0Rows.map Grid.ofRows
private theorem box12442_3_gram5_run0_eq : (box12442_3_gram4_left.bind (run row12442Orientation.signs 1 0xb652)) = box12442_3_gram5_run0 := by decide +kernel

private theorem box12442_3_gram5_run : box12442_3_gram4_left.bind (run row12442Orientation.signs 1 0xb652) = box12442_3_gram5_run0 :=
  box12442_3_gram5_run0_eq

def box12442_3_gram5 : Tree 12 := .close 1 0xb652
private theorem box12442_3_gram5_checked : box12442_3_gram5.checkToFrom row12442Orientation.signs (fun _ => false) box12442_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box12442_3_gram5_run (by decide +kernel)

private def box12442_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_3_gram4_right.bind (run row12442Orientation.signs 32 0x91b4b1a4a194a96491646493b983b9a293a2b1a2a392a972a37263726172b342973276a1a271a2619321432121303210b39821b661b463944293b9a2b1a29342a271a26143212130321093b821766172b152b34276a1617276a14293617276a12130321093b86172b34276a14321617276a121303210615221303210517221303210213032102197a27697a4b952437197657465b26542655164))).map Grid.toRows)
private def box12442_3_gram6_run0 : Option (Grid 12) := box12442_3_gram6_run0Rows.map Grid.ofRows
private theorem box12442_3_gram6_run0_eq : (box12442_3_gram4_right.bind (run row12442Orientation.signs 32 0x91b4b1a4a194a96491646493b983b9a293a2b1a2a392a972a37263726172b342973276a1a271a2619321432121303210b39821b661b463944293b9a2b1a29342a271a26143212130321093b821766172b152b34276a1617276a14293617276a12130321093b86172b34276a14321617276a121303210615221303210517221303210213032102197a27697a4b952437197657465b26542655164)) = box12442_3_gram6_run0 := by decide +kernel

private def box12442_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_3_gram6_run0.bind (run row12442Orientation.signs 32 0x91b4b1a4a194a96491646493b983b9a293a2b1a2a392a972a37263726172b342973276a1a271a2619321432121303210b39821b661b463944293b9a2b1a29342a271a26143212130321093b821766172b152b34276a1617276a1))).map Grid.toRows)
private def box12442_3_gram6_run32 : Option (Grid 12) := box12442_3_gram6_run32Rows.map Grid.ofRows
private theorem box12442_3_gram6_run32_eq : (box12442_3_gram6_run0.bind (run row12442Orientation.signs 32 0x91b4b1a4a194a96491646493b983b9a293a2b1a2a392a972a37263726172b342973276a1a271a2619321432121303210b39821b661b463944293b9a2b1a29342a271a26143212130321093b821766172b152b34276a1617276a1)) = box12442_3_gram6_run32 := by decide +kernel

private def box12442_3_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_3_gram6_run32.bind (run row12442Orientation.signs 13 0x91b4b1a4a194a96491646493b983b9a293a2b1a2a392a972a372))).map Grid.toRows)
private def box12442_3_gram6_run64 : Option (Grid 12) := box12442_3_gram6_run64Rows.map Grid.ofRows
private theorem box12442_3_gram6_run64_eq : (box12442_3_gram6_run32.bind (run row12442Orientation.signs 13 0x91b4b1a4a194a96491646493b983b9a293a2b1a2a392a972a372)) = box12442_3_gram6_run64 := by decide +kernel

private theorem box12442_3_gram6_run : box12442_3_gram4_right.bind (run row12442Orientation.signs 77 0x91b4b1a4a194a96491646493b983b9a293a2b1a2a392a972a37263726172b342973276a1a271a2619321432121303210b39821b661b463944293b9a2b1a29342a271a26143212130321093b821766172b152b34276a1617276a14293617276a12130321093b86172b34276a14321617276a121303210615221303210517221303210213032102197a27697a4b952437197657465b26542655164) = box12442_3_gram6_run64 :=
  run_from_eq row12442Orientation.signs 32 45 0x91b4b1a4a194a96491646493b983b9a293a2b1a2a392a972a37263726172b342973276a1a271a2619321432121303210b39821b661b463944293b9a2b1a29342a271a26143212130321093b821766172b152b34276a1617276a14293617276a12130321093b86172b34276a14321617276a121303210615221303210517221303210213032102197a27697a4b952437197657465b26542655164 box12442_3_gram6_run0_eq (run_from_eq row12442Orientation.signs 32 13 0x91b4b1a4a194a96491646493b983b9a293a2b1a2a392a972a37263726172b342973276a1a271a2619321432121303210b39821b661b463944293b9a2b1a29342a271a26143212130321093b821766172b152b34276a1617276a1 box12442_3_gram6_run32_eq (box12442_3_gram6_run64_eq))

def box12442_3_gram6 : Tree 12 := .close 77 0x91b4b1a4a194a96491646493b983b9a293a2b1a2a392a972a37263726172b342973276a1a271a2619321432121303210b39821b661b463944293b9a2b1a29342a271a26143212130321093b821766172b152b34276a1617276a14293617276a12130321093b86172b34276a14321617276a121303210615221303210517221303210213032102197a27697a4b952437197657465b26542655164
private theorem box12442_3_gram6_checked : box12442_3_gram6.checkToFrom row12442Orientation.signs (fun _ => false) box12442_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box12442_3_gram6_run (by decide +kernel)

def box12442_3_gram4 : Tree 12 := .split 5 0xb1646194917297a4a964 5 6 (49361986119165) box12442_3_gram5 box12442_3_gram6
private theorem box12442_3_gram4_checked : box12442_3_gram4.checkToFrom row12442Orientation.signs (fun _ => false) box12442_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box12442_3_gram4_run box12442_3_gram4_left_eq box12442_3_gram4_right_eq box12442_3_gram5_checked box12442_3_gram6_checked

def box12442_3_gram2 : Tree 12 := .split 2 0x97657465 4 6 (-158156286363845) box12442_3_gram3 box12442_3_gram4
private theorem box12442_3_gram2_checked : box12442_3_gram2.checkToFrom row12442Orientation.signs (fun _ => false) box12442_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box12442_3_gram2_run box12442_3_gram2_left_eq box12442_3_gram2_right_eq box12442_3_gram3_checked box12442_3_gram4_checked

private def box12442_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_3_gram1_right.bind (run row12442Orientation.signs 32 0x21544293516293212130321093b821b691a66194b1a2b1526152b3422130321051762176b9756475615276a165419721432121303210a27651762176615276a1213032105176615276a121303210219797a421303210a9656152a5712130219797a451643240a96561949172a571403151a7b7a497a451a4a56464954375a96574654265))).map Grid.toRows)
private def box12442_3_gram7_run0 : Option (Grid 12) := box12442_3_gram7_run0Rows.map Grid.ofRows
private theorem box12442_3_gram7_run0_eq : (box12442_3_gram1_right.bind (run row12442Orientation.signs 32 0x21544293516293212130321093b821b691a66194b1a2b1526152b3422130321051762176b9756475615276a165419721432121303210a27651762176615276a1213032105176615276a121303210219797a421303210a9656152a5712130219797a451643240a96561949172a571403151a7b7a497a451a4a56464954375a96574654265)) = box12442_3_gram7_run0 := by decide +kernel

private def box12442_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_3_gram7_run0.bind (run row12442Orientation.signs 32 0x21544293516293212130321093b821b691a66194b1a2b1526152b3422130321051762176b9756475615276a165419721432121303210a27651762176615276a121303210))).map Grid.toRows)
private def box12442_3_gram7_run32 : Option (Grid 12) := box12442_3_gram7_run32Rows.map Grid.ofRows
private theorem box12442_3_gram7_run32_eq : (box12442_3_gram7_run0.bind (run row12442Orientation.signs 32 0x21544293516293212130321093b821b691a66194b1a2b1526152b3422130321051762176b9756475615276a165419721432121303210a27651762176615276a121303210)) = box12442_3_gram7_run32 := by decide +kernel

private def box12442_3_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_3_gram7_run32.bind (run row12442Orientation.signs 2 0x21544293))).map Grid.toRows)
private def box12442_3_gram7_run64 : Option (Grid 12) := box12442_3_gram7_run64Rows.map Grid.ofRows
private theorem box12442_3_gram7_run64_eq : (box12442_3_gram7_run32.bind (run row12442Orientation.signs 2 0x21544293)) = box12442_3_gram7_run64 := by decide +kernel

private theorem box12442_3_gram7_run : box12442_3_gram1_right.bind (run row12442Orientation.signs 66 0x21544293516293212130321093b821b691a66194b1a2b1526152b3422130321051762176b9756475615276a165419721432121303210a27651762176615276a1213032105176615276a121303210219797a421303210a9656152a5712130219797a451643240a96561949172a571403151a7b7a497a451a4a56464954375a96574654265) = box12442_3_gram7_run64 :=
  run_from_eq row12442Orientation.signs 32 34 0x21544293516293212130321093b821b691a66194b1a2b1526152b3422130321051762176b9756475615276a165419721432121303210a27651762176615276a1213032105176615276a121303210219797a421303210a9656152a5712130219797a451643240a96561949172a571403151a7b7a497a451a4a56464954375a96574654265 box12442_3_gram7_run0_eq (run_from_eq row12442Orientation.signs 32 2 0x21544293516293212130321093b821b691a66194b1a2b1526152b3422130321051762176b9756475615276a165419721432121303210a27651762176615276a121303210 box12442_3_gram7_run32_eq (box12442_3_gram7_run64_eq))

def box12442_3_gram7 : Tree 12 := .close 66 0x21544293516293212130321093b821b691a66194b1a2b1526152b3422130321051762176b9756475615276a165419721432121303210a27651762176615276a1213032105176615276a121303210219797a421303210a9656152a5712130219797a451643240a96561949172a571403151a7b7a497a451a4a56464954375a96574654265
private theorem box12442_3_gram7_checked : box12442_3_gram7.checkToFrom row12442Orientation.signs (fun _ => false) box12442_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box12442_3_gram7_run (by decide +kernel)

def box12442_3_gram1 : Tree 12 := .split 2 0x6594b264 5 6 (81895707081688) box12442_3_gram2 box12442_3_gram7
private theorem box12442_3_gram1_checked : box12442_3_gram1.checkToFrom row12442Orientation.signs (fun _ => false) box12442_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box12442_3_gram1_run box12442_3_gram1_left_eq box12442_3_gram1_right_eq box12442_3_gram2_checked box12442_3_gram7_checked

private theorem box12442_3_gram8_run : box12442_3_gram0_right.bind (run row12442Orientation.signs 0 0x0) = box12442_3_gram0_right :=
  run_from_zero row12442Orientation.signs 0 box12442_3_gram0_right

private def box12442_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_3_gram0_right 0 0 5 6 (111046945961443) false).map Grid.toRows)
private def box12442_3_gram8_left : Option (Grid 12) := box12442_3_gram8_leftRows.map Grid.ofRows
private theorem box12442_3_gram8_left_eq : splitChild? row12442Orientation.signs box12442_3_gram0_right 0 0 5 6 (111046945961443) false = box12442_3_gram8_left := by decide +kernel

private def box12442_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_3_gram0_right 0 0 5 6 (111046945961443) true).map Grid.toRows)
private def box12442_3_gram8_right : Option (Grid 12) := box12442_3_gram8_rightRows.map Grid.ofRows
private theorem box12442_3_gram8_right_eq : splitChild? row12442Orientation.signs box12442_3_gram0_right 0 0 5 6 (111046945961443) true = box12442_3_gram8_right := by decide +kernel

private theorem box12442_3_gram9_run : box12442_3_gram8_left.bind (run row12442Orientation.signs 0 0x0) = box12442_3_gram8_left :=
  run_from_zero row12442Orientation.signs 0 box12442_3_gram8_left

private def box12442_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_3_gram8_left 0 0 4 6 (-63937605559043) false).map Grid.toRows)
private def box12442_3_gram9_left : Option (Grid 12) := box12442_3_gram9_leftRows.map Grid.ofRows
private theorem box12442_3_gram9_left_eq : splitChild? row12442Orientation.signs box12442_3_gram8_left 0 0 4 6 (-63937605559043) false = box12442_3_gram9_left := by decide +kernel

private def box12442_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_3_gram8_left 0 0 4 6 (-63937605559043) true).map Grid.toRows)
private def box12442_3_gram9_right : Option (Grid 12) := box12442_3_gram9_rightRows.map Grid.ofRows
private theorem box12442_3_gram9_right_eq : splitChild? row12442Orientation.signs box12442_3_gram8_left 0 0 4 6 (-63937605559043) true = box12442_3_gram9_right := by decide +kernel

private def box12442_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_3_gram9_left.bind (run row12442Orientation.signs 1 0xa964))).map Grid.toRows)
private def box12442_3_gram10_run0 : Option (Grid 12) := box12442_3_gram10_run0Rows.map Grid.ofRows
private theorem box12442_3_gram10_run0_eq : (box12442_3_gram9_left.bind (run row12442Orientation.signs 1 0xa964)) = box12442_3_gram10_run0 := by decide +kernel

private theorem box12442_3_gram10_run : box12442_3_gram9_left.bind (run row12442Orientation.signs 1 0xa964) = box12442_3_gram10_run0 :=
  box12442_3_gram10_run0_eq

private def box12442_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_3_gram10_run0 0 0 5 6 (63937605559042) false).map Grid.toRows)
private def box12442_3_gram10_left : Option (Grid 12) := box12442_3_gram10_leftRows.map Grid.ofRows
private theorem box12442_3_gram10_left_eq : splitChild? row12442Orientation.signs box12442_3_gram10_run0 0 0 5 6 (63937605559042) false = box12442_3_gram10_left := by decide +kernel

private def box12442_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_3_gram10_run0 0 0 5 6 (63937605559042) true).map Grid.toRows)
private def box12442_3_gram10_right : Option (Grid 12) := box12442_3_gram10_rightRows.map Grid.ofRows
private theorem box12442_3_gram10_right_eq : splitChild? row12442Orientation.signs box12442_3_gram10_run0 0 0 5 6 (63937605559042) true = box12442_3_gram10_right := by decide +kernel

private def box12442_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_3_gram10_left.bind (run row12442Orientation.signs 32 0x90b892b6b965976595a4908365b29172b0626052504276a13241903140312130432093b8b39892b6a596b965b265426597a495a465b291726152514232414031b34021304320b265426565b2b062605250423241403121304320a596b4657465b265426597a495a465b232414031213043203241403121304320324140314320b265426565b2403142b6a596b465b265619465b2917243717465b26597a465b251a77465b26595a4a56465b2b26565b2b952a596b265))).map Grid.toRows)
private def box12442_3_gram11_run0 : Option (Grid 12) := box12442_3_gram11_run0Rows.map Grid.ofRows
private theorem box12442_3_gram11_run0_eq : (box12442_3_gram10_left.bind (run row12442Orientation.signs 32 0x90b892b6b965976595a4908365b29172b0626052504276a13241903140312130432093b8b39892b6a596b965b265426597a495a465b291726152514232414031b34021304320b265426565b2b062605250423241403121304320a596b4657465b265426597a495a465b232414031213043203241403121304320324140314320b265426565b2403142b6a596b465b265619465b2917243717465b26597a465b251a77465b26595a4a56465b2b26565b2b952a596b265)) = box12442_3_gram11_run0 := by decide +kernel

private def box12442_3_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_3_gram11_run0.bind (run row12442Orientation.signs 32 0x90b892b6b965976595a4908365b29172b0626052504276a13241903140312130432093b8b39892b6a596b965b265426597a495a465b291726152514232414031b34021304320b265426565b2b062605250423241403121304320a596b4657465b265426597a495a465b2324140312130432032414031))).map Grid.toRows)
private def box12442_3_gram11_run32 : Option (Grid 12) := box12442_3_gram11_run32Rows.map Grid.ofRows
private theorem box12442_3_gram11_run32_eq : (box12442_3_gram11_run0.bind (run row12442Orientation.signs 32 0x90b892b6b965976595a4908365b29172b0626052504276a13241903140312130432093b8b39892b6a596b965b265426597a495a465b291726152514232414031b34021304320b265426565b2b062605250423241403121304320a596b4657465b265426597a495a465b2324140312130432032414031)) = box12442_3_gram11_run32 := by decide +kernel

private def box12442_3_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_3_gram11_run32.bind (run row12442Orientation.signs 27 0x90b892b6b965976595a4908365b29172b0626052504276a13241903140312130432093b8b39892b6a596b965b265426597a495a465b2))).map Grid.toRows)
private def box12442_3_gram11_run64 : Option (Grid 12) := box12442_3_gram11_run64Rows.map Grid.ofRows
private theorem box12442_3_gram11_run64_eq : (box12442_3_gram11_run32.bind (run row12442Orientation.signs 27 0x90b892b6b965976595a4908365b29172b0626052504276a13241903140312130432093b8b39892b6a596b965b265426597a495a465b2)) = box12442_3_gram11_run64 := by decide +kernel

private theorem box12442_3_gram11_run : box12442_3_gram10_left.bind (run row12442Orientation.signs 91 0x90b892b6b965976595a4908365b29172b0626052504276a13241903140312130432093b8b39892b6a596b965b265426597a495a465b291726152514232414031b34021304320b265426565b2b062605250423241403121304320a596b4657465b265426597a495a465b232414031213043203241403121304320324140314320b265426565b2403142b6a596b465b265619465b2917243717465b26597a465b251a77465b26595a4a56465b2b26565b2b952a596b265) = box12442_3_gram11_run64 :=
  run_from_eq row12442Orientation.signs 32 59 0x90b892b6b965976595a4908365b29172b0626052504276a13241903140312130432093b8b39892b6a596b965b265426597a495a465b291726152514232414031b34021304320b265426565b2b062605250423241403121304320a596b4657465b265426597a495a465b232414031213043203241403121304320324140314320b265426565b2403142b6a596b465b265619465b2917243717465b26597a465b251a77465b26595a4a56465b2b26565b2b952a596b265 box12442_3_gram11_run0_eq (run_from_eq row12442Orientation.signs 32 27 0x90b892b6b965976595a4908365b29172b0626052504276a13241903140312130432093b8b39892b6a596b965b265426597a495a465b291726152514232414031b34021304320b265426565b2b062605250423241403121304320a596b4657465b265426597a495a465b2324140312130432032414031 box12442_3_gram11_run32_eq (box12442_3_gram11_run64_eq))

private def box12442_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_3_gram11_run64 0 0 4 6 (-87492275760244) false).map Grid.toRows)
private def box12442_3_gram11_left : Option (Grid 12) := box12442_3_gram11_leftRows.map Grid.ofRows
private theorem box12442_3_gram11_left_eq : splitChild? row12442Orientation.signs box12442_3_gram11_run64 0 0 4 6 (-87492275760244) false = box12442_3_gram11_left := by decide +kernel

private def box12442_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_3_gram11_run64 0 0 4 6 (-87492275760244) true).map Grid.toRows)
private def box12442_3_gram11_right : Option (Grid 12) := box12442_3_gram11_rightRows.map Grid.ofRows
private theorem box12442_3_gram11_right_eq : splitChild? row12442Orientation.signs box12442_3_gram11_run64 0 0 4 6 (-87492275760244) true = box12442_3_gram11_right := by decide +kernel

private def box12442_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_3_gram11_left.bind (run row12442Orientation.signs 9 0x973297a13291a97197219321219021309120))).map Grid.toRows)
private def box12442_3_gram12_run0 : Option (Grid 12) := box12442_3_gram12_run0Rows.map Grid.ofRows
private theorem box12442_3_gram12_run0_eq : (box12442_3_gram11_left.bind (run row12442Orientation.signs 9 0x973297a13291a97197219321219021309120)) = box12442_3_gram12_run0 := by decide +kernel

private theorem box12442_3_gram12_run : box12442_3_gram11_left.bind (run row12442Orientation.signs 9 0x973297a13291a97197219321219021309120) = box12442_3_gram12_run0 :=
  box12442_3_gram12_run0_eq

def box12442_3_gram12 : Tree 12 := .close 9 0x973297a13291a97197219321219021309120
private theorem box12442_3_gram12_checked : box12442_3_gram12.checkToFrom row12442Orientation.signs (fun _ => false) box12442_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box12442_3_gram12_run (by decide +kernel)

private def box12442_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_3_gram11_right.bind (run row12442Orientation.signs 9 0x973297a13291a97197219321219021309120))).map Grid.toRows)
private def box12442_3_gram13_run0 : Option (Grid 12) := box12442_3_gram13_run0Rows.map Grid.ofRows
private theorem box12442_3_gram13_run0_eq : (box12442_3_gram11_right.bind (run row12442Orientation.signs 9 0x973297a13291a97197219321219021309120)) = box12442_3_gram13_run0 := by decide +kernel

private theorem box12442_3_gram13_run : box12442_3_gram11_right.bind (run row12442Orientation.signs 9 0x973297a13291a97197219321219021309120) = box12442_3_gram13_run0 :=
  box12442_3_gram13_run0_eq

def box12442_3_gram13 : Tree 12 := .close 9 0x973297a13291a97197219321219021309120
private theorem box12442_3_gram13_checked : box12442_3_gram13.checkToFrom row12442Orientation.signs (fun _ => false) box12442_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box12442_3_gram13_run (by decide +kernel)

def box12442_3_gram11 : Tree 12 := .split 91 0x90b892b6b965976595a4908365b29172b0626052504276a13241903140312130432093b8b39892b6a596b965b265426597a495a465b291726152514232414031b34021304320b265426565b2b062605250423241403121304320a596b4657465b265426597a495a465b232414031213043203241403121304320324140314320b265426565b2403142b6a596b465b265619465b2917243717465b26597a465b251a77465b26595a4a56465b2b26565b2b952a596b265 4 6 (-87492275760244) box12442_3_gram12 box12442_3_gram13
private theorem box12442_3_gram11_checked : box12442_3_gram11.checkToFrom row12442Orientation.signs (fun _ => false) box12442_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box12442_3_gram11_run box12442_3_gram11_left_eq box12442_3_gram11_right_eq box12442_3_gram12_checked box12442_3_gram13_checked

private def box12442_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_3_gram10_right.bind (run row12442Orientation.signs 6 0x6194917297a497657465b265))).map Grid.toRows)
private def box12442_3_gram14_run0 : Option (Grid 12) := box12442_3_gram14_run0Rows.map Grid.ofRows
private theorem box12442_3_gram14_run0_eq : (box12442_3_gram10_right.bind (run row12442Orientation.signs 6 0x6194917297a497657465b265)) = box12442_3_gram14_run0 := by decide +kernel

private theorem box12442_3_gram14_run : box12442_3_gram10_right.bind (run row12442Orientation.signs 6 0x6194917297a497657465b265) = box12442_3_gram14_run0 :=
  box12442_3_gram14_run0_eq

private def box12442_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_3_gram14_run0 0 0 4 6 (-87492275760244) false).map Grid.toRows)
private def box12442_3_gram14_left : Option (Grid 12) := box12442_3_gram14_leftRows.map Grid.ofRows
private theorem box12442_3_gram14_left_eq : splitChild? row12442Orientation.signs box12442_3_gram14_run0 0 0 4 6 (-87492275760244) false = box12442_3_gram14_left := by decide +kernel

private def box12442_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_3_gram14_run0 0 0 4 6 (-87492275760244) true).map Grid.toRows)
private def box12442_3_gram14_right : Option (Grid 12) := box12442_3_gram14_rightRows.map Grid.ofRows
private theorem box12442_3_gram14_right_eq : splitChild? row12442Orientation.signs box12442_3_gram14_run0 0 0 4 6 (-87492275760244) true = box12442_3_gram14_right := by decide +kernel

private def box12442_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_3_gram14_left.bind (run row12442Orientation.signs 32 0x517271625162615276a12130321021b6b1a2b1526152a271a261213032102197ba96a27697a4a1946194b964b16451649172615251a77465b9a497a4a1946194a964a5645164))).map Grid.toRows)
private def box12442_3_gram15_run0 : Option (Grid 12) := box12442_3_gram15_run0Rows.map Grid.ofRows
private theorem box12442_3_gram15_run0_eq : (box12442_3_gram14_left.bind (run row12442Orientation.signs 32 0x517271625162615276a12130321021b6b1a2b1526152a271a261213032102197ba96a27697a4a1946194b964b16451649172615251a77465b9a497a4a1946194a964a5645164)) = box12442_3_gram15_run0 := by decide +kernel

private def box12442_3_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_3_gram15_run0.bind (run row12442Orientation.signs 3 0x517271625162))).map Grid.toRows)
private def box12442_3_gram15_run32 : Option (Grid 12) := box12442_3_gram15_run32Rows.map Grid.ofRows
private theorem box12442_3_gram15_run32_eq : (box12442_3_gram15_run0.bind (run row12442Orientation.signs 3 0x517271625162)) = box12442_3_gram15_run32 := by decide +kernel

private theorem box12442_3_gram15_run : box12442_3_gram14_left.bind (run row12442Orientation.signs 35 0x517271625162615276a12130321021b6b1a2b1526152a271a261213032102197ba96a27697a4a1946194b964b16451649172615251a77465b9a497a4a1946194a964a5645164) = box12442_3_gram15_run32 :=
  run_from_eq row12442Orientation.signs 32 3 0x517271625162615276a12130321021b6b1a2b1526152a271a261213032102197ba96a27697a4a1946194b964b16451649172615251a77465b9a497a4a1946194a964a5645164 box12442_3_gram15_run0_eq (box12442_3_gram15_run32_eq)

def box12442_3_gram15 : Tree 12 := .close 35 0x517271625162615276a12130321021b6b1a2b1526152a271a261213032102197ba96a27697a4a1946194b964b16451649172615251a77465b9a497a4a1946194a964a5645164
private theorem box12442_3_gram15_checked : box12442_3_gram15.checkToFrom row12442Orientation.signs (fun _ => false) box12442_3_gram14_left = true :=
  Tree.checkToFrom_close_eq box12442_3_gram15_run (by decide +kernel)

private def box12442_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_3_gram14_right.bind (run row12442Orientation.signs 4 0x51a7b9a4a964a564))).map Grid.toRows)
private def box12442_3_gram16_run0 : Option (Grid 12) := box12442_3_gram16_run0Rows.map Grid.ofRows
private theorem box12442_3_gram16_run0_eq : (box12442_3_gram14_right.bind (run row12442Orientation.signs 4 0x51a7b9a4a964a564)) = box12442_3_gram16_run0 := by decide +kernel

private theorem box12442_3_gram16_run : box12442_3_gram14_right.bind (run row12442Orientation.signs 4 0x51a7b9a4a964a564) = box12442_3_gram16_run0 :=
  box12442_3_gram16_run0_eq

private def box12442_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_3_gram16_run0 0 0 5 6 (87492275760242) false).map Grid.toRows)
private def box12442_3_gram16_left : Option (Grid 12) := box12442_3_gram16_leftRows.map Grid.ofRows
private theorem box12442_3_gram16_left_eq : splitChild? row12442Orientation.signs box12442_3_gram16_run0 0 0 5 6 (87492275760242) false = box12442_3_gram16_left := by decide +kernel

private def box12442_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_3_gram16_run0 0 0 5 6 (87492275760242) true).map Grid.toRows)
private def box12442_3_gram16_right : Option (Grid 12) := box12442_3_gram16_rightRows.map Grid.ofRows
private theorem box12442_3_gram16_right_eq : splitChild? row12442Orientation.signs box12442_3_gram16_run0 0 0 5 6 (87492275760242) true = box12442_3_gram16_right := by decide +kernel

private def box12442_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_3_gram16_left.bind (run row12442Orientation.signs 32 0xb398b983b3a293a2a372a271a26193212130321093b82165a194916451646152b34221304320321021765164615276a1213051646152324140312130516461523241213043205164615232414031213051646152324121306194516491723241213043206194a2549172324140314320b398b965426597a495a4a564403142b6a5967465b265))).map Grid.toRows)
private def box12442_3_gram17_run0 : Option (Grid 12) := box12442_3_gram17_run0Rows.map Grid.ofRows
private theorem box12442_3_gram17_run0_eq : (box12442_3_gram16_left.bind (run row12442Orientation.signs 32 0xb398b983b3a293a2a372a271a26193212130321093b82165a194916451646152b34221304320321021765164615276a1213051646152324140312130516461523241213043205164615232414031213051646152324121306194516491723241213043206194a2549172324140314320b398b965426597a495a4a564403142b6a5967465b265)) = box12442_3_gram17_run0 := by decide +kernel

private def box12442_3_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_3_gram17_run0.bind (run row12442Orientation.signs 32 0xb398b983b3a293a2a372a271a26193212130321093b82165a194916451646152b34221304320321021765164615276a121305164615232414031213051646152324121304320))).map Grid.toRows)
private def box12442_3_gram17_run32 : Option (Grid 12) := box12442_3_gram17_run32Rows.map Grid.ofRows
private theorem box12442_3_gram17_run32_eq : (box12442_3_gram17_run0.bind (run row12442Orientation.signs 32 0xb398b983b3a293a2a372a271a26193212130321093b82165a194916451646152b34221304320321021765164615276a121305164615232414031213051646152324121304320)) = box12442_3_gram17_run32 := by decide +kernel

private def box12442_3_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_3_gram17_run32.bind (run row12442Orientation.signs 3 0xb398b983b3a2))).map Grid.toRows)
private def box12442_3_gram17_run64 : Option (Grid 12) := box12442_3_gram17_run64Rows.map Grid.ofRows
private theorem box12442_3_gram17_run64_eq : (box12442_3_gram17_run32.bind (run row12442Orientation.signs 3 0xb398b983b3a2)) = box12442_3_gram17_run64 := by decide +kernel

private theorem box12442_3_gram17_run : box12442_3_gram16_left.bind (run row12442Orientation.signs 67 0xb398b983b3a293a2a372a271a26193212130321093b82165a194916451646152b34221304320321021765164615276a1213051646152324140312130516461523241213043205164615232414031213051646152324121306194516491723241213043206194a2549172324140314320b398b965426597a495a4a564403142b6a5967465b265) = box12442_3_gram17_run64 :=
  run_from_eq row12442Orientation.signs 32 35 0xb398b983b3a293a2a372a271a26193212130321093b82165a194916451646152b34221304320321021765164615276a1213051646152324140312130516461523241213043205164615232414031213051646152324121306194516491723241213043206194a2549172324140314320b398b965426597a495a4a564403142b6a5967465b265 box12442_3_gram17_run0_eq (run_from_eq row12442Orientation.signs 32 3 0xb398b983b3a293a2a372a271a26193212130321093b82165a194916451646152b34221304320321021765164615276a121305164615232414031213051646152324121304320 box12442_3_gram17_run32_eq (box12442_3_gram17_run64_eq))

def box12442_3_gram17 : Tree 12 := .close 67 0xb398b983b3a293a2a372a271a26193212130321093b82165a194916451646152b34221304320321021765164615276a1213051646152324140312130516461523241213043205164615232414031213051646152324121306194516491723241213043206194a2549172324140314320b398b965426597a495a4a564403142b6a5967465b265
private theorem box12442_3_gram17_checked : box12442_3_gram17.checkToFrom row12442Orientation.signs (fun _ => false) box12442_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box12442_3_gram17_run (by decide +kernel)

private def box12442_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_3_gram16_right.bind (run row12442Orientation.signs 20 0x516261522130321021b65164b152615221303210219797a46194917251a792b67465b265a5645164))).map Grid.toRows)
private def box12442_3_gram18_run0 : Option (Grid 12) := box12442_3_gram18_run0Rows.map Grid.ofRows
private theorem box12442_3_gram18_run0_eq : (box12442_3_gram16_right.bind (run row12442Orientation.signs 20 0x516261522130321021b65164b152615221303210219797a46194917251a792b67465b265a5645164)) = box12442_3_gram18_run0 := by decide +kernel

private theorem box12442_3_gram18_run : box12442_3_gram16_right.bind (run row12442Orientation.signs 20 0x516261522130321021b65164b152615221303210219797a46194917251a792b67465b265a5645164) = box12442_3_gram18_run0 :=
  box12442_3_gram18_run0_eq

def box12442_3_gram18 : Tree 12 := .close 20 0x516261522130321021b65164b152615221303210219797a46194917251a792b67465b265a5645164
private theorem box12442_3_gram18_checked : box12442_3_gram18.checkToFrom row12442Orientation.signs (fun _ => false) box12442_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box12442_3_gram18_run (by decide +kernel)

def box12442_3_gram16 : Tree 12 := .split 4 0x51a7b9a4a964a564 5 6 (87492275760242) box12442_3_gram17 box12442_3_gram18
private theorem box12442_3_gram16_checked : box12442_3_gram16.checkToFrom row12442Orientation.signs (fun _ => false) box12442_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box12442_3_gram16_run box12442_3_gram16_left_eq box12442_3_gram16_right_eq box12442_3_gram17_checked box12442_3_gram18_checked

def box12442_3_gram14 : Tree 12 := .split 6 0x6194917297a497657465b265 4 6 (-87492275760244) box12442_3_gram15 box12442_3_gram16
private theorem box12442_3_gram14_checked : box12442_3_gram14.checkToFrom row12442Orientation.signs (fun _ => false) box12442_3_gram10_right = true :=
  Tree.checkToFrom_split_eq box12442_3_gram14_run box12442_3_gram14_left_eq box12442_3_gram14_right_eq box12442_3_gram15_checked box12442_3_gram16_checked

def box12442_3_gram10 : Tree 12 := .split 1 0xa964 5 6 (63937605559042) box12442_3_gram11 box12442_3_gram14
private theorem box12442_3_gram10_checked : box12442_3_gram10.checkToFrom row12442Orientation.signs (fun _ => false) box12442_3_gram9_left = true :=
  Tree.checkToFrom_split_eq box12442_3_gram10_run box12442_3_gram10_left_eq box12442_3_gram10_right_eq box12442_3_gram11_checked box12442_3_gram14_checked

private def box12442_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_3_gram9_right.bind (run row12442Orientation.signs 14 0x64a9a96464a9a96464a9a96464a9a96464a9a96464a9b9a461a4a964))).map Grid.toRows)
private def box12442_3_gram19_run0 : Option (Grid 12) := box12442_3_gram19_run0Rows.map Grid.ofRows
private theorem box12442_3_gram19_run0_eq : (box12442_3_gram9_right.bind (run row12442Orientation.signs 14 0x64a9a96464a9a96464a9a96464a9a96464a9a96464a9b9a461a4a964)) = box12442_3_gram19_run0 := by decide +kernel

private theorem box12442_3_gram19_run : box12442_3_gram9_right.bind (run row12442Orientation.signs 14 0x64a9a96464a9a96464a9a96464a9a96464a9a96464a9b9a461a4a964) = box12442_3_gram19_run0 :=
  box12442_3_gram19_run0_eq

private def box12442_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_3_gram19_run0 0 0 5 6 (63937605559042) false).map Grid.toRows)
private def box12442_3_gram19_left : Option (Grid 12) := box12442_3_gram19_leftRows.map Grid.ofRows
private theorem box12442_3_gram19_left_eq : splitChild? row12442Orientation.signs box12442_3_gram19_run0 0 0 5 6 (63937605559042) false = box12442_3_gram19_left := by decide +kernel

private def box12442_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_3_gram19_run0 0 0 5 6 (63937605559042) true).map Grid.toRows)
private def box12442_3_gram19_right : Option (Grid 12) := box12442_3_gram19_rightRows.map Grid.ofRows
private theorem box12442_3_gram19_right_eq : splitChild? row12442Orientation.signs box12442_3_gram19_run0 0 0 5 6 (63937605559042) true = box12442_3_gram19_right := by decide +kernel

private def box12442_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_3_gram19_left.bind (run row12442Orientation.signs 25 0x504250414031432140212130321051a7219797a57295426597a495a4a964a56465b297a274a2a24192b642b6a596b265b964))).map Grid.toRows)
private def box12442_3_gram20_run0 : Option (Grid 12) := box12442_3_gram20_run0Rows.map Grid.ofRows
private theorem box12442_3_gram20_run0_eq : (box12442_3_gram19_left.bind (run row12442Orientation.signs 25 0x504250414031432140212130321051a7219797a57295426597a495a4a964a56465b297a274a2a24192b642b6a596b265b964)) = box12442_3_gram20_run0 := by decide +kernel

private theorem box12442_3_gram20_run : box12442_3_gram19_left.bind (run row12442Orientation.signs 25 0x504250414031432140212130321051a7219797a57295426597a495a4a964a56465b297a274a2a24192b642b6a596b265b964) = box12442_3_gram20_run0 :=
  box12442_3_gram20_run0_eq

def box12442_3_gram20 : Tree 12 := .close 25 0x504250414031432140212130321051a7219797a57295426597a495a4a964a56465b297a274a2a24192b642b6a596b265b964
private theorem box12442_3_gram20_checked : box12442_3_gram20.checkToFrom row12442Orientation.signs (fun _ => false) box12442_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box12442_3_gram20_run (by decide +kernel)

private def box12442_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_3_gram19_right.bind (run row12442Orientation.signs 32 0x65212130321021b65164b152615221303210219595a491645164215491726152426597a4a564b1645164615251a792b642b6a59674a5b26551a4b964a5649564))).map Grid.toRows)
private def box12442_3_gram21_run0 : Option (Grid 12) := box12442_3_gram21_run0Rows.map Grid.ofRows
private theorem box12442_3_gram21_run0_eq : (box12442_3_gram19_right.bind (run row12442Orientation.signs 32 0x65212130321021b65164b152615221303210219595a491645164215491726152426597a4a564b1645164615251a792b642b6a59674a5b26551a4b964a5649564)) = box12442_3_gram21_run0 := by decide +kernel

private theorem box12442_3_gram21_run : box12442_3_gram19_right.bind (run row12442Orientation.signs 32 0x65212130321021b65164b152615221303210219595a491645164215491726152426597a4a564b1645164615251a792b642b6a59674a5b26551a4b964a5649564) = box12442_3_gram21_run0 :=
  box12442_3_gram21_run0_eq

def box12442_3_gram21 : Tree 12 := .close 32 0x65212130321021b65164b152615221303210219595a491645164215491726152426597a4a564b1645164615251a792b642b6a59674a5b26551a4b964a5649564
private theorem box12442_3_gram21_checked : box12442_3_gram21.checkToFrom row12442Orientation.signs (fun _ => false) box12442_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box12442_3_gram21_run (by decide +kernel)

def box12442_3_gram19 : Tree 12 := .split 14 0x64a9a96464a9a96464a9a96464a9a96464a9a96464a9b9a461a4a964 5 6 (63937605559042) box12442_3_gram20 box12442_3_gram21
private theorem box12442_3_gram19_checked : box12442_3_gram19.checkToFrom row12442Orientation.signs (fun _ => false) box12442_3_gram9_right = true :=
  Tree.checkToFrom_split_eq box12442_3_gram19_run box12442_3_gram19_left_eq box12442_3_gram19_right_eq box12442_3_gram20_checked box12442_3_gram21_checked

def box12442_3_gram9 : Tree 12 := .split 0 0x0 4 6 (-63937605559043) box12442_3_gram10 box12442_3_gram19
private theorem box12442_3_gram9_checked : box12442_3_gram9.checkToFrom row12442Orientation.signs (fun _ => false) box12442_3_gram8_left = true :=
  Tree.checkToFrom_split_eq box12442_3_gram9_run box12442_3_gram9_left_eq box12442_3_gram9_right_eq box12442_3_gram10_checked box12442_3_gram19_checked

private theorem box12442_3_gram22_run : box12442_3_gram8_right.bind (run row12442Orientation.signs 0 0x0) = box12442_3_gram8_right :=
  run_from_zero row12442Orientation.signs 0 box12442_3_gram8_right

private def box12442_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_3_gram8_right 0 0 4 6 (-63937605559043) false).map Grid.toRows)
private def box12442_3_gram22_left : Option (Grid 12) := box12442_3_gram22_leftRows.map Grid.ofRows
private theorem box12442_3_gram22_left_eq : splitChild? row12442Orientation.signs box12442_3_gram8_right 0 0 4 6 (-63937605559043) false = box12442_3_gram22_left := by decide +kernel

private def box12442_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_3_gram8_right 0 0 4 6 (-63937605559043) true).map Grid.toRows)
private def box12442_3_gram22_right : Option (Grid 12) := box12442_3_gram22_rightRows.map Grid.ofRows
private theorem box12442_3_gram22_right_eq : splitChild? row12442Orientation.signs box12442_3_gram8_right 0 0 4 6 (-63937605559043) true = box12442_3_gram22_right := by decide +kernel

private def box12442_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_3_gram22_left.bind (run row12442Orientation.signs 25 0x7651652121303210517621765162615276a151767695619491726152213032106597219797a451a79765746551a4a964a564))).map Grid.toRows)
private def box12442_3_gram23_run0 : Option (Grid 12) := box12442_3_gram23_run0Rows.map Grid.ofRows
private theorem box12442_3_gram23_run0_eq : (box12442_3_gram22_left.bind (run row12442Orientation.signs 25 0x7651652121303210517621765162615276a151767695619491726152213032106597219797a451a79765746551a4a964a564)) = box12442_3_gram23_run0 := by decide +kernel

private theorem box12442_3_gram23_run : box12442_3_gram22_left.bind (run row12442Orientation.signs 25 0x7651652121303210517621765162615276a151767695619491726152213032106597219797a451a79765746551a4a964a564) = box12442_3_gram23_run0 :=
  box12442_3_gram23_run0_eq

def box12442_3_gram23 : Tree 12 := .close 25 0x7651652121303210517621765162615276a151767695619491726152213032106597219797a451a79765746551a4a964a564
private theorem box12442_3_gram23_checked : box12442_3_gram23.checkToFrom row12442Orientation.signs (fun _ => false) box12442_3_gram22_left = true :=
  Tree.checkToFrom_close_eq box12442_3_gram23_run (by decide +kernel)

private def box12442_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_3_gram22_right.bind (run row12442Orientation.signs 20 0x61755162615276212130321065a951a72176a964a56476546152a57164a951a761a451a4a964a564))).map Grid.toRows)
private def box12442_3_gram24_run0 : Option (Grid 12) := box12442_3_gram24_run0Rows.map Grid.ofRows
private theorem box12442_3_gram24_run0_eq : (box12442_3_gram22_right.bind (run row12442Orientation.signs 20 0x61755162615276212130321065a951a72176a964a56476546152a57164a951a761a451a4a964a564)) = box12442_3_gram24_run0 := by decide +kernel

private theorem box12442_3_gram24_run : box12442_3_gram22_right.bind (run row12442Orientation.signs 20 0x61755162615276212130321065a951a72176a964a56476546152a57164a951a761a451a4a964a564) = box12442_3_gram24_run0 :=
  box12442_3_gram24_run0_eq

def box12442_3_gram24 : Tree 12 := .close 20 0x61755162615276212130321065a951a72176a964a56476546152a57164a951a761a451a4a964a564
private theorem box12442_3_gram24_checked : box12442_3_gram24.checkToFrom row12442Orientation.signs (fun _ => false) box12442_3_gram22_right = true :=
  Tree.checkToFrom_close_eq box12442_3_gram24_run (by decide +kernel)

def box12442_3_gram22 : Tree 12 := .split 0 0x0 4 6 (-63937605559043) box12442_3_gram23 box12442_3_gram24
private theorem box12442_3_gram22_checked : box12442_3_gram22.checkToFrom row12442Orientation.signs (fun _ => false) box12442_3_gram8_right = true :=
  Tree.checkToFrom_split_eq box12442_3_gram22_run box12442_3_gram22_left_eq box12442_3_gram22_right_eq box12442_3_gram23_checked box12442_3_gram24_checked

def box12442_3_gram8 : Tree 12 := .split 0 0x0 5 6 (111046945961443) box12442_3_gram9 box12442_3_gram22
private theorem box12442_3_gram8_checked : box12442_3_gram8.checkToFrom row12442Orientation.signs (fun _ => false) box12442_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box12442_3_gram8_run box12442_3_gram8_left_eq box12442_3_gram8_right_eq box12442_3_gram9_checked box12442_3_gram22_checked

def box12442_3_gram0 : Tree 12 := .split 4 0x2130b1a442533270 4 6 (-111046945961444) box12442_3_gram1 box12442_3_gram8
private theorem box12442_3_gram0_checked : box12442_3_gram0.checkToFrom row12442Orientation.signs (fun _ => false) box12442_3_start = true :=
  Tree.checkToFrom_split_eq box12442_3_gram0_run box12442_3_gram0_left_eq box12442_3_gram0_right_eq box12442_3_gram1_checked box12442_3_gram8_checked

def box12442_3 : CoherenceTree 12 := .box box12442_3_gram0

theorem box12442_3_checked : box12442_3.withAngles row12442Pattern row12442Orientation.signs row12442Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12442Pattern) (s := row12442Orientation.signs) (cuts := row12442Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box12442_3_gram0)
    box12442_3_start_eq box12442_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
