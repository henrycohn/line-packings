module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part32.Row12442Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12442 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12442_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12442Pattern row12442Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box12442_4_start : Option (Grid 12) := box12442_4_startRows.map Grid.ofRows
private theorem box12442_4_start_eq : (some (angleStart row12442Pattern row12442Cuts (205265626766245, 205635062673177))) = box12442_4_start := by decide +kernel

private def box12442_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_4_start.bind (run row12442Orientation.signs 3 0x2130b1a43270))).map Grid.toRows)
private def box12442_4_gram0_run0 : Option (Grid 12) := box12442_4_gram0_run0Rows.map Grid.ofRows
private theorem box12442_4_gram0_run0_eq : (box12442_4_start.bind (run row12442Orientation.signs 3 0x2130b1a43270)) = box12442_4_gram0_run0 := by decide +kernel

private theorem box12442_4_gram0_run : box12442_4_start.bind (run row12442Orientation.signs 3 0x2130b1a43270) = box12442_4_gram0_run0 :=
  box12442_4_gram0_run0_eq

private def box12442_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_4_gram0_run0 0 0 4 6 (-111770001300544) false).map Grid.toRows)
private def box12442_4_gram0_left : Option (Grid 12) := box12442_4_gram0_leftRows.map Grid.ofRows
private theorem box12442_4_gram0_left_eq : splitChild? row12442Orientation.signs box12442_4_gram0_run0 0 0 4 6 (-111770001300544) false = box12442_4_gram0_left := by decide +kernel

private def box12442_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_4_gram0_run0 0 0 4 6 (-111770001300544) true).map Grid.toRows)
private def box12442_4_gram0_right : Option (Grid 12) := box12442_4_gram0_rightRows.map Grid.ofRows
private theorem box12442_4_gram0_right_eq : splitChild? row12442Orientation.signs box12442_4_gram0_run0 0 0 4 6 (-111770001300544) true = box12442_4_gram0_right := by decide +kernel

private def box12442_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_4_gram0_left.bind (run row12442Orientation.signs 2 0x6594b264))).map Grid.toRows)
private def box12442_4_gram1_run0 : Option (Grid 12) := box12442_4_gram1_run0Rows.map Grid.ofRows
private theorem box12442_4_gram1_run0_eq : (box12442_4_gram0_left.bind (run row12442Orientation.signs 2 0x6594b264)) = box12442_4_gram1_run0 := by decide +kernel

private theorem box12442_4_gram1_run : box12442_4_gram0_left.bind (run row12442Orientation.signs 2 0x6594b264) = box12442_4_gram1_run0 :=
  box12442_4_gram1_run0_eq

private def box12442_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_4_gram1_run0 0 0 5 6 (81782999132096) false).map Grid.toRows)
private def box12442_4_gram1_left : Option (Grid 12) := box12442_4_gram1_leftRows.map Grid.ofRows
private theorem box12442_4_gram1_left_eq : splitChild? row12442Orientation.signs box12442_4_gram1_run0 0 0 5 6 (81782999132096) false = box12442_4_gram1_left := by decide +kernel

private def box12442_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_4_gram1_run0 0 0 5 6 (81782999132096) true).map Grid.toRows)
private def box12442_4_gram1_right : Option (Grid 12) := box12442_4_gram1_rightRows.map Grid.ofRows
private theorem box12442_4_gram1_right_eq : splitChild? row12442Orientation.signs box12442_4_gram1_run0 0 0 5 6 (81782999132096) true = box12442_4_gram1_right := by decide +kernel

private theorem box12442_4_gram2_run : box12442_4_gram1_left.bind (run row12442Orientation.signs 0 0x0) = box12442_4_gram1_left :=
  run_from_zero row12442Orientation.signs 0 box12442_4_gram1_left

private def box12442_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_4_gram1_left 0 0 4 6 (-158702531986861) false).map Grid.toRows)
private def box12442_4_gram2_left : Option (Grid 12) := box12442_4_gram2_leftRows.map Grid.ofRows
private theorem box12442_4_gram2_left_eq : splitChild? row12442Orientation.signs box12442_4_gram1_left 0 0 4 6 (-158702531986861) false = box12442_4_gram2_left := by decide +kernel

private def box12442_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_4_gram1_left 0 0 4 6 (-158702531986861) true).map Grid.toRows)
private def box12442_4_gram2_right : Option (Grid 12) := box12442_4_gram2_rightRows.map Grid.ofRows
private theorem box12442_4_gram2_right_eq : splitChild? row12442Orientation.signs box12442_4_gram1_left 0 0 4 6 (-158702531986861) true = box12442_4_gram2_right := by decide +kernel

private def box12442_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_4_gram2_left.bind (run row12442Orientation.signs 1 0xb264))).map Grid.toRows)
private def box12442_4_gram3_run0 : Option (Grid 12) := box12442_4_gram3_run0Rows.map Grid.ofRows
private theorem box12442_4_gram3_run0_eq : (box12442_4_gram2_left.bind (run row12442Orientation.signs 1 0xb264)) = box12442_4_gram3_run0 := by decide +kernel

private theorem box12442_4_gram3_run : box12442_4_gram2_left.bind (run row12442Orientation.signs 1 0xb264) = box12442_4_gram3_run0 :=
  box12442_4_gram3_run0_eq

def box12442_4_gram3 : Tree 12 := .close 1 0xb264
private theorem box12442_4_gram3_checked : box12442_4_gram3.checkToFrom row12442Orientation.signs (fun _ => false) box12442_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box12442_4_gram3_run (by decide +kernel)

private def box12442_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_4_gram2_right.bind (run row12442Orientation.signs 1 0xa964))).map Grid.toRows)
private def box12442_4_gram4_run0 : Option (Grid 12) := box12442_4_gram4_run0Rows.map Grid.ofRows
private theorem box12442_4_gram4_run0_eq : (box12442_4_gram2_right.bind (run row12442Orientation.signs 1 0xa964)) = box12442_4_gram4_run0 := by decide +kernel

private theorem box12442_4_gram4_run : box12442_4_gram2_right.bind (run row12442Orientation.signs 1 0xa964) = box12442_4_gram4_run0 :=
  box12442_4_gram4_run0_eq

private def box12442_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_4_gram4_run0 0 0 5 6 (49843969530003) false).map Grid.toRows)
private def box12442_4_gram4_left : Option (Grid 12) := box12442_4_gram4_leftRows.map Grid.ofRows
private theorem box12442_4_gram4_left_eq : splitChild? row12442Orientation.signs box12442_4_gram4_run0 0 0 5 6 (49843969530003) false = box12442_4_gram4_left := by decide +kernel

private def box12442_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_4_gram4_run0 0 0 5 6 (49843969530003) true).map Grid.toRows)
private def box12442_4_gram4_right : Option (Grid 12) := box12442_4_gram4_rightRows.map Grid.ofRows
private theorem box12442_4_gram4_right_eq : splitChild? row12442Orientation.signs box12442_4_gram4_run0 0 0 5 6 (49843969530003) true = box12442_4_gram4_right := by decide +kernel

private def box12442_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_4_gram4_left.bind (run row12442Orientation.signs 1 0xb652))).map Grid.toRows)
private def box12442_4_gram5_run0 : Option (Grid 12) := box12442_4_gram5_run0Rows.map Grid.ofRows
private theorem box12442_4_gram5_run0_eq : (box12442_4_gram4_left.bind (run row12442Orientation.signs 1 0xb652)) = box12442_4_gram5_run0 := by decide +kernel

private theorem box12442_4_gram5_run : box12442_4_gram4_left.bind (run row12442Orientation.signs 1 0xb652) = box12442_4_gram5_run0 :=
  box12442_4_gram5_run0_eq

def box12442_4_gram5 : Tree 12 := .close 1 0xb652
private theorem box12442_4_gram5_checked : box12442_4_gram5.checkToFrom row12442Orientation.signs (fun _ => false) box12442_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box12442_4_gram5_run (by decide +kernel)

private def box12442_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_4_gram4_right.bind (run row12442Orientation.signs 12 0x213032106194917221303210219797a4b95297657465b265))).map Grid.toRows)
private def box12442_4_gram6_run0 : Option (Grid 12) := box12442_4_gram6_run0Rows.map Grid.ofRows
private theorem box12442_4_gram6_run0_eq : (box12442_4_gram4_right.bind (run row12442Orientation.signs 12 0x213032106194917221303210219797a4b95297657465b265)) = box12442_4_gram6_run0 := by decide +kernel

private theorem box12442_4_gram6_run : box12442_4_gram4_right.bind (run row12442Orientation.signs 12 0x213032106194917221303210219797a4b95297657465b265) = box12442_4_gram6_run0 :=
  box12442_4_gram6_run0_eq

private def box12442_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_4_gram6_run0 0 0 4 6 (-135236266643703) false).map Grid.toRows)
private def box12442_4_gram6_left : Option (Grid 12) := box12442_4_gram6_leftRows.map Grid.ofRows
private theorem box12442_4_gram6_left_eq : splitChild? row12442Orientation.signs box12442_4_gram6_run0 0 0 4 6 (-135236266643703) false = box12442_4_gram6_left := by decide +kernel

private def box12442_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_4_gram6_run0 0 0 4 6 (-135236266643703) true).map Grid.toRows)
private def box12442_4_gram6_right : Option (Grid 12) := box12442_4_gram6_rightRows.map Grid.ofRows
private theorem box12442_4_gram6_right_eq : splitChild? row12442Orientation.signs box12442_4_gram6_run0 0 0 4 6 (-135236266643703) true = box12442_4_gram6_right := by decide +kernel

private def box12442_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_4_gram6_left.bind (run row12442Orientation.signs 13 0x516261522130321051a7219792b6b9a497a46194a964a5645164))).map Grid.toRows)
private def box12442_4_gram7_run0 : Option (Grid 12) := box12442_4_gram7_run0Rows.map Grid.ofRows
private theorem box12442_4_gram7_run0_eq : (box12442_4_gram6_left.bind (run row12442Orientation.signs 13 0x516261522130321051a7219792b6b9a497a46194a964a5645164)) = box12442_4_gram7_run0 := by decide +kernel

private theorem box12442_4_gram7_run : box12442_4_gram6_left.bind (run row12442Orientation.signs 13 0x516261522130321051a7219792b6b9a497a46194a964a5645164) = box12442_4_gram7_run0 :=
  box12442_4_gram7_run0_eq

def box12442_4_gram7 : Tree 12 := .close 13 0x516261522130321051a7219792b6b9a497a46194a964a5645164
private theorem box12442_4_gram7_checked : box12442_4_gram7.checkToFrom row12442Orientation.signs (fun _ => false) box12442_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box12442_4_gram7_run (by decide +kernel)

private def box12442_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_4_gram6_right.bind (run row12442Orientation.signs 14 0x61b4b162b15261522130321051a72197a59697a4a1946194a9645164))).map Grid.toRows)
private def box12442_4_gram8_run0 : Option (Grid 12) := box12442_4_gram8_run0Rows.map Grid.ofRows
private theorem box12442_4_gram8_run0_eq : (box12442_4_gram6_right.bind (run row12442Orientation.signs 14 0x61b4b162b15261522130321051a72197a59697a4a1946194a9645164)) = box12442_4_gram8_run0 := by decide +kernel

private theorem box12442_4_gram8_run : box12442_4_gram6_right.bind (run row12442Orientation.signs 14 0x61b4b162b15261522130321051a72197a59697a4a1946194a9645164) = box12442_4_gram8_run0 :=
  box12442_4_gram8_run0_eq

def box12442_4_gram8 : Tree 12 := .close 14 0x61b4b162b15261522130321051a72197a59697a4a1946194a9645164
private theorem box12442_4_gram8_checked : box12442_4_gram8.checkToFrom row12442Orientation.signs (fun _ => false) box12442_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box12442_4_gram8_run (by decide +kernel)

def box12442_4_gram6 : Tree 12 := .split 12 0x213032106194917221303210219797a4b95297657465b265 4 6 (-135236266643703) box12442_4_gram7 box12442_4_gram8
private theorem box12442_4_gram6_checked : box12442_4_gram6.checkToFrom row12442Orientation.signs (fun _ => false) box12442_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box12442_4_gram6_run box12442_4_gram6_left_eq box12442_4_gram6_right_eq box12442_4_gram7_checked box12442_4_gram8_checked

def box12442_4_gram4 : Tree 12 := .split 1 0xa964 5 6 (49843969530003) box12442_4_gram5 box12442_4_gram6
private theorem box12442_4_gram4_checked : box12442_4_gram4.checkToFrom row12442Orientation.signs (fun _ => false) box12442_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box12442_4_gram4_run box12442_4_gram4_left_eq box12442_4_gram4_right_eq box12442_4_gram5_checked box12442_4_gram6_checked

def box12442_4_gram2 : Tree 12 := .split 0 0x0 4 6 (-158702531986861) box12442_4_gram3 box12442_4_gram4
private theorem box12442_4_gram2_checked : box12442_4_gram2.checkToFrom row12442Orientation.signs (fun _ => false) box12442_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box12442_4_gram2_run box12442_4_gram2_left_eq box12442_4_gram2_right_eq box12442_4_gram3_checked box12442_4_gram4_checked

private def box12442_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_4_gram1_right.bind (run row12442Orientation.signs 32 0xb4324291b261b231432121303210b39821b691a6b97597a46194a964b1a26152b3429342b761a261972143212130321021b65176647542656194b1a2b152615276a1654121303210a276517621766475615276a165412130321051762176615276a121303210219797a461522197a9657154a571213097a451643240a96561949172a571403151a797a451a4a57443716495a96574654265))).map Grid.toRows)
private def box12442_4_gram9_run0 : Option (Grid 12) := box12442_4_gram9_run0Rows.map Grid.ofRows
private theorem box12442_4_gram9_run0_eq : (box12442_4_gram1_right.bind (run row12442Orientation.signs 32 0xb4324291b261b231432121303210b39821b691a6b97597a46194a964b1a26152b3429342b761a261972143212130321021b65176647542656194b1a2b152615276a1654121303210a276517621766475615276a165412130321051762176615276a121303210219797a461522197a9657154a571213097a451643240a96561949172a571403151a797a451a4a57443716495a96574654265)) = box12442_4_gram9_run0 := by decide +kernel

private def box12442_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_4_gram9_run0.bind (run row12442Orientation.signs 32 0xb4324291b261b231432121303210b39821b691a6b97597a46194a964b1a26152b3429342b761a261972143212130321021b65176647542656194b1a2b152615276a1654121303210a276517621766475615276a165412130))).map Grid.toRows)
private def box12442_4_gram9_run32 : Option (Grid 12) := box12442_4_gram9_run32Rows.map Grid.ofRows
private theorem box12442_4_gram9_run32_eq : (box12442_4_gram9_run0.bind (run row12442Orientation.signs 32 0xb4324291b261b231432121303210b39821b691a6b97597a46194a964b1a26152b3429342b761a261972143212130321021b65176647542656194b1a2b152615276a1654121303210a276517621766475615276a165412130)) = box12442_4_gram9_run32 := by decide +kernel

private def box12442_4_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_4_gram9_run32.bind (run row12442Orientation.signs 12 0xb4324291b261b231432121303210b39821b691a6b97597a4))).map Grid.toRows)
private def box12442_4_gram9_run64 : Option (Grid 12) := box12442_4_gram9_run64Rows.map Grid.ofRows
private theorem box12442_4_gram9_run64_eq : (box12442_4_gram9_run32.bind (run row12442Orientation.signs 12 0xb4324291b261b231432121303210b39821b691a6b97597a4)) = box12442_4_gram9_run64 := by decide +kernel

private theorem box12442_4_gram9_run : box12442_4_gram1_right.bind (run row12442Orientation.signs 76 0xb4324291b261b231432121303210b39821b691a6b97597a46194a964b1a26152b3429342b761a261972143212130321021b65176647542656194b1a2b152615276a1654121303210a276517621766475615276a165412130321051762176615276a121303210219797a461522197a9657154a571213097a451643240a96561949172a571403151a797a451a4a57443716495a96574654265) = box12442_4_gram9_run64 :=
  run_from_eq row12442Orientation.signs 32 44 0xb4324291b261b231432121303210b39821b691a6b97597a46194a964b1a26152b3429342b761a261972143212130321021b65176647542656194b1a2b152615276a1654121303210a276517621766475615276a165412130321051762176615276a121303210219797a461522197a9657154a571213097a451643240a96561949172a571403151a797a451a4a57443716495a96574654265 box12442_4_gram9_run0_eq (run_from_eq row12442Orientation.signs 32 12 0xb4324291b261b231432121303210b39821b691a6b97597a46194a964b1a26152b3429342b761a261972143212130321021b65176647542656194b1a2b152615276a1654121303210a276517621766475615276a165412130 box12442_4_gram9_run32_eq (box12442_4_gram9_run64_eq))

def box12442_4_gram9 : Tree 12 := .close 76 0xb4324291b261b231432121303210b39821b691a6b97597a46194a964b1a26152b3429342b761a261972143212130321021b65176647542656194b1a2b152615276a1654121303210a276517621766475615276a165412130321051762176615276a121303210219797a461522197a9657154a571213097a451643240a96561949172a571403151a797a451a4a57443716495a96574654265
private theorem box12442_4_gram9_checked : box12442_4_gram9.checkToFrom row12442Orientation.signs (fun _ => false) box12442_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box12442_4_gram9_run (by decide +kernel)

def box12442_4_gram1 : Tree 12 := .split 2 0x6594b264 5 6 (81782999132096) box12442_4_gram2 box12442_4_gram9
private theorem box12442_4_gram1_checked : box12442_4_gram1.checkToFrom row12442Orientation.signs (fun _ => false) box12442_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box12442_4_gram1_run box12442_4_gram1_left_eq box12442_4_gram1_right_eq box12442_4_gram2_checked box12442_4_gram9_checked

private theorem box12442_4_gram10_run : box12442_4_gram0_right.bind (run row12442Orientation.signs 0 0x0) = box12442_4_gram0_right :=
  run_from_zero row12442Orientation.signs 0 box12442_4_gram0_right

private def box12442_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_4_gram0_right 0 0 5 6 (111770001300543) false).map Grid.toRows)
private def box12442_4_gram10_left : Option (Grid 12) := box12442_4_gram10_leftRows.map Grid.ofRows
private theorem box12442_4_gram10_left_eq : splitChild? row12442Orientation.signs box12442_4_gram0_right 0 0 5 6 (111770001300543) false = box12442_4_gram10_left := by decide +kernel

private def box12442_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_4_gram0_right 0 0 5 6 (111770001300543) true).map Grid.toRows)
private def box12442_4_gram10_right : Option (Grid 12) := box12442_4_gram10_rightRows.map Grid.ofRows
private theorem box12442_4_gram10_right_eq : splitChild? row12442Orientation.signs box12442_4_gram0_right 0 0 5 6 (111770001300543) true = box12442_4_gram10_right := by decide +kernel

private theorem box12442_4_gram11_run : box12442_4_gram10_left.bind (run row12442Orientation.signs 0 0x0) = box12442_4_gram10_left :=
  run_from_zero row12442Orientation.signs 0 box12442_4_gram10_left

private def box12442_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_4_gram10_left 0 0 4 6 (-64837470614227) false).map Grid.toRows)
private def box12442_4_gram11_left : Option (Grid 12) := box12442_4_gram11_leftRows.map Grid.ofRows
private theorem box12442_4_gram11_left_eq : splitChild? row12442Orientation.signs box12442_4_gram10_left 0 0 4 6 (-64837470614227) false = box12442_4_gram11_left := by decide +kernel

private def box12442_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_4_gram10_left 0 0 4 6 (-64837470614227) true).map Grid.toRows)
private def box12442_4_gram11_right : Option (Grid 12) := box12442_4_gram11_rightRows.map Grid.ofRows
private theorem box12442_4_gram11_right_eq : splitChild? row12442Orientation.signs box12442_4_gram10_left 0 0 4 6 (-64837470614227) true = box12442_4_gram11_right := by decide +kernel

private def box12442_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_4_gram11_left.bind (run row12442Orientation.signs 1 0xa964))).map Grid.toRows)
private def box12442_4_gram12_run0 : Option (Grid 12) := box12442_4_gram12_run0Rows.map Grid.ofRows
private theorem box12442_4_gram12_run0_eq : (box12442_4_gram11_left.bind (run row12442Orientation.signs 1 0xa964)) = box12442_4_gram12_run0 := by decide +kernel

private theorem box12442_4_gram12_run : box12442_4_gram11_left.bind (run row12442Orientation.signs 1 0xa964) = box12442_4_gram12_run0 :=
  box12442_4_gram12_run0_eq

private def box12442_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_4_gram12_run0 0 0 5 6 (64837470614226) false).map Grid.toRows)
private def box12442_4_gram12_left : Option (Grid 12) := box12442_4_gram12_leftRows.map Grid.ofRows
private theorem box12442_4_gram12_left_eq : splitChild? row12442Orientation.signs box12442_4_gram12_run0 0 0 5 6 (64837470614226) false = box12442_4_gram12_left := by decide +kernel

private def box12442_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_4_gram12_run0 0 0 5 6 (64837470614226) true).map Grid.toRows)
private def box12442_4_gram12_right : Option (Grid 12) := box12442_4_gram12_rightRows.map Grid.ofRows
private theorem box12442_4_gram12_right_eq : splitChild? row12442Orientation.signs box12442_4_gram12_run0 0 0 5 6 (64837470614226) true = box12442_4_gram12_right := by decide +kernel

private def box12442_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_4_gram12_left.bind (run row12442Orientation.signs 20 0x86b9a596b965b26597a465b242b6b26565b2b26565b24371b4657465b26565b2b26565b2b952b265))).map Grid.toRows)
private def box12442_4_gram13_run0 : Option (Grid 12) := box12442_4_gram13_run0Rows.map Grid.ofRows
private theorem box12442_4_gram13_run0_eq : (box12442_4_gram12_left.bind (run row12442Orientation.signs 20 0x86b9a596b965b26597a465b242b6b26565b2b26565b24371b4657465b26565b2b26565b2b952b265)) = box12442_4_gram13_run0 := by decide +kernel

private theorem box12442_4_gram13_run : box12442_4_gram12_left.bind (run row12442Orientation.signs 20 0x86b9a596b965b26597a465b242b6b26565b2b26565b24371b4657465b26565b2b26565b2b952b265) = box12442_4_gram13_run0 :=
  box12442_4_gram13_run0_eq

private def box12442_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_4_gram13_run0 0 0 4 6 (-88303735957386) false).map Grid.toRows)
private def box12442_4_gram13_left : Option (Grid 12) := box12442_4_gram13_leftRows.map Grid.ofRows
private theorem box12442_4_gram13_left_eq : splitChild? row12442Orientation.signs box12442_4_gram13_run0 0 0 4 6 (-88303735957386) false = box12442_4_gram13_left := by decide +kernel

private def box12442_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_4_gram13_run0 0 0 4 6 (-88303735957386) true).map Grid.toRows)
private def box12442_4_gram13_right : Option (Grid 12) := box12442_4_gram13_rightRows.map Grid.ofRows
private theorem box12442_4_gram13_right_eq : splitChild? row12442Orientation.signs box12442_4_gram13_run0 0 0 4 6 (-88303735957386) true = box12442_4_gram13_right := by decide +kernel

private def box12442_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_4_gram13_left.bind (run row12442Orientation.signs 18 0x4392938243218230321082b9219792b682b697a5b9659765426586b497a495a4a964a564))).map Grid.toRows)
private def box12442_4_gram14_run0 : Option (Grid 12) := box12442_4_gram14_run0Rows.map Grid.ofRows
private theorem box12442_4_gram14_run0_eq : (box12442_4_gram13_left.bind (run row12442Orientation.signs 18 0x4392938243218230321082b9219792b682b697a5b9659765426586b497a495a4a964a564)) = box12442_4_gram14_run0 := by decide +kernel

private theorem box12442_4_gram14_run : box12442_4_gram13_left.bind (run row12442Orientation.signs 18 0x4392938243218230321082b9219792b682b697a5b9659765426586b497a495a4a964a564) = box12442_4_gram14_run0 :=
  box12442_4_gram14_run0_eq

def box12442_4_gram14 : Tree 12 := .close 18 0x4392938243218230321082b9219792b682b697a5b9659765426586b497a495a4a964a564
private theorem box12442_4_gram14_checked : box12442_4_gram14.checkToFrom row12442Orientation.signs (fun _ => false) box12442_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box12442_4_gram14_run (by decide +kernel)

private def box12442_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_4_gram13_right.bind (run row12442Orientation.signs 32 0x951090baa0b950b9a0b890b8b098ba96a896b965906591645164a05465b290b2a892b0629152615260525142504290414031432086b982b951a792b6b965b265a265426595a46194a964a56465b291724031))).map Grid.toRows)
private def box12442_4_gram15_run0 : Option (Grid 12) := box12442_4_gram15_run0Rows.map Grid.ofRows
private theorem box12442_4_gram15_run0_eq : (box12442_4_gram13_right.bind (run row12442Orientation.signs 32 0x951090baa0b950b9a0b890b8b098ba96a896b965906591645164a05465b290b2a892b0629152615260525142504290414031432086b982b951a792b6b965b265a265426595a46194a964a56465b291724031)) = box12442_4_gram15_run0 := by decide +kernel

private def box12442_4_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_4_gram15_run0.bind (run row12442Orientation.signs 9 0x951090baa0b950b9a0b890b8b098ba96a896))).map Grid.toRows)
private def box12442_4_gram15_run32 : Option (Grid 12) := box12442_4_gram15_run32Rows.map Grid.ofRows
private theorem box12442_4_gram15_run32_eq : (box12442_4_gram15_run0.bind (run row12442Orientation.signs 9 0x951090baa0b950b9a0b890b8b098ba96a896)) = box12442_4_gram15_run32 := by decide +kernel

private theorem box12442_4_gram15_run : box12442_4_gram13_right.bind (run row12442Orientation.signs 41 0x951090baa0b950b9a0b890b8b098ba96a896b965906591645164a05465b290b2a892b0629152615260525142504290414031432086b982b951a792b6b965b265a265426595a46194a964a56465b291724031) = box12442_4_gram15_run32 :=
  run_from_eq row12442Orientation.signs 32 9 0x951090baa0b950b9a0b890b8b098ba96a896b965906591645164a05465b290b2a892b0629152615260525142504290414031432086b982b951a792b6b965b265a265426595a46194a964a56465b291724031 box12442_4_gram15_run0_eq (box12442_4_gram15_run32_eq)

def box12442_4_gram15 : Tree 12 := .close 41 0x951090baa0b950b9a0b890b8b098ba96a896b965906591645164a05465b290b2a892b0629152615260525142504290414031432086b982b951a792b6b965b265a265426595a46194a964a56465b291724031
private theorem box12442_4_gram15_checked : box12442_4_gram15.checkToFrom row12442Orientation.signs (fun _ => false) box12442_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box12442_4_gram15_run (by decide +kernel)

def box12442_4_gram13 : Tree 12 := .split 20 0x86b9a596b965b26597a465b242b6b26565b2b26565b24371b4657465b26565b2b26565b2b952b265 4 6 (-88303735957386) box12442_4_gram14 box12442_4_gram15
private theorem box12442_4_gram13_checked : box12442_4_gram13.checkToFrom row12442Orientation.signs (fun _ => false) box12442_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box12442_4_gram13_run box12442_4_gram13_left_eq box12442_4_gram13_right_eq box12442_4_gram14_checked box12442_4_gram15_checked

private def box12442_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_4_gram12_right.bind (run row12442Orientation.signs 6 0x6194917297a497657465b265))).map Grid.toRows)
private def box12442_4_gram16_run0 : Option (Grid 12) := box12442_4_gram16_run0Rows.map Grid.ofRows
private theorem box12442_4_gram16_run0_eq : (box12442_4_gram12_right.bind (run row12442Orientation.signs 6 0x6194917297a497657465b265)) = box12442_4_gram16_run0 := by decide +kernel

private theorem box12442_4_gram16_run : box12442_4_gram12_right.bind (run row12442Orientation.signs 6 0x6194917297a497657465b265) = box12442_4_gram16_run0 :=
  box12442_4_gram16_run0_eq

private def box12442_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_4_gram16_run0 0 0 4 6 (-88303735957386) false).map Grid.toRows)
private def box12442_4_gram16_left : Option (Grid 12) := box12442_4_gram16_leftRows.map Grid.ofRows
private theorem box12442_4_gram16_left_eq : splitChild? row12442Orientation.signs box12442_4_gram16_run0 0 0 4 6 (-88303735957386) false = box12442_4_gram16_left := by decide +kernel

private def box12442_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_4_gram16_run0 0 0 4 6 (-88303735957386) true).map Grid.toRows)
private def box12442_4_gram16_right : Option (Grid 12) := box12442_4_gram16_rightRows.map Grid.ofRows
private theorem box12442_4_gram16_right_eq : splitChild? row12442Orientation.signs box12442_4_gram16_run0 0 0 4 6 (-88303735957386) true = box12442_4_gram16_right := by decide +kernel

private def box12442_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_4_gram16_left.bind (run row12442Orientation.signs 32 0x312032bab39821b661b4b9a293a2b1a2a372b2a1a271a261a3212130321021bab164b1526152a271a2612130321051a72197ba96a27697a4a1946194b96451649172615251a77465b9a497a4a1946194a964a5645164))).map Grid.toRows)
private def box12442_4_gram17_run0 : Option (Grid 12) := box12442_4_gram17_run0Rows.map Grid.ofRows
private theorem box12442_4_gram17_run0_eq : (box12442_4_gram16_left.bind (run row12442Orientation.signs 32 0x312032bab39821b661b4b9a293a2b1a2a372b2a1a271a261a3212130321021bab164b1526152a271a2612130321051a72197ba96a27697a4a1946194b96451649172615251a77465b9a497a4a1946194a964a5645164)) = box12442_4_gram17_run0 := by decide +kernel

private def box12442_4_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_4_gram17_run0.bind (run row12442Orientation.signs 11 0x312032bab39821b661b4b9a293a2b1a2a372b2a1a271))).map Grid.toRows)
private def box12442_4_gram17_run32 : Option (Grid 12) := box12442_4_gram17_run32Rows.map Grid.ofRows
private theorem box12442_4_gram17_run32_eq : (box12442_4_gram17_run0.bind (run row12442Orientation.signs 11 0x312032bab39821b661b4b9a293a2b1a2a372b2a1a271)) = box12442_4_gram17_run32 := by decide +kernel

private theorem box12442_4_gram17_run : box12442_4_gram16_left.bind (run row12442Orientation.signs 43 0x312032bab39821b661b4b9a293a2b1a2a372b2a1a271a261a3212130321021bab164b1526152a271a2612130321051a72197ba96a27697a4a1946194b96451649172615251a77465b9a497a4a1946194a964a5645164) = box12442_4_gram17_run32 :=
  run_from_eq row12442Orientation.signs 32 11 0x312032bab39821b661b4b9a293a2b1a2a372b2a1a271a261a3212130321021bab164b1526152a271a2612130321051a72197ba96a27697a4a1946194b96451649172615251a77465b9a497a4a1946194a964a5645164 box12442_4_gram17_run0_eq (box12442_4_gram17_run32_eq)

def box12442_4_gram17 : Tree 12 := .close 43 0x312032bab39821b661b4b9a293a2b1a2a372b2a1a271a261a3212130321021bab164b1526152a271a2612130321051a72197ba96a27697a4a1946194b96451649172615251a77465b9a497a4a1946194a964a5645164
private theorem box12442_4_gram17_checked : box12442_4_gram17.checkToFrom row12442Orientation.signs (fun _ => false) box12442_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box12442_4_gram17_run (by decide +kernel)

private def box12442_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_4_gram16_right.bind (run row12442Orientation.signs 5 0x51a7b9a46194a964a564))).map Grid.toRows)
private def box12442_4_gram18_run0 : Option (Grid 12) := box12442_4_gram18_run0Rows.map Grid.ofRows
private theorem box12442_4_gram18_run0_eq : (box12442_4_gram16_right.bind (run row12442Orientation.signs 5 0x51a7b9a46194a964a564)) = box12442_4_gram18_run0 := by decide +kernel

private theorem box12442_4_gram18_run : box12442_4_gram16_right.bind (run row12442Orientation.signs 5 0x51a7b9a46194a964a564) = box12442_4_gram18_run0 :=
  box12442_4_gram18_run0_eq

private def box12442_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_4_gram18_run0 0 0 5 6 (88303735957384) false).map Grid.toRows)
private def box12442_4_gram18_left : Option (Grid 12) := box12442_4_gram18_leftRows.map Grid.ofRows
private theorem box12442_4_gram18_left_eq : splitChild? row12442Orientation.signs box12442_4_gram18_run0 0 0 5 6 (88303735957384) false = box12442_4_gram18_left := by decide +kernel

private def box12442_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_4_gram18_run0 0 0 5 6 (88303735957384) true).map Grid.toRows)
private def box12442_4_gram18_right : Option (Grid 12) := box12442_4_gram18_rightRows.map Grid.ofRows
private theorem box12442_4_gram18_right_eq : splitChild? row12442Orientation.signs box12442_4_gram18_run0 0 0 5 6 (88303735957384) true = box12442_4_gram18_right := by decide +kernel

private def box12442_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_4_gram18_left.bind (run row12442Orientation.signs 32 0x2165a1949164516461522130321021765164615276a121305164615232412130516461523241213051646152324121305164615232412130516461523241213051643241213061949172324121304320a254324140314320426597a4403142b6a5967465b265))).map Grid.toRows)
private def box12442_4_gram19_run0 : Option (Grid 12) := box12442_4_gram19_run0Rows.map Grid.ofRows
private theorem box12442_4_gram19_run0_eq : (box12442_4_gram18_left.bind (run row12442Orientation.signs 32 0x2165a1949164516461522130321021765164615276a121305164615232412130516461523241213051646152324121305164615232412130516461523241213051643241213061949172324121304320a254324140314320426597a4403142b6a5967465b265)) = box12442_4_gram19_run0 := by decide +kernel

private def box12442_4_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_4_gram19_run0.bind (run row12442Orientation.signs 19 0x2165a1949164516461522130321021765164615276a121305164615232412130516461523241))).map Grid.toRows)
private def box12442_4_gram19_run32 : Option (Grid 12) := box12442_4_gram19_run32Rows.map Grid.ofRows
private theorem box12442_4_gram19_run32_eq : (box12442_4_gram19_run0.bind (run row12442Orientation.signs 19 0x2165a1949164516461522130321021765164615276a121305164615232412130516461523241)) = box12442_4_gram19_run32 := by decide +kernel

private theorem box12442_4_gram19_run : box12442_4_gram18_left.bind (run row12442Orientation.signs 51 0x2165a1949164516461522130321021765164615276a121305164615232412130516461523241213051646152324121305164615232412130516461523241213051643241213061949172324121304320a254324140314320426597a4403142b6a5967465b265) = box12442_4_gram19_run32 :=
  run_from_eq row12442Orientation.signs 32 19 0x2165a1949164516461522130321021765164615276a121305164615232412130516461523241213051646152324121305164615232412130516461523241213051643241213061949172324121304320a254324140314320426597a4403142b6a5967465b265 box12442_4_gram19_run0_eq (box12442_4_gram19_run32_eq)

private def box12442_4_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_4_gram19_run32 0 0 4 6 (-76570603285807) false).map Grid.toRows)
private def box12442_4_gram19_left : Option (Grid 12) := box12442_4_gram19_leftRows.map Grid.ofRows
private theorem box12442_4_gram19_left_eq : splitChild? row12442Orientation.signs box12442_4_gram19_run32 0 0 4 6 (-76570603285807) false = box12442_4_gram19_left := by decide +kernel

private def box12442_4_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_4_gram19_run32 0 0 4 6 (-76570603285807) true).map Grid.toRows)
private def box12442_4_gram19_right : Option (Grid 12) := box12442_4_gram19_rightRows.map Grid.ofRows
private theorem box12442_4_gram19_right_eq : splitChild? row12442Orientation.signs box12442_4_gram19_run32 0 0 4 6 (-76570603285807) true = box12442_4_gram19_right := by decide +kernel

private def box12442_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_4_gram19_left.bind (run row12442Orientation.signs 6 0x419691646154516221303210))).map Grid.toRows)
private def box12442_4_gram20_run0 : Option (Grid 12) := box12442_4_gram20_run0Rows.map Grid.ofRows
private theorem box12442_4_gram20_run0_eq : (box12442_4_gram19_left.bind (run row12442Orientation.signs 6 0x419691646154516221303210)) = box12442_4_gram20_run0 := by decide +kernel

private theorem box12442_4_gram20_run : box12442_4_gram19_left.bind (run row12442Orientation.signs 6 0x419691646154516221303210) = box12442_4_gram20_run0 :=
  box12442_4_gram20_run0_eq

def box12442_4_gram20 : Tree 12 := .close 6 0x419691646154516221303210
private theorem box12442_4_gram20_checked : box12442_4_gram20.checkToFrom row12442Orientation.signs (fun _ => false) box12442_4_gram19_left = true :=
  Tree.checkToFrom_close_eq box12442_4_gram20_run (by decide +kernel)

private def box12442_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_4_gram19_right.bind (run row12442Orientation.signs 15 0x32a993b8b39892b6b96595a4b964a964a564b3a2a372a271a26121303210))).map Grid.toRows)
private def box12442_4_gram21_run0 : Option (Grid 12) := box12442_4_gram21_run0Rows.map Grid.ofRows
private theorem box12442_4_gram21_run0_eq : (box12442_4_gram19_right.bind (run row12442Orientation.signs 15 0x32a993b8b39892b6b96595a4b964a964a564b3a2a372a271a26121303210)) = box12442_4_gram21_run0 := by decide +kernel

private theorem box12442_4_gram21_run : box12442_4_gram19_right.bind (run row12442Orientation.signs 15 0x32a993b8b39892b6b96595a4b964a964a564b3a2a372a271a26121303210) = box12442_4_gram21_run0 :=
  box12442_4_gram21_run0_eq

def box12442_4_gram21 : Tree 12 := .close 15 0x32a993b8b39892b6b96595a4b964a964a564b3a2a372a271a26121303210
private theorem box12442_4_gram21_checked : box12442_4_gram21.checkToFrom row12442Orientation.signs (fun _ => false) box12442_4_gram19_right = true :=
  Tree.checkToFrom_close_eq box12442_4_gram21_run (by decide +kernel)

def box12442_4_gram19 : Tree 12 := .split 51 0x2165a1949164516461522130321021765164615276a121305164615232412130516461523241213051646152324121305164615232412130516461523241213051643241213061949172324121304320a254324140314320426597a4403142b6a5967465b265 4 6 (-76570603285807) box12442_4_gram20 box12442_4_gram21
private theorem box12442_4_gram19_checked : box12442_4_gram19.checkToFrom row12442Orientation.signs (fun _ => false) box12442_4_gram18_left = true :=
  Tree.checkToFrom_split_eq box12442_4_gram19_run box12442_4_gram19_left_eq box12442_4_gram19_right_eq box12442_4_gram20_checked box12442_4_gram21_checked

private def box12442_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_4_gram18_right.bind (run row12442Orientation.signs 19 0x516261522130321021b6b15261522130321021b661949172b152615251a792b6b265a5645164))).map Grid.toRows)
private def box12442_4_gram22_run0 : Option (Grid 12) := box12442_4_gram22_run0Rows.map Grid.ofRows
private theorem box12442_4_gram22_run0_eq : (box12442_4_gram18_right.bind (run row12442Orientation.signs 19 0x516261522130321021b6b15261522130321021b661949172b152615251a792b6b265a5645164)) = box12442_4_gram22_run0 := by decide +kernel

private theorem box12442_4_gram22_run : box12442_4_gram18_right.bind (run row12442Orientation.signs 19 0x516261522130321021b6b15261522130321021b661949172b152615251a792b6b265a5645164) = box12442_4_gram22_run0 :=
  box12442_4_gram22_run0_eq

def box12442_4_gram22 : Tree 12 := .close 19 0x516261522130321021b6b15261522130321021b661949172b152615251a792b6b265a5645164
private theorem box12442_4_gram22_checked : box12442_4_gram22.checkToFrom row12442Orientation.signs (fun _ => false) box12442_4_gram18_right = true :=
  Tree.checkToFrom_close_eq box12442_4_gram22_run (by decide +kernel)

def box12442_4_gram18 : Tree 12 := .split 5 0x51a7b9a46194a964a564 5 6 (88303735957384) box12442_4_gram19 box12442_4_gram22
private theorem box12442_4_gram18_checked : box12442_4_gram18.checkToFrom row12442Orientation.signs (fun _ => false) box12442_4_gram16_right = true :=
  Tree.checkToFrom_split_eq box12442_4_gram18_run box12442_4_gram18_left_eq box12442_4_gram18_right_eq box12442_4_gram19_checked box12442_4_gram22_checked

def box12442_4_gram16 : Tree 12 := .split 6 0x6194917297a497657465b265 4 6 (-88303735957386) box12442_4_gram17 box12442_4_gram18
private theorem box12442_4_gram16_checked : box12442_4_gram16.checkToFrom row12442Orientation.signs (fun _ => false) box12442_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box12442_4_gram16_run box12442_4_gram16_left_eq box12442_4_gram16_right_eq box12442_4_gram17_checked box12442_4_gram18_checked

def box12442_4_gram12 : Tree 12 := .split 1 0xa964 5 6 (64837470614226) box12442_4_gram13 box12442_4_gram16
private theorem box12442_4_gram12_checked : box12442_4_gram12.checkToFrom row12442Orientation.signs (fun _ => false) box12442_4_gram11_left = true :=
  Tree.checkToFrom_split_eq box12442_4_gram12_run box12442_4_gram12_left_eq box12442_4_gram12_right_eq box12442_4_gram13_checked box12442_4_gram16_checked

private def box12442_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_4_gram11_right.bind (run row12442Orientation.signs 18 0x64a9a96464a9a96464a9a96464a9a96464a9a96464a9a96464a9a96464a9b9a461a4a964))).map Grid.toRows)
private def box12442_4_gram23_run0 : Option (Grid 12) := box12442_4_gram23_run0Rows.map Grid.ofRows
private theorem box12442_4_gram23_run0_eq : (box12442_4_gram11_right.bind (run row12442Orientation.signs 18 0x64a9a96464a9a96464a9a96464a9a96464a9a96464a9a96464a9a96464a9b9a461a4a964)) = box12442_4_gram23_run0 := by decide +kernel

private theorem box12442_4_gram23_run : box12442_4_gram11_right.bind (run row12442Orientation.signs 18 0x64a9a96464a9a96464a9a96464a9a96464a9a96464a9a96464a9a96464a9b9a461a4a964) = box12442_4_gram23_run0 :=
  box12442_4_gram23_run0_eq

private def box12442_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_4_gram23_run0 0 0 5 6 (64837470614226) false).map Grid.toRows)
private def box12442_4_gram23_left : Option (Grid 12) := box12442_4_gram23_leftRows.map Grid.ofRows
private theorem box12442_4_gram23_left_eq : splitChild? row12442Orientation.signs box12442_4_gram23_run0 0 0 5 6 (64837470614226) false = box12442_4_gram23_left := by decide +kernel

private def box12442_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_4_gram23_run0 0 0 5 6 (64837470614226) true).map Grid.toRows)
private def box12442_4_gram23_right : Option (Grid 12) := box12442_4_gram23_rightRows.map Grid.ofRows
private theorem box12442_4_gram23_right_eq : splitChild? row12442Orientation.signs box12442_4_gram23_run0 0 0 5 6 (64837470614226) true = box12442_4_gram23_right := by decide +kernel

private def box12442_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_4_gram23_left.bind (run row12442Orientation.signs 21 0x405250414031432140212130321051a7219792b697a5426597a495a4b964a56465b274a242b6a596b265))).map Grid.toRows)
private def box12442_4_gram24_run0 : Option (Grid 12) := box12442_4_gram24_run0Rows.map Grid.ofRows
private theorem box12442_4_gram24_run0_eq : (box12442_4_gram23_left.bind (run row12442Orientation.signs 21 0x405250414031432140212130321051a7219792b697a5426597a495a4b964a56465b274a242b6a596b265)) = box12442_4_gram24_run0 := by decide +kernel

private theorem box12442_4_gram24_run : box12442_4_gram23_left.bind (run row12442Orientation.signs 21 0x405250414031432140212130321051a7219792b697a5426597a495a4b964a56465b274a242b6a596b265) = box12442_4_gram24_run0 :=
  box12442_4_gram24_run0_eq

def box12442_4_gram24 : Tree 12 := .close 21 0x405250414031432140212130321051a7219792b697a5426597a495a4b964a56465b274a242b6a596b265
private theorem box12442_4_gram24_checked : box12442_4_gram24.checkToFrom row12442Orientation.signs (fun _ => false) box12442_4_gram23_left = true :=
  Tree.checkToFrom_close_eq box12442_4_gram24_run (by decide +kernel)

private def box12442_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_4_gram23_right.bind (run row12442Orientation.signs 24 0x516261522130321021b6b1645164b15261522130321064a921b6b1645164b15261525164615251a7b26551a4a964a564))).map Grid.toRows)
private def box12442_4_gram25_run0 : Option (Grid 12) := box12442_4_gram25_run0Rows.map Grid.ofRows
private theorem box12442_4_gram25_run0_eq : (box12442_4_gram23_right.bind (run row12442Orientation.signs 24 0x516261522130321021b6b1645164b15261522130321064a921b6b1645164b15261525164615251a7b26551a4a964a564)) = box12442_4_gram25_run0 := by decide +kernel

private theorem box12442_4_gram25_run : box12442_4_gram23_right.bind (run row12442Orientation.signs 24 0x516261522130321021b6b1645164b15261522130321064a921b6b1645164b15261525164615251a7b26551a4a964a564) = box12442_4_gram25_run0 :=
  box12442_4_gram25_run0_eq

def box12442_4_gram25 : Tree 12 := .close 24 0x516261522130321021b6b1645164b15261522130321064a921b6b1645164b15261525164615251a7b26551a4a964a564
private theorem box12442_4_gram25_checked : box12442_4_gram25.checkToFrom row12442Orientation.signs (fun _ => false) box12442_4_gram23_right = true :=
  Tree.checkToFrom_close_eq box12442_4_gram25_run (by decide +kernel)

def box12442_4_gram23 : Tree 12 := .split 18 0x64a9a96464a9a96464a9a96464a9a96464a9a96464a9a96464a9a96464a9b9a461a4a964 5 6 (64837470614226) box12442_4_gram24 box12442_4_gram25
private theorem box12442_4_gram23_checked : box12442_4_gram23.checkToFrom row12442Orientation.signs (fun _ => false) box12442_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box12442_4_gram23_run box12442_4_gram23_left_eq box12442_4_gram23_right_eq box12442_4_gram24_checked box12442_4_gram25_checked

def box12442_4_gram11 : Tree 12 := .split 0 0x0 4 6 (-64837470614227) box12442_4_gram12 box12442_4_gram23
private theorem box12442_4_gram11_checked : box12442_4_gram11.checkToFrom row12442Orientation.signs (fun _ => false) box12442_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box12442_4_gram11_run box12442_4_gram11_left_eq box12442_4_gram11_right_eq box12442_4_gram12_checked box12442_4_gram23_checked

private theorem box12442_4_gram26_run : box12442_4_gram10_right.bind (run row12442Orientation.signs 0 0x0) = box12442_4_gram10_right :=
  run_from_zero row12442Orientation.signs 0 box12442_4_gram10_right

private def box12442_4_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_4_gram10_right 0 0 4 6 (-64837470614227) false).map Grid.toRows)
private def box12442_4_gram26_left : Option (Grid 12) := box12442_4_gram26_leftRows.map Grid.ofRows
private theorem box12442_4_gram26_left_eq : splitChild? row12442Orientation.signs box12442_4_gram10_right 0 0 4 6 (-64837470614227) false = box12442_4_gram26_left := by decide +kernel

private def box12442_4_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12442Orientation.signs box12442_4_gram10_right 0 0 4 6 (-64837470614227) true).map Grid.toRows)
private def box12442_4_gram26_right : Option (Grid 12) := box12442_4_gram26_rightRows.map Grid.ofRows
private theorem box12442_4_gram26_right_eq : splitChild? row12442Orientation.signs box12442_4_gram10_right 0 0 4 6 (-64837470614227) true = box12442_4_gram26_right := by decide +kernel

private def box12442_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_4_gram26_left.bind (run row12442Orientation.signs 26 0x7651652121303210517621765162615276a1213032105176619491726152213032106597219797a476a451a7746551a4a964a564))).map Grid.toRows)
private def box12442_4_gram27_run0 : Option (Grid 12) := box12442_4_gram27_run0Rows.map Grid.ofRows
private theorem box12442_4_gram27_run0_eq : (box12442_4_gram26_left.bind (run row12442Orientation.signs 26 0x7651652121303210517621765162615276a1213032105176619491726152213032106597219797a476a451a7746551a4a964a564)) = box12442_4_gram27_run0 := by decide +kernel

private theorem box12442_4_gram27_run : box12442_4_gram26_left.bind (run row12442Orientation.signs 26 0x7651652121303210517621765162615276a1213032105176619491726152213032106597219797a476a451a7746551a4a964a564) = box12442_4_gram27_run0 :=
  box12442_4_gram27_run0_eq

def box12442_4_gram27 : Tree 12 := .close 26 0x7651652121303210517621765162615276a1213032105176619491726152213032106597219797a476a451a7746551a4a964a564
private theorem box12442_4_gram27_checked : box12442_4_gram27.checkToFrom row12442Orientation.signs (fun _ => false) box12442_4_gram26_left = true :=
  Tree.checkToFrom_close_eq box12442_4_gram27_run (by decide +kernel)

private def box12442_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12442_4_gram26_right.bind (run row12442Orientation.signs 20 0x61755162615276212130321065a951a72176a964a56476546152a57164a951a761a451a4a964a564))).map Grid.toRows)
private def box12442_4_gram28_run0 : Option (Grid 12) := box12442_4_gram28_run0Rows.map Grid.ofRows
private theorem box12442_4_gram28_run0_eq : (box12442_4_gram26_right.bind (run row12442Orientation.signs 20 0x61755162615276212130321065a951a72176a964a56476546152a57164a951a761a451a4a964a564)) = box12442_4_gram28_run0 := by decide +kernel

private theorem box12442_4_gram28_run : box12442_4_gram26_right.bind (run row12442Orientation.signs 20 0x61755162615276212130321065a951a72176a964a56476546152a57164a951a761a451a4a964a564) = box12442_4_gram28_run0 :=
  box12442_4_gram28_run0_eq

def box12442_4_gram28 : Tree 12 := .close 20 0x61755162615276212130321065a951a72176a964a56476546152a57164a951a761a451a4a964a564
private theorem box12442_4_gram28_checked : box12442_4_gram28.checkToFrom row12442Orientation.signs (fun _ => false) box12442_4_gram26_right = true :=
  Tree.checkToFrom_close_eq box12442_4_gram28_run (by decide +kernel)

def box12442_4_gram26 : Tree 12 := .split 0 0x0 4 6 (-64837470614227) box12442_4_gram27 box12442_4_gram28
private theorem box12442_4_gram26_checked : box12442_4_gram26.checkToFrom row12442Orientation.signs (fun _ => false) box12442_4_gram10_right = true :=
  Tree.checkToFrom_split_eq box12442_4_gram26_run box12442_4_gram26_left_eq box12442_4_gram26_right_eq box12442_4_gram27_checked box12442_4_gram28_checked

def box12442_4_gram10 : Tree 12 := .split 0 0x0 5 6 (111770001300543) box12442_4_gram11 box12442_4_gram26
private theorem box12442_4_gram10_checked : box12442_4_gram10.checkToFrom row12442Orientation.signs (fun _ => false) box12442_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box12442_4_gram10_run box12442_4_gram10_left_eq box12442_4_gram10_right_eq box12442_4_gram11_checked box12442_4_gram26_checked

def box12442_4_gram0 : Tree 12 := .split 3 0x2130b1a43270 4 6 (-111770001300544) box12442_4_gram1 box12442_4_gram10
private theorem box12442_4_gram0_checked : box12442_4_gram0.checkToFrom row12442Orientation.signs (fun _ => false) box12442_4_start = true :=
  Tree.checkToFrom_split_eq box12442_4_gram0_run box12442_4_gram0_left_eq box12442_4_gram0_right_eq box12442_4_gram1_checked box12442_4_gram10_checked

def box12442_4 : CoherenceTree 12 := .box box12442_4_gram0

theorem box12442_4_checked : box12442_4.withAngles row12442Pattern row12442Orientation.signs row12442Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12442Pattern) (s := row12442Orientation.signs) (cuts := row12442Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box12442_4_gram0)
    box12442_4_start_eq box12442_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
