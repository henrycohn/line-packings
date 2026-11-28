module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30343 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30343_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30343Pattern row30343Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box30343_0_start : Option (Grid 12) := box30343_0_startRows.map Grid.ofRows
private theorem box30343_0_start_eq : (some (angleStart row30343Pattern row30343Cuts (203787883138514, 204157319045446))) = box30343_0_start := by decide +kernel

private def box30343_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_start.bind (run row30343Orientation.signs 11 0x54b174ba6398b397a1b471b4ba74b154749354b17230))).map Grid.toRows)
private def box30343_0_gram0_run0 : Option (Grid 12) := box30343_0_gram0_run0Rows.map Grid.ofRows
private theorem box30343_0_gram0_run0_eq : (box30343_0_start.bind (run row30343Orientation.signs 11 0x54b174ba6398b397a1b471b4ba74b154749354b17230)) = box30343_0_gram0_run0 := by decide +kernel

private theorem box30343_0_gram0_run : box30343_0_start.bind (run row30343Orientation.signs 11 0x54b174ba6398b397a1b471b4ba74b154749354b17230) = box30343_0_gram0_run0 :=
  box30343_0_gram0_run0_eq

private def box30343_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_0_gram0_run0 0 0 1 7 (-78469285966521) false).map Grid.toRows)
private def box30343_0_gram0_left : Option (Grid 12) := box30343_0_gram0_leftRows.map Grid.ofRows
private theorem box30343_0_gram0_left_eq : splitChild? row30343Orientation.signs box30343_0_gram0_run0 0 0 1 7 (-78469285966521) false = box30343_0_gram0_left := by decide +kernel

private def box30343_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_0_gram0_run0 0 0 1 7 (-78469285966521) true).map Grid.toRows)
private def box30343_0_gram0_right : Option (Grid 12) := box30343_0_gram0_rightRows.map Grid.ofRows
private theorem box30343_0_gram0_right_eq : splitChild? row30343Orientation.signs box30343_0_gram0_run0 0 0 1 7 (-78469285966521) true = box30343_0_gram0_right := by decide +kernel

private theorem box30343_0_gram1_run : box30343_0_gram0_left.bind (run row30343Orientation.signs 0 0x0) = box30343_0_gram0_left :=
  run_from_zero row30343Orientation.signs 0 box30343_0_gram0_left

private def box30343_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_0_gram0_left 0 0 1 7 (-139519812843965) false).map Grid.toRows)
private def box30343_0_gram1_left : Option (Grid 12) := box30343_0_gram1_leftRows.map Grid.ofRows
private theorem box30343_0_gram1_left_eq : splitChild? row30343Orientation.signs box30343_0_gram0_left 0 0 1 7 (-139519812843965) false = box30343_0_gram1_left := by decide +kernel

private def box30343_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_0_gram0_left 0 0 1 7 (-139519812843965) true).map Grid.toRows)
private def box30343_0_gram1_right : Option (Grid 12) := box30343_0_gram1_rightRows.map Grid.ofRows
private theorem box30343_0_gram1_right_eq : splitChild? row30343Orientation.signs box30343_0_gram0_left 0 0 1 7 (-139519812843965) true = box30343_0_gram1_right := by decide +kernel

private theorem box30343_0_gram2_run : box30343_0_gram1_left.bind (run row30343Orientation.signs 0 0x0) = box30343_0_gram1_left :=
  run_from_zero row30343Orientation.signs 0 box30343_0_gram1_left

private def box30343_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_0_gram1_left 0 0 4 7 (-68950514683013) false).map Grid.toRows)
private def box30343_0_gram2_left : Option (Grid 12) := box30343_0_gram2_leftRows.map Grid.ofRows
private theorem box30343_0_gram2_left_eq : splitChild? row30343Orientation.signs box30343_0_gram1_left 0 0 4 7 (-68950514683013) false = box30343_0_gram2_left := by decide +kernel

private def box30343_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_0_gram1_left 0 0 4 7 (-68950514683013) true).map Grid.toRows)
private def box30343_0_gram2_right : Option (Grid 12) := box30343_0_gram2_rightRows.map Grid.ofRows
private theorem box30343_0_gram2_right_eq : splitChild? row30343Orientation.signs box30343_0_gram1_left 0 0 4 7 (-68950514683013) true = box30343_0_gram2_right := by decide +kernel

private def box30343_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram2_left.bind (run row30343Orientation.signs 32 0xba7474ba64a9b6a876a892a6a296a9b487b475b4a894b694ba7454b1754174ba76a4ba74b174b154719354b174ba64a964a892a6a9b4a8948794ba74b174b15474baa9b4ba7474baa9b8ba74))).map Grid.toRows)
private def box30343_0_gram3_run0 : Option (Grid 12) := box30343_0_gram3_run0Rows.map Grid.ofRows
private theorem box30343_0_gram3_run0_eq : (box30343_0_gram2_left.bind (run row30343Orientation.signs 32 0xba7474ba64a9b6a876a892a6a296a9b487b475b4a894b694ba7454b1754174ba76a4ba74b174b154719354b174ba64a964a892a6a9b4a8948794ba74b174b15474baa9b4ba7474baa9b8ba74)) = box30343_0_gram3_run0 := by decide +kernel

private def box30343_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram3_run0.bind (run row30343Orientation.signs 6 0xba7474ba64a9b6a876a892a6))).map Grid.toRows)
private def box30343_0_gram3_run32 : Option (Grid 12) := box30343_0_gram3_run32Rows.map Grid.ofRows
private theorem box30343_0_gram3_run32_eq : (box30343_0_gram3_run0.bind (run row30343Orientation.signs 6 0xba7474ba64a9b6a876a892a6)) = box30343_0_gram3_run32 := by decide +kernel

private theorem box30343_0_gram3_run : box30343_0_gram2_left.bind (run row30343Orientation.signs 38 0xba7474ba64a9b6a876a892a6a296a9b487b475b4a894b694ba7454b1754174ba76a4ba74b174b154719354b174ba64a964a892a6a9b4a8948794ba74b174b15474baa9b4ba7474baa9b8ba74) = box30343_0_gram3_run32 :=
  run_from_eq row30343Orientation.signs 32 6 0xba7474ba64a9b6a876a892a6a296a9b487b475b4a894b694ba7454b1754174ba76a4ba74b174b154719354b174ba64a964a892a6a9b4a8948794ba74b174b15474baa9b4ba7474baa9b8ba74 box30343_0_gram3_run0_eq (box30343_0_gram3_run32_eq)

private def box30343_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_0_gram3_run32 0 0 1 7 (-169688193953684) false).map Grid.toRows)
private def box30343_0_gram3_left : Option (Grid 12) := box30343_0_gram3_leftRows.map Grid.ofRows
private theorem box30343_0_gram3_left_eq : splitChild? row30343Orientation.signs box30343_0_gram3_run32 0 0 1 7 (-169688193953684) false = box30343_0_gram3_left := by decide +kernel

private def box30343_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_0_gram3_run32 0 0 1 7 (-169688193953684) true).map Grid.toRows)
private def box30343_0_gram3_right : Option (Grid 12) := box30343_0_gram3_rightRows.map Grid.ofRows
private theorem box30343_0_gram3_right_eq : splitChild? row30343Orientation.signs box30343_0_gram3_run32 0 0 1 7 (-169688193953684) true = box30343_0_gram3_right := by decide +kernel

private def box30343_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram3_left.bind (run row30343Orientation.signs 5 0x754154b775b454717541))).map Grid.toRows)
private def box30343_0_gram4_run0 : Option (Grid 12) := box30343_0_gram4_run0Rows.map Grid.ofRows
private theorem box30343_0_gram4_run0_eq : (box30343_0_gram3_left.bind (run row30343Orientation.signs 5 0x754154b775b454717541)) = box30343_0_gram4_run0 := by decide +kernel

private theorem box30343_0_gram4_run : box30343_0_gram3_left.bind (run row30343Orientation.signs 5 0x754154b775b454717541) = box30343_0_gram4_run0 :=
  box30343_0_gram4_run0_eq

def box30343_0_gram4 : Tree 12 := .close 5 0x754154b775b454717541
private theorem box30343_0_gram4_checked : box30343_0_gram4.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box30343_0_gram4_run (by decide +kernel)

private def box30343_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram3_right.bind (run row30343Orientation.signs 32 0x6582821021ba82b965a8a1b7a5868076a5b485b4a1b481b481a4b254b15460525471425165a8508742b64296b295a5b495b475b4a1b4a8949584b174b154807354717041))).map Grid.toRows)
private def box30343_0_gram5_run0 : Option (Grid 12) := box30343_0_gram5_run0Rows.map Grid.ofRows
private theorem box30343_0_gram5_run0_eq : (box30343_0_gram3_right.bind (run row30343Orientation.signs 32 0x6582821021ba82b965a8a1b7a5868076a5b485b4a1b481b481a4b254b15460525471425165a8508742b64296b295a5b495b475b4a1b4a8949584b174b154807354717041)) = box30343_0_gram5_run0 := by decide +kernel

private def box30343_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram5_run0.bind (run row30343Orientation.signs 2 0x65828210))).map Grid.toRows)
private def box30343_0_gram5_run32 : Option (Grid 12) := box30343_0_gram5_run32Rows.map Grid.ofRows
private theorem box30343_0_gram5_run32_eq : (box30343_0_gram5_run0.bind (run row30343Orientation.signs 2 0x65828210)) = box30343_0_gram5_run32 := by decide +kernel

private theorem box30343_0_gram5_run : box30343_0_gram3_right.bind (run row30343Orientation.signs 34 0x6582821021ba82b965a8a1b7a5868076a5b485b4a1b481b481a4b254b15460525471425165a8508742b64296b295a5b495b475b4a1b4a8949584b174b154807354717041) = box30343_0_gram5_run32 :=
  run_from_eq row30343Orientation.signs 32 2 0x6582821021ba82b965a8a1b7a5868076a5b485b4a1b481b481a4b254b15460525471425165a8508742b64296b295a5b495b475b4a1b4a8949584b174b154807354717041 box30343_0_gram5_run0_eq (box30343_0_gram5_run32_eq)

def box30343_0_gram5 : Tree 12 := .close 34 0x6582821021ba82b965a8a1b7a5868076a5b485b4a1b481b481a4b254b15460525471425165a8508742b64296b295a5b495b475b4a1b4a8949584b174b154807354717041
private theorem box30343_0_gram5_checked : box30343_0_gram5.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box30343_0_gram5_run (by decide +kernel)

def box30343_0_gram3 : Tree 12 := .split 38 0xba7474ba64a9b6a876a892a6a296a9b487b475b4a894b694ba7454b1754174ba76a4ba74b174b154719354b174ba64a964a892a6a9b4a8948794ba74b174b15474baa9b4ba7474baa9b8ba74 1 7 (-169688193953684) box30343_0_gram4 box30343_0_gram5
private theorem box30343_0_gram3_checked : box30343_0_gram3.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box30343_0_gram3_run box30343_0_gram3_left_eq box30343_0_gram3_right_eq box30343_0_gram4_checked box30343_0_gram5_checked

private def box30343_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram2_right.bind (run row30343Orientation.signs 4 0x745154b775b47541))).map Grid.toRows)
private def box30343_0_gram6_run0 : Option (Grid 12) := box30343_0_gram6_run0Rows.map Grid.ofRows
private theorem box30343_0_gram6_run0_eq : (box30343_0_gram2_right.bind (run row30343Orientation.signs 4 0x745154b775b47541)) = box30343_0_gram6_run0 := by decide +kernel

private theorem box30343_0_gram6_run : box30343_0_gram2_right.bind (run row30343Orientation.signs 4 0x745154b775b47541) = box30343_0_gram6_run0 :=
  box30343_0_gram6_run0_eq

def box30343_0_gram6 : Tree 12 := .close 4 0x745154b775b47541
private theorem box30343_0_gram6_checked : box30343_0_gram6.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box30343_0_gram6_run (by decide +kernel)

def box30343_0_gram2 : Tree 12 := .split 0 0x0 4 7 (-68950514683013) box30343_0_gram3 box30343_0_gram6
private theorem box30343_0_gram2_checked : box30343_0_gram2.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box30343_0_gram2_run box30343_0_gram2_left_eq box30343_0_gram2_right_eq box30343_0_gram3_checked box30343_0_gram6_checked

private theorem box30343_0_gram7_run : box30343_0_gram1_right.bind (run row30343Orientation.signs 0 0x0) = box30343_0_gram1_right :=
  run_from_zero row30343Orientation.signs 0 box30343_0_gram1_right

private def box30343_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_0_gram1_right 0 0 4 7 (-68950514683013) false).map Grid.toRows)
private def box30343_0_gram7_left : Option (Grid 12) := box30343_0_gram7_leftRows.map Grid.ofRows
private theorem box30343_0_gram7_left_eq : splitChild? row30343Orientation.signs box30343_0_gram1_right 0 0 4 7 (-68950514683013) false = box30343_0_gram7_left := by decide +kernel

private def box30343_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_0_gram1_right 0 0 4 7 (-68950514683013) true).map Grid.toRows)
private def box30343_0_gram7_right : Option (Grid 12) := box30343_0_gram7_rightRows.map Grid.ofRows
private theorem box30343_0_gram7_right_eq : splitChild? row30343Orientation.signs box30343_0_gram1_right 0 0 4 7 (-68950514683013) true = box30343_0_gram7_right := by decide +kernel

private def box30343_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram7_left.bind (run row30343Orientation.signs 32 0x64a943b8b6a876a853b7b38792a6a296a9b497b487b475b4ba7454b174bab1a4b694ba74b174a17474baba7474baba7474ba64a892a676a4a894ba7474ba64a964a8a9b4a8948794ba7474baa9b4ba7474baa9b84397ba74))).map Grid.toRows)
private def box30343_0_gram8_run0 : Option (Grid 12) := box30343_0_gram8_run0Rows.map Grid.ofRows
private theorem box30343_0_gram8_run0_eq : (box30343_0_gram7_left.bind (run row30343Orientation.signs 32 0x64a943b8b6a876a853b7b38792a6a296a9b497b487b475b4ba7454b174bab1a4b694ba74b174a17474baba7474baba7474ba64a892a676a4a894ba7474ba64a964a8a9b4a8948794ba7474baa9b4ba7474baa9b84397ba74)) = box30343_0_gram8_run0 := by decide +kernel

private def box30343_0_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram8_run0.bind (run row30343Orientation.signs 12 0x64a943b8b6a876a853b7b38792a6a296a9b497b487b475b4))).map Grid.toRows)
private def box30343_0_gram8_run32 : Option (Grid 12) := box30343_0_gram8_run32Rows.map Grid.ofRows
private theorem box30343_0_gram8_run32_eq : (box30343_0_gram8_run0.bind (run row30343Orientation.signs 12 0x64a943b8b6a876a853b7b38792a6a296a9b497b487b475b4)) = box30343_0_gram8_run32 := by decide +kernel

private theorem box30343_0_gram8_run : box30343_0_gram7_left.bind (run row30343Orientation.signs 44 0x64a943b8b6a876a853b7b38792a6a296a9b497b487b475b4ba7454b174bab1a4b694ba74b174a17474baba7474baba7474ba64a892a676a4a894ba7474ba64a964a8a9b4a8948794ba7474baa9b4ba7474baa9b84397ba74) = box30343_0_gram8_run32 :=
  run_from_eq row30343Orientation.signs 32 12 0x64a943b8b6a876a853b7b38792a6a296a9b497b487b475b4ba7454b174bab1a4b694ba74b174a17474baba7474baba7474ba64a892a676a4a894ba7474ba64a964a8a9b4a8948794ba7474baa9b4ba7474baa9b84397ba74 box30343_0_gram8_run0_eq (box30343_0_gram8_run32_eq)

private def box30343_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_0_gram8_run32 0 0 1 7 (-108994549405243) false).map Grid.toRows)
private def box30343_0_gram8_left : Option (Grid 12) := box30343_0_gram8_leftRows.map Grid.ofRows
private theorem box30343_0_gram8_left_eq : splitChild? row30343Orientation.signs box30343_0_gram8_run32 0 0 1 7 (-108994549405243) false = box30343_0_gram8_left := by decide +kernel

private def box30343_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_0_gram8_run32 0 0 1 7 (-108994549405243) true).map Grid.toRows)
private def box30343_0_gram8_right : Option (Grid 12) := box30343_0_gram8_rightRows.map Grid.ofRows
private theorem box30343_0_gram8_right_eq : splitChild? row30343Orientation.signs box30343_0_gram8_run32 0 0 1 7 (-108994549405243) true = box30343_0_gram8_right := by decide +kernel

private def box30343_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram8_left.bind (run row30343Orientation.signs 30 0x432121303120321021ba42b6a1b4b2543254b1545471425153105397319742b6b29595b475b491b4b1545062547165a84296a5b475b49584b1745471))).map Grid.toRows)
private def box30343_0_gram9_run0 : Option (Grid 12) := box30343_0_gram9_run0Rows.map Grid.ofRows
private theorem box30343_0_gram9_run0_eq : (box30343_0_gram8_left.bind (run row30343Orientation.signs 30 0x432121303120321021ba42b6a1b4b2543254b1545471425153105397319742b6b29595b475b491b4b1545062547165a84296a5b475b49584b1745471)) = box30343_0_gram9_run0 := by decide +kernel

private theorem box30343_0_gram9_run : box30343_0_gram8_left.bind (run row30343Orientation.signs 30 0x432121303120321021ba42b6a1b4b2543254b1545471425153105397319742b6b29595b475b491b4b1545062547165a84296a5b475b49584b1745471) = box30343_0_gram9_run0 :=
  box30343_0_gram9_run0_eq

def box30343_0_gram9 : Tree 12 := .close 30 0x432121303120321021ba42b6a1b4b2543254b1545471425153105397319742b6b29595b475b491b4b1545062547165a84296a5b475b49584b1745471
private theorem box30343_0_gram9_checked : box30343_0_gram9.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box30343_0_gram9_run (by decide +kernel)

private def box30343_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram8_right.bind (run row30343Orientation.signs 32 0x50747093405390625062605254714071531065a84076a5b475b453b4607450747093906250626052547190415041403165a853b73197a5b475b49184547175b481b4b1a481a4a894b174a1745471))).map Grid.toRows)
private def box30343_0_gram10_run0 : Option (Grid 12) := box30343_0_gram10_run0Rows.map Grid.ofRows
private theorem box30343_0_gram10_run0_eq : (box30343_0_gram8_right.bind (run row30343Orientation.signs 32 0x50747093405390625062605254714071531065a84076a5b475b453b4607450747093906250626052547190415041403165a853b73197a5b475b49184547175b481b4b1a481a4a894b174a1745471)) = box30343_0_gram10_run0 := by decide +kernel

private def box30343_0_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram10_run0.bind (run row30343Orientation.signs 7 0x5074709340539062506260525471))).map Grid.toRows)
private def box30343_0_gram10_run32 : Option (Grid 12) := box30343_0_gram10_run32Rows.map Grid.ofRows
private theorem box30343_0_gram10_run32_eq : (box30343_0_gram10_run0.bind (run row30343Orientation.signs 7 0x5074709340539062506260525471)) = box30343_0_gram10_run32 := by decide +kernel

private theorem box30343_0_gram10_run : box30343_0_gram8_right.bind (run row30343Orientation.signs 39 0x50747093405390625062605254714071531065a84076a5b475b453b4607450747093906250626052547190415041403165a853b73197a5b475b49184547175b481b4b1a481a4a894b174a1745471) = box30343_0_gram10_run32 :=
  run_from_eq row30343Orientation.signs 32 7 0x50747093405390625062605254714071531065a84076a5b475b453b4607450747093906250626052547190415041403165a853b73197a5b475b49184547175b481b4b1a481a4a894b174a1745471 box30343_0_gram10_run0_eq (box30343_0_gram10_run32_eq)

def box30343_0_gram10 : Tree 12 := .close 39 0x50747093405390625062605254714071531065a84076a5b475b453b4607450747093906250626052547190415041403165a853b73197a5b475b49184547175b481b4b1a481a4a894b174a1745471
private theorem box30343_0_gram10_checked : box30343_0_gram10.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box30343_0_gram10_run (by decide +kernel)

def box30343_0_gram8 : Tree 12 := .split 44 0x64a943b8b6a876a853b7b38792a6a296a9b497b487b475b4ba7454b174bab1a4b694ba74b174a17474baba7474baba7474ba64a892a676a4a894ba7474ba64a964a8a9b4a8948794ba7474baa9b4ba7474baa9b84397ba74 1 7 (-108994549405243) box30343_0_gram9 box30343_0_gram10
private theorem box30343_0_gram8_checked : box30343_0_gram8.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_gram7_left = true :=
  Tree.checkToFrom_split_eq box30343_0_gram8_run box30343_0_gram8_left_eq box30343_0_gram8_right_eq box30343_0_gram9_checked box30343_0_gram10_checked

private def box30343_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram7_right.bind (run row30343Orientation.signs 32 0x75b471b4b154547175b471b4b154547175b471b4b154547175b471b4b154547175b471b4b154547175b471b4b154547171b4b154547175b471b4b154547175b4547175b4547153b775b48073547187b475b4879454717541))).map Grid.toRows)
private def box30343_0_gram11_run0 : Option (Grid 12) := box30343_0_gram11_run0Rows.map Grid.ofRows
private theorem box30343_0_gram11_run0_eq : (box30343_0_gram7_right.bind (run row30343Orientation.signs 32 0x75b471b4b154547175b471b4b154547175b471b4b154547175b471b4b154547175b471b4b154547175b471b4b154547171b4b154547175b471b4b154547175b4547175b4547153b775b48073547187b475b4879454717541)) = box30343_0_gram11_run0 := by decide +kernel

private def box30343_0_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram11_run0.bind (run row30343Orientation.signs 12 0x75b471b4b154547175b471b4b154547175b471b4b1545471))).map Grid.toRows)
private def box30343_0_gram11_run32 : Option (Grid 12) := box30343_0_gram11_run32Rows.map Grid.ofRows
private theorem box30343_0_gram11_run32_eq : (box30343_0_gram11_run0.bind (run row30343Orientation.signs 12 0x75b471b4b154547175b471b4b154547175b471b4b1545471)) = box30343_0_gram11_run32 := by decide +kernel

private theorem box30343_0_gram11_run : box30343_0_gram7_right.bind (run row30343Orientation.signs 44 0x75b471b4b154547175b471b4b154547175b471b4b154547175b471b4b154547175b471b4b154547175b471b4b154547171b4b154547175b471b4b154547175b4547175b4547153b775b48073547187b475b4879454717541) = box30343_0_gram11_run32 :=
  run_from_eq row30343Orientation.signs 32 12 0x75b471b4b154547175b471b4b154547175b471b4b154547175b471b4b154547175b471b4b154547175b471b4b154547171b4b154547175b471b4b154547175b4547175b4547153b775b48073547187b475b4879454717541 box30343_0_gram11_run0_eq (box30343_0_gram11_run32_eq)

private def box30343_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_0_gram11_run32 0 0 4 7 (-41280196378462) false).map Grid.toRows)
private def box30343_0_gram11_left : Option (Grid 12) := box30343_0_gram11_leftRows.map Grid.ofRows
private theorem box30343_0_gram11_left_eq : splitChild? row30343Orientation.signs box30343_0_gram11_run32 0 0 4 7 (-41280196378462) false = box30343_0_gram11_left := by decide +kernel

private def box30343_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_0_gram11_run32 0 0 4 7 (-41280196378462) true).map Grid.toRows)
private def box30343_0_gram11_right : Option (Grid 12) := box30343_0_gram11_rightRows.map Grid.ofRows
private theorem box30343_0_gram11_right_eq : splitChild? row30343Orientation.signs box30343_0_gram11_run32 0 0 4 7 (-41280196378462) true = box30343_0_gram11_right := by decide +kernel

private def box30343_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram11_left.bind (run row30343Orientation.signs 30 0x805480734053506260525471705150414031531043b865a8b3973197b38753875087a586a8b497b487b4a5b475b491b471b4ba74b174b15454717041))).map Grid.toRows)
private def box30343_0_gram12_run0 : Option (Grid 12) := box30343_0_gram12_run0Rows.map Grid.ofRows
private theorem box30343_0_gram12_run0_eq : (box30343_0_gram11_left.bind (run row30343Orientation.signs 30 0x805480734053506260525471705150414031531043b865a8b3973197b38753875087a586a8b497b487b4a5b475b491b471b4ba74b174b15454717041)) = box30343_0_gram12_run0 := by decide +kernel

private theorem box30343_0_gram12_run : box30343_0_gram11_left.bind (run row30343Orientation.signs 30 0x805480734053506260525471705150414031531043b865a8b3973197b38753875087a586a8b497b487b4a5b475b491b471b4ba74b174b15454717041) = box30343_0_gram12_run0 :=
  box30343_0_gram12_run0_eq

def box30343_0_gram12 : Tree 12 := .close 30 0x805480734053506260525471705150414031531043b865a8b3973197b38753875087a586a8b497b487b4a5b475b491b471b4ba74b174b15454717041
private theorem box30343_0_gram12_checked : box30343_0_gram12.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box30343_0_gram12_run (by decide +kernel)

private def box30343_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram11_right.bind (run row30343Orientation.signs 3 0x754154b77541))).map Grid.toRows)
private def box30343_0_gram13_run0 : Option (Grid 12) := box30343_0_gram13_run0Rows.map Grid.ofRows
private theorem box30343_0_gram13_run0_eq : (box30343_0_gram11_right.bind (run row30343Orientation.signs 3 0x754154b77541)) = box30343_0_gram13_run0 := by decide +kernel

private theorem box30343_0_gram13_run : box30343_0_gram11_right.bind (run row30343Orientation.signs 3 0x754154b77541) = box30343_0_gram13_run0 :=
  box30343_0_gram13_run0_eq

def box30343_0_gram13 : Tree 12 := .close 3 0x754154b77541
private theorem box30343_0_gram13_checked : box30343_0_gram13.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box30343_0_gram13_run (by decide +kernel)

def box30343_0_gram11 : Tree 12 := .split 44 0x75b471b4b154547175b471b4b154547175b471b4b154547175b471b4b154547175b471b4b154547175b471b4b154547171b4b154547175b471b4b154547175b4547175b4547153b775b48073547187b475b4879454717541 4 7 (-41280196378462) box30343_0_gram12 box30343_0_gram13
private theorem box30343_0_gram11_checked : box30343_0_gram11.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_gram7_right = true :=
  Tree.checkToFrom_split_eq box30343_0_gram11_run box30343_0_gram11_left_eq box30343_0_gram11_right_eq box30343_0_gram12_checked box30343_0_gram13_checked

def box30343_0_gram7 : Tree 12 := .split 0 0x0 4 7 (-68950514683013) box30343_0_gram8 box30343_0_gram11
private theorem box30343_0_gram7_checked : box30343_0_gram7.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box30343_0_gram7_run box30343_0_gram7_left_eq box30343_0_gram7_right_eq box30343_0_gram8_checked box30343_0_gram11_checked

def box30343_0_gram1 : Tree 12 := .split 0 0x0 1 7 (-139519812843965) box30343_0_gram2 box30343_0_gram7
private theorem box30343_0_gram1_checked : box30343_0_gram1.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box30343_0_gram1_run box30343_0_gram1_left_eq box30343_0_gram1_right_eq box30343_0_gram2_checked box30343_0_gram7_checked

private theorem box30343_0_gram14_run : box30343_0_gram0_right.bind (run row30343Orientation.signs 0 0x0) = box30343_0_gram0_right :=
  run_from_zero row30343Orientation.signs 0 box30343_0_gram0_right

private def box30343_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_0_gram0_right 0 0 1 7 (-18223016882836) false).map Grid.toRows)
private def box30343_0_gram14_left : Option (Grid 12) := box30343_0_gram14_leftRows.map Grid.ofRows
private theorem box30343_0_gram14_left_eq : splitChild? row30343Orientation.signs box30343_0_gram0_right 0 0 1 7 (-18223016882836) false = box30343_0_gram14_left := by decide +kernel

private def box30343_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_0_gram0_right 0 0 1 7 (-18223016882836) true).map Grid.toRows)
private def box30343_0_gram14_right : Option (Grid 12) := box30343_0_gram14_rightRows.map Grid.ofRows
private theorem box30343_0_gram14_right_eq : splitChild? row30343Orientation.signs box30343_0_gram0_right 0 0 1 7 (-18223016882836) true = box30343_0_gram14_right := by decide +kernel

private theorem box30343_0_gram15_run : box30343_0_gram14_left.bind (run row30343Orientation.signs 0 0x0) = box30343_0_gram14_left :=
  run_from_zero row30343Orientation.signs 0 box30343_0_gram14_left

private def box30343_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_0_gram14_left 0 0 4 7 (-68950514683013) false).map Grid.toRows)
private def box30343_0_gram15_left : Option (Grid 12) := box30343_0_gram15_leftRows.map Grid.ofRows
private theorem box30343_0_gram15_left_eq : splitChild? row30343Orientation.signs box30343_0_gram14_left 0 0 4 7 (-68950514683013) false = box30343_0_gram15_left := by decide +kernel

private def box30343_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_0_gram14_left 0 0 4 7 (-68950514683013) true).map Grid.toRows)
private def box30343_0_gram15_right : Option (Grid 12) := box30343_0_gram15_rightRows.map Grid.ofRows
private theorem box30343_0_gram15_right_eq : splitChild? row30343Orientation.signs box30343_0_gram14_left 0 0 4 7 (-68950514683013) true = box30343_0_gram15_right := by decide +kernel

private def box30343_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram15_left.bind (run row30343Orientation.signs 32 0x43b83197b38792a6a296a9b497b487b4b6949184ba7454b174ba64a9b6a864a875b481b4a894ba74b17474ba8794ba7474baa9b4ba7474baa9b84397819787b4ba74))).map Grid.toRows)
private def box30343_0_gram16_run0 : Option (Grid 12) := box30343_0_gram16_run0Rows.map Grid.ofRows
private theorem box30343_0_gram16_run0_eq : (box30343_0_gram15_left.bind (run row30343Orientation.signs 32 0x43b83197b38792a6a296a9b497b487b4b6949184ba7454b174ba64a9b6a864a875b481b4a894ba74b17474ba8794ba7474baa9b4ba7474baa9b84397819787b4ba74)) = box30343_0_gram16_run0 := by decide +kernel

private def box30343_0_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram16_run0.bind (run row30343Orientation.signs 1 0x43b8))).map Grid.toRows)
private def box30343_0_gram16_run32 : Option (Grid 12) := box30343_0_gram16_run32Rows.map Grid.ofRows
private theorem box30343_0_gram16_run32_eq : (box30343_0_gram16_run0.bind (run row30343Orientation.signs 1 0x43b8)) = box30343_0_gram16_run32 := by decide +kernel

private theorem box30343_0_gram16_run : box30343_0_gram15_left.bind (run row30343Orientation.signs 33 0x43b83197b38792a6a296a9b497b487b4b6949184ba7454b174ba64a9b6a864a875b481b4a894ba74b17474ba8794ba7474baa9b4ba7474baa9b84397819787b4ba74) = box30343_0_gram16_run32 :=
  run_from_eq row30343Orientation.signs 32 1 0x43b83197b38792a6a296a9b497b487b4b6949184ba7454b174ba64a9b6a864a875b481b4a894ba74b17474ba8794ba7474baa9b4ba7474baa9b84397819787b4ba74 box30343_0_gram16_run0_eq (box30343_0_gram16_run32_eq)

private def box30343_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_0_gram16_run32 0 0 1 7 (-48346151424679) false).map Grid.toRows)
private def box30343_0_gram16_left : Option (Grid 12) := box30343_0_gram16_leftRows.map Grid.ofRows
private theorem box30343_0_gram16_left_eq : splitChild? row30343Orientation.signs box30343_0_gram16_run32 0 0 1 7 (-48346151424679) false = box30343_0_gram16_left := by decide +kernel

private def box30343_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_0_gram16_run32 0 0 1 7 (-48346151424679) true).map Grid.toRows)
private def box30343_0_gram16_right : Option (Grid 12) := box30343_0_gram16_rightRows.map Grid.ofRows
private theorem box30343_0_gram16_right_eq : splitChild? row30343Orientation.signs box30343_0_gram16_run32 0 0 1 7 (-48346151424679) true = box30343_0_gram16_right := by decide +kernel

private def box30343_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram16_left.bind (run row30343Orientation.signs 4 0x7251904140313197))).map Grid.toRows)
private def box30343_0_gram17_run0 : Option (Grid 12) := box30343_0_gram17_run0Rows.map Grid.ofRows
private theorem box30343_0_gram17_run0_eq : (box30343_0_gram16_left.bind (run row30343Orientation.signs 4 0x7251904140313197)) = box30343_0_gram17_run0 := by decide +kernel

private theorem box30343_0_gram17_run : box30343_0_gram16_left.bind (run row30343Orientation.signs 4 0x7251904140313197) = box30343_0_gram17_run0 :=
  box30343_0_gram17_run0_eq

private def box30343_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_0_gram17_run0 0 0 4 7 (-88335810206884) false).map Grid.toRows)
private def box30343_0_gram17_left : Option (Grid 12) := box30343_0_gram17_leftRows.map Grid.ofRows
private theorem box30343_0_gram17_left_eq : splitChild? row30343Orientation.signs box30343_0_gram17_run0 0 0 4 7 (-88335810206884) false = box30343_0_gram17_left := by decide +kernel

private def box30343_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_0_gram17_run0 0 0 4 7 (-88335810206884) true).map Grid.toRows)
private def box30343_0_gram17_right : Option (Grid 12) := box30343_0_gram17_rightRows.map Grid.ofRows
private theorem box30343_0_gram17_right_eq : splitChild? row30343Orientation.signs box30343_0_gram17_run0 0 0 4 7 (-88335810206884) true = box30343_0_gram17_right := by decide +kernel

private def box30343_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram17_left.bind (run row30343Orientation.signs 26 0x90626052603250419231903140312130321021a993b863b843b865a831b73197b38792a6a296a9b497b487b4a5b4ba74b174a174))).map Grid.toRows)
private def box30343_0_gram18_run0 : Option (Grid 12) := box30343_0_gram18_run0Rows.map Grid.ofRows
private theorem box30343_0_gram18_run0_eq : (box30343_0_gram17_left.bind (run row30343Orientation.signs 26 0x90626052603250419231903140312130321021a993b863b843b865a831b73197b38792a6a296a9b497b487b4a5b4ba74b174a174)) = box30343_0_gram18_run0 := by decide +kernel

private theorem box30343_0_gram18_run : box30343_0_gram17_left.bind (run row30343Orientation.signs 26 0x90626052603250419231903140312130321021a993b863b843b865a831b73197b38792a6a296a9b497b487b4a5b4ba74b174a174) = box30343_0_gram18_run0 :=
  box30343_0_gram18_run0_eq

def box30343_0_gram18 : Tree 12 := .close 26 0x90626052603250419231903140312130321021a993b863b843b865a831b73197b38792a6a296a9b497b487b4a5b4ba74b174a174
private theorem box30343_0_gram18_checked : box30343_0_gram18.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box30343_0_gram18_run (by decide +kernel)

private def box30343_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram17_right.bind (run row30343Orientation.signs 25 0x10939062605260325041923140312130321063b993b843b8b6a865a831972197b387938792a6a296a9b497b487b4a5b4ba74))).map Grid.toRows)
private def box30343_0_gram19_run0 : Option (Grid 12) := box30343_0_gram19_run0Rows.map Grid.ofRows
private theorem box30343_0_gram19_run0_eq : (box30343_0_gram17_right.bind (run row30343Orientation.signs 25 0x10939062605260325041923140312130321063b993b843b8b6a865a831972197b387938792a6a296a9b497b487b4a5b4ba74)) = box30343_0_gram19_run0 := by decide +kernel

private theorem box30343_0_gram19_run : box30343_0_gram17_right.bind (run row30343Orientation.signs 25 0x10939062605260325041923140312130321063b993b843b8b6a865a831972197b387938792a6a296a9b497b487b4a5b4ba74) = box30343_0_gram19_run0 :=
  box30343_0_gram19_run0_eq

def box30343_0_gram19 : Tree 12 := .close 25 0x10939062605260325041923140312130321063b993b843b8b6a865a831972197b387938792a6a296a9b497b487b4a5b4ba74
private theorem box30343_0_gram19_checked : box30343_0_gram19.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box30343_0_gram19_run (by decide +kernel)

def box30343_0_gram17 : Tree 12 := .split 4 0x7251904140313197 4 7 (-88335810206884) box30343_0_gram18 box30343_0_gram19
private theorem box30343_0_gram17_checked : box30343_0_gram17.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_gram16_left = true :=
  Tree.checkToFrom_split_eq box30343_0_gram17_run box30343_0_gram17_left_eq box30343_0_gram17_right_eq box30343_0_gram18_checked box30343_0_gram19_checked

private def box30343_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram16_right.bind (run row30343Orientation.signs 10 0xa962a29192312130321031972197a17472512130))).map Grid.toRows)
private def box30343_0_gram20_run0 : Option (Grid 12) := box30343_0_gram20_run0Rows.map Grid.ofRows
private theorem box30343_0_gram20_run0_eq : (box30343_0_gram16_right.bind (run row30343Orientation.signs 10 0xa962a29192312130321031972197a17472512130)) = box30343_0_gram20_run0 := by decide +kernel

private theorem box30343_0_gram20_run : box30343_0_gram16_right.bind (run row30343Orientation.signs 10 0xa962a29192312130321031972197a17472512130) = box30343_0_gram20_run0 :=
  box30343_0_gram20_run0_eq

def box30343_0_gram20 : Tree 12 := .close 10 0xa962a29192312130321031972197a17472512130
private theorem box30343_0_gram20_checked : box30343_0_gram20.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box30343_0_gram20_run (by decide +kernel)

def box30343_0_gram16 : Tree 12 := .split 33 0x43b83197b38792a6a296a9b497b487b4b6949184ba7454b174ba64a9b6a864a875b481b4a894ba74b17474ba8794ba7474baa9b4ba7474baa9b84397819787b4ba74 1 7 (-48346151424679) box30343_0_gram17 box30343_0_gram20
private theorem box30343_0_gram16_checked : box30343_0_gram16.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_gram15_left = true :=
  Tree.checkToFrom_split_eq box30343_0_gram16_run box30343_0_gram16_left_eq box30343_0_gram16_right_eq box30343_0_gram17_checked box30343_0_gram20_checked

private def box30343_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram15_right.bind (run row30343Orientation.signs 23 0x75b4547175b4547175b4547175b4547175b4547175b4547175b47083547143b853b74397b38787b475b48794ba74))).map Grid.toRows)
private def box30343_0_gram21_run0 : Option (Grid 12) := box30343_0_gram21_run0Rows.map Grid.ofRows
private theorem box30343_0_gram21_run0_eq : (box30343_0_gram15_right.bind (run row30343Orientation.signs 23 0x75b4547175b4547175b4547175b4547175b4547175b4547175b47083547143b853b74397b38787b475b48794ba74)) = box30343_0_gram21_run0 := by decide +kernel

private theorem box30343_0_gram21_run : box30343_0_gram15_right.bind (run row30343Orientation.signs 23 0x75b4547175b4547175b4547175b4547175b4547175b4547175b47083547143b853b74397b38787b475b48794ba74) = box30343_0_gram21_run0 :=
  box30343_0_gram21_run0_eq

private def box30343_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_0_gram21_run0 0 0 1 7 (-48346151424679) false).map Grid.toRows)
private def box30343_0_gram21_left : Option (Grid 12) := box30343_0_gram21_leftRows.map Grid.ofRows
private theorem box30343_0_gram21_left_eq : splitChild? row30343Orientation.signs box30343_0_gram21_run0 0 0 1 7 (-48346151424679) false = box30343_0_gram21_left := by decide +kernel

private def box30343_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_0_gram21_run0 0 0 1 7 (-48346151424679) true).map Grid.toRows)
private def box30343_0_gram21_right : Option (Grid 12) := box30343_0_gram21_rightRows.map Grid.ofRows
private theorem box30343_0_gram21_right_eq : splitChild? row30343Orientation.signs box30343_0_gram21_run0 0 0 1 7 (-48346151424679) true = box30343_0_gram21_right := by decide +kernel

private def box30343_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram21_left.bind (run row30343Orientation.signs 19 0x875353105397508695b485b475b480736052547170515041403165a83197a5b475b491745471))).map Grid.toRows)
private def box30343_0_gram22_run0 : Option (Grid 12) := box30343_0_gram22_run0Rows.map Grid.ofRows
private theorem box30343_0_gram22_run0_eq : (box30343_0_gram21_left.bind (run row30343Orientation.signs 19 0x875353105397508695b485b475b480736052547170515041403165a83197a5b475b491745471)) = box30343_0_gram22_run0 := by decide +kernel

private theorem box30343_0_gram22_run : box30343_0_gram21_left.bind (run row30343Orientation.signs 19 0x875353105397508695b485b475b480736052547170515041403165a83197a5b475b491745471) = box30343_0_gram22_run0 :=
  box30343_0_gram22_run0_eq

def box30343_0_gram22 : Tree 12 := .close 19 0x875353105397508695b485b475b480736052547170515041403165a83197a5b475b491745471
private theorem box30343_0_gram22_checked : box30343_0_gram22.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box30343_0_gram22_run (by decide +kernel)

private def box30343_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram21_right.bind (run row30343Orientation.signs 5 0x75b45471817575b45471))).map Grid.toRows)
private def box30343_0_gram23_run0 : Option (Grid 12) := box30343_0_gram23_run0Rows.map Grid.ofRows
private theorem box30343_0_gram23_run0_eq : (box30343_0_gram21_right.bind (run row30343Orientation.signs 5 0x75b45471817575b45471)) = box30343_0_gram23_run0 := by decide +kernel

private theorem box30343_0_gram23_run : box30343_0_gram21_right.bind (run row30343Orientation.signs 5 0x75b45471817575b45471) = box30343_0_gram23_run0 :=
  box30343_0_gram23_run0_eq

private def box30343_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_0_gram23_run0 0 0 4 7 (-41280196378462) false).map Grid.toRows)
private def box30343_0_gram23_left : Option (Grid 12) := box30343_0_gram23_leftRows.map Grid.ofRows
private theorem box30343_0_gram23_left_eq : splitChild? row30343Orientation.signs box30343_0_gram23_run0 0 0 4 7 (-41280196378462) false = box30343_0_gram23_left := by decide +kernel

private def box30343_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_0_gram23_run0 0 0 4 7 (-41280196378462) true).map Grid.toRows)
private def box30343_0_gram23_right : Option (Grid 12) := box30343_0_gram23_rightRows.map Grid.ofRows
private theorem box30343_0_gram23_right_eq : splitChild? row30343Orientation.signs box30343_0_gram23_run0 0 0 4 7 (-41280196378462) true = box30343_0_gram23_right := by decide +kernel

private def box30343_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram23_left.bind (run row30343Orientation.signs 19 0x7054709390625062605290415041403193b843b865a8b3973197b387a8b497b487b4a5b4ba74))).map Grid.toRows)
private def box30343_0_gram24_run0 : Option (Grid 12) := box30343_0_gram24_run0Rows.map Grid.ofRows
private theorem box30343_0_gram24_run0_eq : (box30343_0_gram23_left.bind (run row30343Orientation.signs 19 0x7054709390625062605290415041403193b843b865a8b3973197b387a8b497b487b4a5b4ba74)) = box30343_0_gram24_run0 := by decide +kernel

private theorem box30343_0_gram24_run : box30343_0_gram23_left.bind (run row30343Orientation.signs 19 0x7054709390625062605290415041403193b843b865a8b3973197b387a8b497b487b4a5b4ba74) = box30343_0_gram24_run0 :=
  box30343_0_gram24_run0_eq

def box30343_0_gram24 : Tree 12 := .close 19 0x7054709390625062605290415041403193b843b865a8b3973197b387a8b497b487b4a5b4ba74
private theorem box30343_0_gram24_checked : box30343_0_gram24.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box30343_0_gram24_run (by decide +kernel)

private def box30343_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram23_right.bind (run row30343Orientation.signs 19 0x807370438071407170515041403143b8b3974397319797b487b475b481b4b1749174b1545471))).map Grid.toRows)
private def box30343_0_gram25_run0 : Option (Grid 12) := box30343_0_gram25_run0Rows.map Grid.ofRows
private theorem box30343_0_gram25_run0_eq : (box30343_0_gram23_right.bind (run row30343Orientation.signs 19 0x807370438071407170515041403143b8b3974397319797b487b475b481b4b1749174b1545471)) = box30343_0_gram25_run0 := by decide +kernel

private theorem box30343_0_gram25_run : box30343_0_gram23_right.bind (run row30343Orientation.signs 19 0x807370438071407170515041403143b8b3974397319797b487b475b481b4b1749174b1545471) = box30343_0_gram25_run0 :=
  box30343_0_gram25_run0_eq

def box30343_0_gram25 : Tree 12 := .close 19 0x807370438071407170515041403143b8b3974397319797b487b475b481b4b1749174b1545471
private theorem box30343_0_gram25_checked : box30343_0_gram25.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box30343_0_gram25_run (by decide +kernel)

def box30343_0_gram23 : Tree 12 := .split 5 0x75b45471817575b45471 4 7 (-41280196378462) box30343_0_gram24 box30343_0_gram25
private theorem box30343_0_gram23_checked : box30343_0_gram23.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_gram21_right = true :=
  Tree.checkToFrom_split_eq box30343_0_gram23_run box30343_0_gram23_left_eq box30343_0_gram23_right_eq box30343_0_gram24_checked box30343_0_gram25_checked

def box30343_0_gram21 : Tree 12 := .split 23 0x75b4547175b4547175b4547175b4547175b4547175b4547175b47083547143b853b74397b38787b475b48794ba74 1 7 (-48346151424679) box30343_0_gram22 box30343_0_gram23
private theorem box30343_0_gram21_checked : box30343_0_gram21.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_gram15_right = true :=
  Tree.checkToFrom_split_eq box30343_0_gram21_run box30343_0_gram21_left_eq box30343_0_gram21_right_eq box30343_0_gram22_checked box30343_0_gram23_checked

def box30343_0_gram15 : Tree 12 := .split 0 0x0 4 7 (-68950514683013) box30343_0_gram16 box30343_0_gram21
private theorem box30343_0_gram15_checked : box30343_0_gram15.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box30343_0_gram15_run box30343_0_gram15_left_eq box30343_0_gram15_right_eq box30343_0_gram16_checked box30343_0_gram21_checked

private def box30343_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram14_right.bind (run row30343Orientation.signs 16 0x74b154b1502121303210b174719374b121303210b17474b121303210319775b4))).map Grid.toRows)
private def box30343_0_gram26_run0 : Option (Grid 12) := box30343_0_gram26_run0Rows.map Grid.ofRows
private theorem box30343_0_gram26_run0_eq : (box30343_0_gram14_right.bind (run row30343Orientation.signs 16 0x74b154b1502121303210b174719374b121303210b17474b121303210319775b4)) = box30343_0_gram26_run0 := by decide +kernel

private theorem box30343_0_gram26_run : box30343_0_gram14_right.bind (run row30343Orientation.signs 16 0x74b154b1502121303210b174719374b121303210b17474b121303210319775b4) = box30343_0_gram26_run0 :=
  box30343_0_gram26_run0_eq

private def box30343_0_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_0_gram26_run0 0 0 4 7 (-57132845986316) false).map Grid.toRows)
private def box30343_0_gram26_left : Option (Grid 12) := box30343_0_gram26_leftRows.map Grid.ofRows
private theorem box30343_0_gram26_left_eq : splitChild? row30343Orientation.signs box30343_0_gram26_run0 0 0 4 7 (-57132845986316) false = box30343_0_gram26_left := by decide +kernel

private def box30343_0_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_0_gram26_run0 0 0 4 7 (-57132845986316) true).map Grid.toRows)
private def box30343_0_gram26_right : Option (Grid 12) := box30343_0_gram26_rightRows.map Grid.ofRows
private theorem box30343_0_gram26_right_eq : splitChild? row30343Orientation.signs box30343_0_gram26_run0 0 0 4 7 (-57132845986316) true = box30343_0_gram26_right := by decide +kernel

private def box30343_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram26_left.bind (run row30343Orientation.signs 31 0x613063203120321021ba61a9a296a9b49184ba74b174a174605274b1a9719271725165a8a8b497b4a5b475b491b481b471b481a461a4ba74b174a1745471))).map Grid.toRows)
private def box30343_0_gram27_run0 : Option (Grid 12) := box30343_0_gram27_run0Rows.map Grid.ofRows
private theorem box30343_0_gram27_run0_eq : (box30343_0_gram26_left.bind (run row30343Orientation.signs 31 0x613063203120321021ba61a9a296a9b49184ba74b174a174605274b1a9719271725165a8a8b497b4a5b475b491b481b471b481a461a4ba74b174a1745471)) = box30343_0_gram27_run0 := by decide +kernel

private theorem box30343_0_gram27_run : box30343_0_gram26_left.bind (run row30343Orientation.signs 31 0x613063203120321021ba61a9a296a9b49184ba74b174a174605274b1a9719271725165a8a8b497b4a5b475b491b481b471b481a461a4ba74b174a1745471) = box30343_0_gram27_run0 :=
  box30343_0_gram27_run0_eq

def box30343_0_gram27 : Tree 12 := .close 31 0x613063203120321021ba61a9a296a9b49184ba74b174a174605274b1a9719271725165a8a8b497b4a5b475b491b481b471b481a461a4ba74b174a1745471
private theorem box30343_0_gram27_checked : box30343_0_gram27.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_gram26_left = true :=
  Tree.checkToFrom_close_eq box30343_0_gram27_run (by decide +kernel)

private def box30343_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram26_right.bind (run row30343Orientation.signs 18 0xb091903175b490847083807354b1403181b943b8b3973197b38797b487b48794ba74b174))).map Grid.toRows)
private def box30343_0_gram28_run0 : Option (Grid 12) := box30343_0_gram28_run0Rows.map Grid.ofRows
private theorem box30343_0_gram28_run0_eq : (box30343_0_gram26_right.bind (run row30343Orientation.signs 18 0xb091903175b490847083807354b1403181b943b8b3973197b38797b487b48794ba74b174)) = box30343_0_gram28_run0 := by decide +kernel

private theorem box30343_0_gram28_run : box30343_0_gram26_right.bind (run row30343Orientation.signs 18 0xb091903175b490847083807354b1403181b943b8b3973197b38797b487b48794ba74b174) = box30343_0_gram28_run0 :=
  box30343_0_gram28_run0_eq

private def box30343_0_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_0_gram28_run0 0 0 1 7 (8513589480293) false).map Grid.toRows)
private def box30343_0_gram28_left : Option (Grid 12) := box30343_0_gram28_leftRows.map Grid.ofRows
private theorem box30343_0_gram28_left_eq : splitChild? row30343Orientation.signs box30343_0_gram28_run0 0 0 1 7 (8513589480293) false = box30343_0_gram28_left := by decide +kernel

private def box30343_0_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_0_gram28_run0 0 0 1 7 (8513589480293) true).map Grid.toRows)
private def box30343_0_gram28_right : Option (Grid 12) := box30343_0_gram28_rightRows.map Grid.ofRows
private theorem box30343_0_gram28_right_eq : splitChild? row30343Orientation.signs box30343_0_gram28_run0 0 0 1 7 (8513589480293) true = box30343_0_gram28_right := by decide +kernel

private def box30343_0_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram28_left.bind (run row30343Orientation.signs 23 0x6052652065a860a8a085a5b4a0b450b4b08480735471705175b450b4b0435471b051a04175b4a1b4b17454714071))).map Grid.toRows)
private def box30343_0_gram29_run0 : Option (Grid 12) := box30343_0_gram29_run0Rows.map Grid.ofRows
private theorem box30343_0_gram29_run0_eq : (box30343_0_gram28_left.bind (run row30343Orientation.signs 23 0x6052652065a860a8a085a5b4a0b450b4b08480735471705175b450b4b0435471b051a04175b4a1b4b17454714071)) = box30343_0_gram29_run0 := by decide +kernel

private theorem box30343_0_gram29_run : box30343_0_gram28_left.bind (run row30343Orientation.signs 23 0x6052652065a860a8a085a5b4a0b450b4b08480735471705175b450b4b0435471b051a04175b4a1b4b17454714071) = box30343_0_gram29_run0 :=
  box30343_0_gram29_run0_eq

def box30343_0_gram29 : Tree 12 := .close 23 0x6052652065a860a8a085a5b4a0b450b4b08480735471705175b450b4b0435471b051a04175b4a1b4b17454714071
private theorem box30343_0_gram29_checked : box30343_0_gram29.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_gram28_left = true :=
  Tree.checkToFrom_close_eq box30343_0_gram29_run (by decide +kernel)

private def box30343_0_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram28_right.bind (run row30343Orientation.signs 11 0x92717251a97154717193918454b1ba7181b4b174a174))).map Grid.toRows)
private def box30343_0_gram30_run0 : Option (Grid 12) := box30343_0_gram30_run0Rows.map Grid.ofRows
private theorem box30343_0_gram30_run0_eq : (box30343_0_gram28_right.bind (run row30343Orientation.signs 11 0x92717251a97154717193918454b1ba7181b4b174a174)) = box30343_0_gram30_run0 := by decide +kernel

private theorem box30343_0_gram30_run : box30343_0_gram28_right.bind (run row30343Orientation.signs 11 0x92717251a97154717193918454b1ba7181b4b174a174) = box30343_0_gram30_run0 :=
  box30343_0_gram30_run0_eq

private def box30343_0_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_0_gram30_run0 0 0 4 7 (-35371362030113) false).map Grid.toRows)
private def box30343_0_gram30_left : Option (Grid 12) := box30343_0_gram30_leftRows.map Grid.ofRows
private theorem box30343_0_gram30_left_eq : splitChild? row30343Orientation.signs box30343_0_gram30_run0 0 0 4 7 (-35371362030113) false = box30343_0_gram30_left := by decide +kernel

private def box30343_0_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_0_gram30_run0 0 0 4 7 (-35371362030113) true).map Grid.toRows)
private def box30343_0_gram30_right : Option (Grid 12) := box30343_0_gram30_rightRows.map Grid.ofRows
private theorem box30343_0_gram30_right_eq : splitChild? row30343Orientation.signs box30343_0_gram30_run0 0 0 4 7 (-35371362030113) true = box30343_0_gram30_right := by decide +kernel

private def box30343_0_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram30_left.bind (run row30343Orientation.signs 9 0x312021a9319792a6a296a9b497b4ba74a174))).map Grid.toRows)
private def box30343_0_gram31_run0 : Option (Grid 12) := box30343_0_gram31_run0Rows.map Grid.ofRows
private theorem box30343_0_gram31_run0_eq : (box30343_0_gram30_left.bind (run row30343Orientation.signs 9 0x312021a9319792a6a296a9b497b4ba74a174)) = box30343_0_gram31_run0 := by decide +kernel

private theorem box30343_0_gram31_run : box30343_0_gram30_left.bind (run row30343Orientation.signs 9 0x312021a9319792a6a296a9b497b4ba74a174) = box30343_0_gram31_run0 :=
  box30343_0_gram31_run0_eq

def box30343_0_gram31 : Tree 12 := .close 9 0x312021a9319792a6a296a9b497b4ba74a174
private theorem box30343_0_gram31_checked : box30343_0_gram31.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_gram30_left = true :=
  Tree.checkToFrom_close_eq box30343_0_gram31_run (by decide +kernel)

private def box30343_0_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_0_gram30_right.bind (run row30343Orientation.signs 31 0x932121b0321021a9319792a6a296a9b49184b084b17471938073b0437043a97192714071b051705143b8b39772b597b487b475b481b4ba74b17450744071))).map Grid.toRows)
private def box30343_0_gram32_run0 : Option (Grid 12) := box30343_0_gram32_run0Rows.map Grid.ofRows
private theorem box30343_0_gram32_run0_eq : (box30343_0_gram30_right.bind (run row30343Orientation.signs 31 0x932121b0321021a9319792a6a296a9b49184b084b17471938073b0437043a97192714071b051705143b8b39772b597b487b475b481b4ba74b17450744071)) = box30343_0_gram32_run0 := by decide +kernel

private theorem box30343_0_gram32_run : box30343_0_gram30_right.bind (run row30343Orientation.signs 31 0x932121b0321021a9319792a6a296a9b49184b084b17471938073b0437043a97192714071b051705143b8b39772b597b487b475b481b4ba74b17450744071) = box30343_0_gram32_run0 :=
  box30343_0_gram32_run0_eq

def box30343_0_gram32 : Tree 12 := .close 31 0x932121b0321021a9319792a6a296a9b49184b084b17471938073b0437043a97192714071b051705143b8b39772b597b487b475b481b4ba74b17450744071
private theorem box30343_0_gram32_checked : box30343_0_gram32.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_gram30_right = true :=
  Tree.checkToFrom_close_eq box30343_0_gram32_run (by decide +kernel)

def box30343_0_gram30 : Tree 12 := .split 11 0x92717251a97154717193918454b1ba7181b4b174a174 4 7 (-35371362030113) box30343_0_gram31 box30343_0_gram32
private theorem box30343_0_gram30_checked : box30343_0_gram30.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_gram28_right = true :=
  Tree.checkToFrom_split_eq box30343_0_gram30_run box30343_0_gram30_left_eq box30343_0_gram30_right_eq box30343_0_gram31_checked box30343_0_gram32_checked

def box30343_0_gram28 : Tree 12 := .split 18 0xb091903175b490847083807354b1403181b943b8b3973197b38797b487b48794ba74b174 1 7 (8513589480293) box30343_0_gram29 box30343_0_gram30
private theorem box30343_0_gram28_checked : box30343_0_gram28.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_gram26_right = true :=
  Tree.checkToFrom_split_eq box30343_0_gram28_run box30343_0_gram28_left_eq box30343_0_gram28_right_eq box30343_0_gram29_checked box30343_0_gram30_checked

def box30343_0_gram26 : Tree 12 := .split 16 0x74b154b1502121303210b174719374b121303210b17474b121303210319775b4 4 7 (-57132845986316) box30343_0_gram27 box30343_0_gram28
private theorem box30343_0_gram26_checked : box30343_0_gram26.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box30343_0_gram26_run box30343_0_gram26_left_eq box30343_0_gram26_right_eq box30343_0_gram27_checked box30343_0_gram28_checked

def box30343_0_gram14 : Tree 12 := .split 0 0x0 1 7 (-18223016882836) box30343_0_gram15 box30343_0_gram26
private theorem box30343_0_gram14_checked : box30343_0_gram14.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box30343_0_gram14_run box30343_0_gram14_left_eq box30343_0_gram14_right_eq box30343_0_gram15_checked box30343_0_gram26_checked

def box30343_0_gram0 : Tree 12 := .split 11 0x54b174ba6398b397a1b471b4ba74b154749354b17230 1 7 (-78469285966521) box30343_0_gram1 box30343_0_gram14
private theorem box30343_0_gram0_checked : box30343_0_gram0.checkToFrom row30343Orientation.signs (fun _ => false) box30343_0_start = true :=
  Tree.checkToFrom_split_eq box30343_0_gram0_run box30343_0_gram0_left_eq box30343_0_gram0_right_eq box30343_0_gram1_checked box30343_0_gram14_checked

def box30343_0 : CoherenceTree 12 := .box box30343_0_gram0

theorem box30343_0_checked : box30343_0.withAngles row30343Pattern row30343Orientation.signs row30343Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30343Pattern) (s := row30343Orientation.signs) (cuts := row30343Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box30343_0_gram0)
    box30343_0_start_eq box30343_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
