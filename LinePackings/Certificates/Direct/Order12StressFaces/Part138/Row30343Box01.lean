module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30343 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30343_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30343Pattern row30343Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box30343_1_start : Option (Grid 12) := box30343_1_startRows.map Grid.ofRows
private theorem box30343_1_start_eq : (some (angleStart row30343Pattern row30343Cuts (204157319045446, 204526754952379))) = box30343_1_start := by decide +kernel

private def box30343_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_start.bind (run row30343Orientation.signs 9 0x719354b174ba6398b397ba86a1b471b47230))).map Grid.toRows)
private def box30343_1_gram0_run0 : Option (Grid 12) := box30343_1_gram0_run0Rows.map Grid.ofRows
private theorem box30343_1_gram0_run0_eq : (box30343_1_start.bind (run row30343Orientation.signs 9 0x719354b174ba6398b397ba86a1b471b47230)) = box30343_1_gram0_run0 := by decide +kernel

private theorem box30343_1_gram0_run : box30343_1_start.bind (run row30343Orientation.signs 9 0x719354b174ba6398b397ba86a1b471b47230) = box30343_1_gram0_run0 :=
  box30343_1_gram0_run0_eq

private def box30343_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_1_gram0_run0 0 0 1 7 (-77176324505737) false).map Grid.toRows)
private def box30343_1_gram0_left : Option (Grid 12) := box30343_1_gram0_leftRows.map Grid.ofRows
private theorem box30343_1_gram0_left_eq : splitChild? row30343Orientation.signs box30343_1_gram0_run0 0 0 1 7 (-77176324505737) false = box30343_1_gram0_left := by decide +kernel

private def box30343_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_1_gram0_run0 0 0 1 7 (-77176324505737) true).map Grid.toRows)
private def box30343_1_gram0_right : Option (Grid 12) := box30343_1_gram0_rightRows.map Grid.ofRows
private theorem box30343_1_gram0_right_eq : splitChild? row30343Orientation.signs box30343_1_gram0_run0 0 0 1 7 (-77176324505737) true = box30343_1_gram0_right := by decide +kernel

private theorem box30343_1_gram1_run : box30343_1_gram0_left.bind (run row30343Orientation.signs 0 0x0) = box30343_1_gram0_left :=
  run_from_zero row30343Orientation.signs 0 box30343_1_gram0_left

private def box30343_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_1_gram0_left 0 0 1 7 (-138403636588031) false).map Grid.toRows)
private def box30343_1_gram1_left : Option (Grid 12) := box30343_1_gram1_leftRows.map Grid.ofRows
private theorem box30343_1_gram1_left_eq : splitChild? row30343Orientation.signs box30343_1_gram0_left 0 0 1 7 (-138403636588031) false = box30343_1_gram1_left := by decide +kernel

private def box30343_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_1_gram0_left 0 0 1 7 (-138403636588031) true).map Grid.toRows)
private def box30343_1_gram1_right : Option (Grid 12) := box30343_1_gram1_rightRows.map Grid.ofRows
private theorem box30343_1_gram1_right_eq : splitChild? row30343Orientation.signs box30343_1_gram0_left 0 0 1 7 (-138403636588031) true = box30343_1_gram1_right := by decide +kernel

private theorem box30343_1_gram2_run : box30343_1_gram1_left.bind (run row30343Orientation.signs 0 0x0) = box30343_1_gram1_left :=
  run_from_zero row30343Orientation.signs 0 box30343_1_gram1_left

private def box30343_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_1_gram1_left 0 0 4 7 (-69308594030137) false).map Grid.toRows)
private def box30343_1_gram2_left : Option (Grid 12) := box30343_1_gram2_leftRows.map Grid.ofRows
private theorem box30343_1_gram2_left_eq : splitChild? row30343Orientation.signs box30343_1_gram1_left 0 0 4 7 (-69308594030137) false = box30343_1_gram2_left := by decide +kernel

private def box30343_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_1_gram1_left 0 0 4 7 (-69308594030137) true).map Grid.toRows)
private def box30343_1_gram2_right : Option (Grid 12) := box30343_1_gram2_rightRows.map Grid.ofRows
private theorem box30343_1_gram2_right_eq : splitChild? row30343Orientation.signs box30343_1_gram1_left 0 0 4 7 (-69308594030137) true = box30343_1_gram2_right := by decide +kernel

private def box30343_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram2_left.bind (run row30343Orientation.signs 32 0x64a9b6a876a892a6a296a9b487b475b4ba7454b1754174ba76a4ba74b174b15454b174ba64a964a8a8948794ba74b17474ba92a6a9b4ba74b1545471754174baa9b8ba74))).map Grid.toRows)
private def box30343_1_gram3_run0 : Option (Grid 12) := box30343_1_gram3_run0Rows.map Grid.ofRows
private theorem box30343_1_gram3_run0_eq : (box30343_1_gram2_left.bind (run row30343Orientation.signs 32 0x64a9b6a876a892a6a296a9b487b475b4ba7454b1754174ba76a4ba74b174b15454b174ba64a964a8a8948794ba74b17474ba92a6a9b4ba74b1545471754174baa9b8ba74)) = box30343_1_gram3_run0 := by decide +kernel

private def box30343_1_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram3_run0.bind (run row30343Orientation.signs 2 0x64a9b6a8))).map Grid.toRows)
private def box30343_1_gram3_run32 : Option (Grid 12) := box30343_1_gram3_run32Rows.map Grid.ofRows
private theorem box30343_1_gram3_run32_eq : (box30343_1_gram3_run0.bind (run row30343Orientation.signs 2 0x64a9b6a8)) = box30343_1_gram3_run32 := by decide +kernel

private theorem box30343_1_gram3_run : box30343_1_gram2_left.bind (run row30343Orientation.signs 34 0x64a9b6a876a892a6a296a9b487b475b4ba7454b1754174ba76a4ba74b174b15454b174ba64a964a8a8948794ba74b17474ba92a6a9b4ba74b1545471754174baa9b8ba74) = box30343_1_gram3_run32 :=
  run_from_eq row30343Orientation.signs 32 2 0x64a9b6a876a892a6a296a9b487b475b4ba7454b1754174ba76a4ba74b174b15454b174ba64a964a8a8948794ba74b17474ba92a6a9b4ba74b1545471754174baa9b8ba74 box30343_1_gram3_run0_eq (box30343_1_gram3_run32_eq)

private def box30343_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_1_gram3_run32 0 0 1 7 (-168584655265623) false).map Grid.toRows)
private def box30343_1_gram3_left : Option (Grid 12) := box30343_1_gram3_leftRows.map Grid.ofRows
private theorem box30343_1_gram3_left_eq : splitChild? row30343Orientation.signs box30343_1_gram3_run32 0 0 1 7 (-168584655265623) false = box30343_1_gram3_left := by decide +kernel

private def box30343_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_1_gram3_run32 0 0 1 7 (-168584655265623) true).map Grid.toRows)
private def box30343_1_gram3_right : Option (Grid 12) := box30343_1_gram3_rightRows.map Grid.ofRows
private theorem box30343_1_gram3_right_eq : splitChild? row30343Orientation.signs box30343_1_gram3_run32 0 0 1 7 (-168584655265623) true = box30343_1_gram3_right := by decide +kernel

private def box30343_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram3_left.bind (run row30343Orientation.signs 5 0x745154b775b454717541))).map Grid.toRows)
private def box30343_1_gram4_run0 : Option (Grid 12) := box30343_1_gram4_run0Rows.map Grid.ofRows
private theorem box30343_1_gram4_run0_eq : (box30343_1_gram3_left.bind (run row30343Orientation.signs 5 0x745154b775b454717541)) = box30343_1_gram4_run0 := by decide +kernel

private theorem box30343_1_gram4_run : box30343_1_gram3_left.bind (run row30343Orientation.signs 5 0x745154b775b454717541) = box30343_1_gram4_run0 :=
  box30343_1_gram4_run0_eq

def box30343_1_gram4 : Tree 12 := .close 5 0x745154b775b454717541
private theorem box30343_1_gram4_checked : box30343_1_gram4.checkToFrom row30343Orientation.signs (fun _ => false) box30343_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box30343_1_gram4_run (by decide +kernel)

private def box30343_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram3_right.bind (run row30343Orientation.signs 32 0x42b8429892a682a6a285a5b485b4b25454714251821021ba82b942b6a586807675b4a1b481b481a4b254b15460525471425165a8a1b7508742b64296b295a5b495b475b4a1b4a894b6949584b174b15454717041))).map Grid.toRows)
private def box30343_1_gram5_run0 : Option (Grid 12) := box30343_1_gram5_run0Rows.map Grid.ofRows
private theorem box30343_1_gram5_run0_eq : (box30343_1_gram3_right.bind (run row30343Orientation.signs 32 0x42b8429892a682a6a285a5b485b4b25454714251821021ba82b942b6a586807675b4a1b481b481a4b254b15460525471425165a8a1b7508742b64296b295a5b495b475b4a1b4a894b6949584b174b15454717041)) = box30343_1_gram5_run0 := by decide +kernel

private def box30343_1_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram5_run0.bind (run row30343Orientation.signs 10 0x42b8429892a682a6a285a5b485b4b25454714251))).map Grid.toRows)
private def box30343_1_gram5_run32 : Option (Grid 12) := box30343_1_gram5_run32Rows.map Grid.ofRows
private theorem box30343_1_gram5_run32_eq : (box30343_1_gram5_run0.bind (run row30343Orientation.signs 10 0x42b8429892a682a6a285a5b485b4b25454714251)) = box30343_1_gram5_run32 := by decide +kernel

private theorem box30343_1_gram5_run : box30343_1_gram3_right.bind (run row30343Orientation.signs 42 0x42b8429892a682a6a285a5b485b4b25454714251821021ba82b942b6a586807675b4a1b481b481a4b254b15460525471425165a8a1b7508742b64296b295a5b495b475b4a1b4a894b6949584b174b15454717041) = box30343_1_gram5_run32 :=
  run_from_eq row30343Orientation.signs 32 10 0x42b8429892a682a6a285a5b485b4b25454714251821021ba82b942b6a586807675b4a1b481b481a4b254b15460525471425165a8a1b7508742b64296b295a5b495b475b4a1b4a894b6949584b174b15454717041 box30343_1_gram5_run0_eq (box30343_1_gram5_run32_eq)

def box30343_1_gram5 : Tree 12 := .close 42 0x42b8429892a682a6a285a5b485b4b25454714251821021ba82b942b6a586807675b4a1b481b481a4b254b15460525471425165a8a1b7508742b64296b295a5b495b475b4a1b4a894b6949584b174b15454717041
private theorem box30343_1_gram5_checked : box30343_1_gram5.checkToFrom row30343Orientation.signs (fun _ => false) box30343_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box30343_1_gram5_run (by decide +kernel)

def box30343_1_gram3 : Tree 12 := .split 34 0x64a9b6a876a892a6a296a9b487b475b4ba7454b1754174ba76a4ba74b174b15454b174ba64a964a8a8948794ba74b17474ba92a6a9b4ba74b1545471754174baa9b8ba74 1 7 (-168584655265623) box30343_1_gram4 box30343_1_gram5
private theorem box30343_1_gram3_checked : box30343_1_gram3.checkToFrom row30343Orientation.signs (fun _ => false) box30343_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box30343_1_gram3_run box30343_1_gram3_left_eq box30343_1_gram3_right_eq box30343_1_gram4_checked box30343_1_gram5_checked

private def box30343_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram2_right.bind (run row30343Orientation.signs 4 0x745154b775b47541))).map Grid.toRows)
private def box30343_1_gram6_run0 : Option (Grid 12) := box30343_1_gram6_run0Rows.map Grid.ofRows
private theorem box30343_1_gram6_run0_eq : (box30343_1_gram2_right.bind (run row30343Orientation.signs 4 0x745154b775b47541)) = box30343_1_gram6_run0 := by decide +kernel

private theorem box30343_1_gram6_run : box30343_1_gram2_right.bind (run row30343Orientation.signs 4 0x745154b775b47541) = box30343_1_gram6_run0 :=
  box30343_1_gram6_run0_eq

def box30343_1_gram6 : Tree 12 := .close 4 0x745154b775b47541
private theorem box30343_1_gram6_checked : box30343_1_gram6.checkToFrom row30343Orientation.signs (fun _ => false) box30343_1_gram2_right = true :=
  Tree.checkToFrom_close_eq box30343_1_gram6_run (by decide +kernel)

def box30343_1_gram2 : Tree 12 := .split 0 0x0 4 7 (-69308594030137) box30343_1_gram3 box30343_1_gram6
private theorem box30343_1_gram2_checked : box30343_1_gram2.checkToFrom row30343Orientation.signs (fun _ => false) box30343_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box30343_1_gram2_run box30343_1_gram2_left_eq box30343_1_gram2_right_eq box30343_1_gram3_checked box30343_1_gram6_checked

private theorem box30343_1_gram7_run : box30343_1_gram1_right.bind (run row30343Orientation.signs 0 0x0) = box30343_1_gram1_right :=
  run_from_zero row30343Orientation.signs 0 box30343_1_gram1_right

private def box30343_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_1_gram1_right 0 0 4 7 (-69308594030137) false).map Grid.toRows)
private def box30343_1_gram7_left : Option (Grid 12) := box30343_1_gram7_leftRows.map Grid.ofRows
private theorem box30343_1_gram7_left_eq : splitChild? row30343Orientation.signs box30343_1_gram1_right 0 0 4 7 (-69308594030137) false = box30343_1_gram7_left := by decide +kernel

private def box30343_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_1_gram1_right 0 0 4 7 (-69308594030137) true).map Grid.toRows)
private def box30343_1_gram7_right : Option (Grid 12) := box30343_1_gram7_rightRows.map Grid.ofRows
private theorem box30343_1_gram7_right_eq : splitChild? row30343Orientation.signs box30343_1_gram1_right 0 0 4 7 (-69308594030137) true = box30343_1_gram7_right := by decide +kernel

private def box30343_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram7_left.bind (run row30343Orientation.signs 32 0x63b843b8b6a876a8b38792a6a29697b487b481a4a894b69474ba64a9a9b476a4ba74a17474ba64a853b792a6a8948794ba7474ba64a9a9b4ba7474baa9b8439775b461a4ba74b374a174))).map Grid.toRows)
private def box30343_1_gram8_run0 : Option (Grid 12) := box30343_1_gram8_run0Rows.map Grid.ofRows
private theorem box30343_1_gram8_run0_eq : (box30343_1_gram7_left.bind (run row30343Orientation.signs 32 0x63b843b8b6a876a8b38792a6a29697b487b481a4a894b69474ba64a9a9b476a4ba74a17474ba64a853b792a6a8948794ba7474ba64a9a9b4ba7474baa9b8439775b461a4ba74b374a174)) = box30343_1_gram8_run0 := by decide +kernel

private def box30343_1_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram8_run0.bind (run row30343Orientation.signs 5 0x63b843b8b6a876a8b387))).map Grid.toRows)
private def box30343_1_gram8_run32 : Option (Grid 12) := box30343_1_gram8_run32Rows.map Grid.ofRows
private theorem box30343_1_gram8_run32_eq : (box30343_1_gram8_run0.bind (run row30343Orientation.signs 5 0x63b843b8b6a876a8b387)) = box30343_1_gram8_run32 := by decide +kernel

private theorem box30343_1_gram8_run : box30343_1_gram7_left.bind (run row30343Orientation.signs 37 0x63b843b8b6a876a8b38792a6a29697b487b481a4a894b69474ba64a9a9b476a4ba74a17474ba64a853b792a6a8948794ba7474ba64a9a9b4ba7474baa9b8439775b461a4ba74b374a174) = box30343_1_gram8_run32 :=
  run_from_eq row30343Orientation.signs 32 5 0x63b843b8b6a876a8b38792a6a29697b487b481a4a894b69474ba64a9a9b476a4ba74a17474ba64a853b792a6a8948794ba7474ba64a9a9b4ba7474baa9b8439775b461a4ba74b374a174 box30343_1_gram8_run0_eq (box30343_1_gram8_run32_eq)

private def box30343_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_1_gram8_run32 0 0 1 7 (-107789980546884) false).map Grid.toRows)
private def box30343_1_gram8_left : Option (Grid 12) := box30343_1_gram8_leftRows.map Grid.ofRows
private theorem box30343_1_gram8_left_eq : splitChild? row30343Orientation.signs box30343_1_gram8_run32 0 0 1 7 (-107789980546884) false = box30343_1_gram8_left := by decide +kernel

private def box30343_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_1_gram8_run32 0 0 1 7 (-107789980546884) true).map Grid.toRows)
private def box30343_1_gram8_right : Option (Grid 12) := box30343_1_gram8_rightRows.map Grid.ofRows
private theorem box30343_1_gram8_right_eq : splitChild? row30343Orientation.signs box30343_1_gram8_run32 0 0 1 7 (-107789980546884) true = box30343_1_gram8_right := by decide +kernel

private def box30343_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram8_left.bind (run row30343Orientation.signs 32 0x4032324142314031432121303120321021ba319742b69184b2543254b1545471425153105397319742b6b29595b475b481b49584b1545062547165a84296a5b475b4b174a1745471))).map Grid.toRows)
private def box30343_1_gram9_run0 : Option (Grid 12) := box30343_1_gram9_run0Rows.map Grid.ofRows
private theorem box30343_1_gram9_run0_eq : (box30343_1_gram8_left.bind (run row30343Orientation.signs 32 0x4032324142314031432121303120321021ba319742b69184b2543254b1545471425153105397319742b6b29595b475b481b49584b1545062547165a84296a5b475b4b174a1745471)) = box30343_1_gram9_run0 := by decide +kernel

private def box30343_1_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram9_run0.bind (run row30343Orientation.signs 4 0x4032324142314031))).map Grid.toRows)
private def box30343_1_gram9_run32 : Option (Grid 12) := box30343_1_gram9_run32Rows.map Grid.ofRows
private theorem box30343_1_gram9_run32_eq : (box30343_1_gram9_run0.bind (run row30343Orientation.signs 4 0x4032324142314031)) = box30343_1_gram9_run32 := by decide +kernel

private theorem box30343_1_gram9_run : box30343_1_gram8_left.bind (run row30343Orientation.signs 36 0x4032324142314031432121303120321021ba319742b69184b2543254b1545471425153105397319742b6b29595b475b481b49584b1545062547165a84296a5b475b4b174a1745471) = box30343_1_gram9_run32 :=
  run_from_eq row30343Orientation.signs 32 4 0x4032324142314031432121303120321021ba319742b69184b2543254b1545471425153105397319742b6b29595b475b481b49584b1545062547165a84296a5b475b4b174a1745471 box30343_1_gram9_run0_eq (box30343_1_gram9_run32_eq)

def box30343_1_gram9 : Tree 12 := .close 36 0x4032324142314031432121303120321021ba319742b69184b2543254b1545471425153105397319742b6b29595b475b481b49584b1545062547165a84296a5b475b4b174a1745471
private theorem box30343_1_gram9_checked : box30343_1_gram9.checkToFrom row30343Orientation.signs (fun _ => false) box30343_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box30343_1_gram9_run (by decide +kernel)

private def box30343_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram8_right.bind (run row30343Orientation.signs 32 0x40b550b4b07470647083b07350626052769164715471407180615041613065a880764076a5b475b460747093906260525471504165a8a5b475b47091547190414031319775b491845471639775b481b4b1a481a4b174a17461745471))).map Grid.toRows)
private def box30343_1_gram10_run0 : Option (Grid 12) := box30343_1_gram10_run0Rows.map Grid.ofRows
private theorem box30343_1_gram10_run0_eq : (box30343_1_gram8_right.bind (run row30343Orientation.signs 32 0x40b550b4b07470647083b07350626052769164715471407180615041613065a880764076a5b475b460747093906260525471504165a8a5b475b47091547190414031319775b491845471639775b481b4b1a481a4b174a17461745471)) = box30343_1_gram10_run0 := by decide +kernel

private def box30343_1_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram10_run0.bind (run row30343Orientation.signs 14 0x40b550b4b07470647083b07350626052769164715471407180615041))).map Grid.toRows)
private def box30343_1_gram10_run32 : Option (Grid 12) := box30343_1_gram10_run32Rows.map Grid.ofRows
private theorem box30343_1_gram10_run32_eq : (box30343_1_gram10_run0.bind (run row30343Orientation.signs 14 0x40b550b4b07470647083b07350626052769164715471407180615041)) = box30343_1_gram10_run32 := by decide +kernel

private theorem box30343_1_gram10_run : box30343_1_gram8_right.bind (run row30343Orientation.signs 46 0x40b550b4b07470647083b07350626052769164715471407180615041613065a880764076a5b475b460747093906260525471504165a8a5b475b47091547190414031319775b491845471639775b481b4b1a481a4b174a17461745471) = box30343_1_gram10_run32 :=
  run_from_eq row30343Orientation.signs 32 14 0x40b550b4b07470647083b07350626052769164715471407180615041613065a880764076a5b475b460747093906260525471504165a8a5b475b47091547190414031319775b491845471639775b481b4b1a481a4b174a17461745471 box30343_1_gram10_run0_eq (box30343_1_gram10_run32_eq)

def box30343_1_gram10 : Tree 12 := .close 46 0x40b550b4b07470647083b07350626052769164715471407180615041613065a880764076a5b475b460747093906260525471504165a8a5b475b47091547190414031319775b491845471639775b481b4b1a481a4b174a17461745471
private theorem box30343_1_gram10_checked : box30343_1_gram10.checkToFrom row30343Orientation.signs (fun _ => false) box30343_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box30343_1_gram10_run (by decide +kernel)

def box30343_1_gram8 : Tree 12 := .split 37 0x63b843b8b6a876a8b38792a6a29697b487b481a4a894b69474ba64a9a9b476a4ba74a17474ba64a853b792a6a8948794ba7474ba64a9a9b4ba7474baa9b8439775b461a4ba74b374a174 1 7 (-107789980546884) box30343_1_gram9 box30343_1_gram10
private theorem box30343_1_gram8_checked : box30343_1_gram8.checkToFrom row30343Orientation.signs (fun _ => false) box30343_1_gram7_left = true :=
  Tree.checkToFrom_split_eq box30343_1_gram8_run box30343_1_gram8_left_eq box30343_1_gram8_right_eq box30343_1_gram9_checked box30343_1_gram10_checked

private def box30343_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram7_right.bind (run row30343Orientation.signs 17 0x75b4547175b4547175b4547175b45471807353b74397b38787b475b4879454717541))).map Grid.toRows)
private def box30343_1_gram11_run0 : Option (Grid 12) := box30343_1_gram11_run0Rows.map Grid.ofRows
private theorem box30343_1_gram11_run0_eq : (box30343_1_gram7_right.bind (run row30343Orientation.signs 17 0x75b4547175b4547175b4547175b45471807353b74397b38787b475b4879454717541)) = box30343_1_gram11_run0 := by decide +kernel

private theorem box30343_1_gram11_run : box30343_1_gram7_right.bind (run row30343Orientation.signs 17 0x75b4547175b4547175b4547175b45471807353b74397b38787b475b4879454717541) = box30343_1_gram11_run0 :=
  box30343_1_gram11_run0_eq

private def box30343_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_1_gram11_run0 0 0 1 7 (-107789980546884) false).map Grid.toRows)
private def box30343_1_gram11_left : Option (Grid 12) := box30343_1_gram11_leftRows.map Grid.ofRows
private theorem box30343_1_gram11_left_eq : splitChild? row30343Orientation.signs box30343_1_gram11_run0 0 0 1 7 (-107789980546884) false = box30343_1_gram11_left := by decide +kernel

private def box30343_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_1_gram11_run0 0 0 1 7 (-107789980546884) true).map Grid.toRows)
private def box30343_1_gram11_right : Option (Grid 12) := box30343_1_gram11_rightRows.map Grid.ofRows
private theorem box30343_1_gram11_right_eq : splitChild? row30343Orientation.signs box30343_1_gram11_run0 0 0 1 7 (-107789980546884) true = box30343_1_gram11_right := by decide +kernel

private def box30343_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram11_left.bind (run row30343Orientation.signs 7 0x754154b774b575b4547174517541))).map Grid.toRows)
private def box30343_1_gram12_run0 : Option (Grid 12) := box30343_1_gram12_run0Rows.map Grid.ofRows
private theorem box30343_1_gram12_run0_eq : (box30343_1_gram11_left.bind (run row30343Orientation.signs 7 0x754154b774b575b4547174517541)) = box30343_1_gram12_run0 := by decide +kernel

private theorem box30343_1_gram12_run : box30343_1_gram11_left.bind (run row30343Orientation.signs 7 0x754154b774b575b4547174517541) = box30343_1_gram12_run0 :=
  box30343_1_gram12_run0_eq

def box30343_1_gram12 : Tree 12 := .close 7 0x754154b774b575b4547174517541
private theorem box30343_1_gram12_checked : box30343_1_gram12.checkToFrom row30343Orientation.signs (fun _ => false) box30343_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box30343_1_gram12_run (by decide +kernel)

private def box30343_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram11_right.bind (run row30343Orientation.signs 32 0x7584758385738753547153105397319797b487b485b475b49184507474b1408154717041403143b8b397319797b475b481b4b174b15474b1547181b975b491b4b174b1545471))).map Grid.toRows)
private def box30343_1_gram13_run0 : Option (Grid 12) := box30343_1_gram13_run0Rows.map Grid.ofRows
private theorem box30343_1_gram13_run0_eq : (box30343_1_gram11_right.bind (run row30343Orientation.signs 32 0x7584758385738753547153105397319797b487b485b475b49184507474b1408154717041403143b8b397319797b475b481b4b174b15474b1547181b975b491b4b174b1545471)) = box30343_1_gram13_run0 := by decide +kernel

private def box30343_1_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram13_run0.bind (run row30343Orientation.signs 3 0x758475838573))).map Grid.toRows)
private def box30343_1_gram13_run32 : Option (Grid 12) := box30343_1_gram13_run32Rows.map Grid.ofRows
private theorem box30343_1_gram13_run32_eq : (box30343_1_gram13_run0.bind (run row30343Orientation.signs 3 0x758475838573)) = box30343_1_gram13_run32 := by decide +kernel

private theorem box30343_1_gram13_run : box30343_1_gram11_right.bind (run row30343Orientation.signs 35 0x7584758385738753547153105397319797b487b485b475b49184507474b1408154717041403143b8b397319797b475b481b4b174b15474b1547181b975b491b4b174b1545471) = box30343_1_gram13_run32 :=
  run_from_eq row30343Orientation.signs 32 3 0x7584758385738753547153105397319797b487b485b475b49184507474b1408154717041403143b8b397319797b475b481b4b174b15474b1547181b975b491b4b174b1545471 box30343_1_gram13_run0_eq (box30343_1_gram13_run32_eq)

def box30343_1_gram13 : Tree 12 := .close 35 0x7584758385738753547153105397319797b487b485b475b49184507474b1408154717041403143b8b397319797b475b481b4b174b15474b1547181b975b491b4b174b1545471
private theorem box30343_1_gram13_checked : box30343_1_gram13.checkToFrom row30343Orientation.signs (fun _ => false) box30343_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box30343_1_gram13_run (by decide +kernel)

def box30343_1_gram11 : Tree 12 := .split 17 0x75b4547175b4547175b4547175b45471807353b74397b38787b475b4879454717541 1 7 (-107789980546884) box30343_1_gram12 box30343_1_gram13
private theorem box30343_1_gram11_checked : box30343_1_gram11.checkToFrom row30343Orientation.signs (fun _ => false) box30343_1_gram7_right = true :=
  Tree.checkToFrom_split_eq box30343_1_gram11_run box30343_1_gram11_left_eq box30343_1_gram11_right_eq box30343_1_gram12_checked box30343_1_gram13_checked

def box30343_1_gram7 : Tree 12 := .split 0 0x0 4 7 (-69308594030137) box30343_1_gram8 box30343_1_gram11
private theorem box30343_1_gram7_checked : box30343_1_gram7.checkToFrom row30343Orientation.signs (fun _ => false) box30343_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box30343_1_gram7_run box30343_1_gram7_left_eq box30343_1_gram7_right_eq box30343_1_gram8_checked box30343_1_gram11_checked

def box30343_1_gram1 : Tree 12 := .split 0 0x0 1 7 (-138403636588031) box30343_1_gram2 box30343_1_gram7
private theorem box30343_1_gram1_checked : box30343_1_gram1.checkToFrom row30343Orientation.signs (fun _ => false) box30343_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box30343_1_gram1_run box30343_1_gram1_left_eq box30343_1_gram1_right_eq box30343_1_gram2_checked box30343_1_gram7_checked

private theorem box30343_1_gram14_run : box30343_1_gram0_right.bind (run row30343Orientation.signs 0 0x0) = box30343_1_gram0_right :=
  run_from_zero row30343Orientation.signs 0 box30343_1_gram0_right

private def box30343_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_1_gram0_right 0 0 1 7 (-16815796497717) false).map Grid.toRows)
private def box30343_1_gram14_left : Option (Grid 12) := box30343_1_gram14_leftRows.map Grid.ofRows
private theorem box30343_1_gram14_left_eq : splitChild? row30343Orientation.signs box30343_1_gram0_right 0 0 1 7 (-16815796497717) false = box30343_1_gram14_left := by decide +kernel

private def box30343_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_1_gram0_right 0 0 1 7 (-16815796497717) true).map Grid.toRows)
private def box30343_1_gram14_right : Option (Grid 12) := box30343_1_gram14_rightRows.map Grid.ofRows
private theorem box30343_1_gram14_right_eq : splitChild? row30343Orientation.signs box30343_1_gram0_right 0 0 1 7 (-16815796497717) true = box30343_1_gram14_right := by decide +kernel

private theorem box30343_1_gram15_run : box30343_1_gram14_left.bind (run row30343Orientation.signs 0 0x0) = box30343_1_gram14_left :=
  run_from_zero row30343Orientation.signs 0 box30343_1_gram14_left

private def box30343_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_1_gram14_left 0 0 4 7 (-69308594030137) false).map Grid.toRows)
private def box30343_1_gram15_left : Option (Grid 12) := box30343_1_gram15_leftRows.map Grid.ofRows
private theorem box30343_1_gram15_left_eq : splitChild? row30343Orientation.signs box30343_1_gram14_left 0 0 4 7 (-69308594030137) false = box30343_1_gram15_left := by decide +kernel

private def box30343_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_1_gram14_left 0 0 4 7 (-69308594030137) true).map Grid.toRows)
private def box30343_1_gram15_right : Option (Grid 12) := box30343_1_gram15_rightRows.map Grid.ofRows
private theorem box30343_1_gram15_right_eq : splitChild? row30343Orientation.signs box30343_1_gram14_left 0 0 4 7 (-69308594030137) true = box30343_1_gram15_right := by decide +kernel

private def box30343_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram15_left.bind (run row30343Orientation.signs 32 0x43b865a831972197b38792a6a296a9b497b487b4a5b4a894ba7454b17251213074ba63b83197b38792a675b4b6949184ba7474ba64a964a8a9b497b487b481b4a894ba74b17474baba7474baa9b48794ba74a97174ba4397819797b487b4ba74a174))).map Grid.toRows)
private def box30343_1_gram16_run0 : Option (Grid 12) := box30343_1_gram16_run0Rows.map Grid.ofRows
private theorem box30343_1_gram16_run0_eq : (box30343_1_gram15_left.bind (run row30343Orientation.signs 32 0x43b865a831972197b38792a6a296a9b497b487b4a5b4a894ba7454b17251213074ba63b83197b38792a675b4b6949184ba7474ba64a964a8a9b497b487b481b4a894ba74b17474baba7474baa9b48794ba74a97174ba4397819797b487b4ba74a174)) = box30343_1_gram16_run0 := by decide +kernel

private def box30343_1_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram16_run0.bind (run row30343Orientation.signs 17 0x43b865a831972197b38792a6a296a9b497b487b4a5b4a894ba7454b17251213074ba))).map Grid.toRows)
private def box30343_1_gram16_run32 : Option (Grid 12) := box30343_1_gram16_run32Rows.map Grid.ofRows
private theorem box30343_1_gram16_run32_eq : (box30343_1_gram16_run0.bind (run row30343Orientation.signs 17 0x43b865a831972197b38792a6a296a9b497b487b4a5b4a894ba7454b17251213074ba)) = box30343_1_gram16_run32 := by decide +kernel

private theorem box30343_1_gram16_run : box30343_1_gram15_left.bind (run row30343Orientation.signs 49 0x43b865a831972197b38792a6a296a9b497b487b4a5b4a894ba7454b17251213074ba63b83197b38792a675b4b6949184ba7474ba64a964a8a9b497b487b481b4a894ba74b17474baba7474baa9b48794ba74a97174ba4397819797b487b4ba74a174) = box30343_1_gram16_run32 :=
  run_from_eq row30343Orientation.signs 32 17 0x43b865a831972197b38792a6a296a9b497b487b4a5b4a894ba7454b17251213074ba63b83197b38792a675b4b6949184ba7474ba64a964a8a9b497b487b481b4a894ba74b17474baba7474baa9b48794ba74a97174ba4397819797b487b4ba74a174 box30343_1_gram16_run0_eq (box30343_1_gram16_run32_eq)

private def box30343_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_1_gram16_run32 0 0 1 7 (-46996060501727) false).map Grid.toRows)
private def box30343_1_gram16_left : Option (Grid 12) := box30343_1_gram16_leftRows.map Grid.ofRows
private theorem box30343_1_gram16_left_eq : splitChild? row30343Orientation.signs box30343_1_gram16_run32 0 0 1 7 (-46996060501727) false = box30343_1_gram16_left := by decide +kernel

private def box30343_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_1_gram16_run32 0 0 1 7 (-46996060501727) true).map Grid.toRows)
private def box30343_1_gram16_right : Option (Grid 12) := box30343_1_gram16_rightRows.map Grid.ofRows
private theorem box30343_1_gram16_right_eq : splitChild? row30343Orientation.signs box30343_1_gram16_run32 0 0 1 7 (-46996060501727) true = box30343_1_gram16_right := by decide +kernel

private def box30343_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram16_left.bind (run row30343Orientation.signs 17 0x10979074709390626032923132102193605290415041403132103197219772512130))).map Grid.toRows)
private def box30343_1_gram17_run0 : Option (Grid 12) := box30343_1_gram17_run0Rows.map Grid.ofRows
private theorem box30343_1_gram17_run0_eq : (box30343_1_gram16_left.bind (run row30343Orientation.signs 17 0x10979074709390626032923132102193605290415041403132103197219772512130)) = box30343_1_gram17_run0 := by decide +kernel

private theorem box30343_1_gram17_run : box30343_1_gram16_left.bind (run row30343Orientation.signs 17 0x10979074709390626032923132102193605290415041403132103197219772512130) = box30343_1_gram17_run0 :=
  box30343_1_gram17_run0_eq

def box30343_1_gram17 : Tree 12 := .close 17 0x10979074709390626032923132102193605290415041403132103197219772512130
private theorem box30343_1_gram17_checked : box30343_1_gram17.checkToFrom row30343Orientation.signs (fun _ => false) box30343_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box30343_1_gram17_run (by decide +kernel)

private def box30343_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram16_right.bind (run row30343Orientation.signs 9 0xa962a29192312130321031972197a1747251))).map Grid.toRows)
private def box30343_1_gram18_run0 : Option (Grid 12) := box30343_1_gram18_run0Rows.map Grid.ofRows
private theorem box30343_1_gram18_run0_eq : (box30343_1_gram16_right.bind (run row30343Orientation.signs 9 0xa962a29192312130321031972197a1747251)) = box30343_1_gram18_run0 := by decide +kernel

private theorem box30343_1_gram18_run : box30343_1_gram16_right.bind (run row30343Orientation.signs 9 0xa962a29192312130321031972197a1747251) = box30343_1_gram18_run0 :=
  box30343_1_gram18_run0_eq

def box30343_1_gram18 : Tree 12 := .close 9 0xa962a29192312130321031972197a1747251
private theorem box30343_1_gram18_checked : box30343_1_gram18.checkToFrom row30343Orientation.signs (fun _ => false) box30343_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box30343_1_gram18_run (by decide +kernel)

def box30343_1_gram16 : Tree 12 := .split 49 0x43b865a831972197b38792a6a296a9b497b487b4a5b4a894ba7454b17251213074ba63b83197b38792a675b4b6949184ba7474ba64a964a8a9b497b487b481b4a894ba74b17474baba7474baa9b48794ba74a97174ba4397819797b487b4ba74a174 1 7 (-46996060501727) box30343_1_gram17 box30343_1_gram18
private theorem box30343_1_gram16_checked : box30343_1_gram16.checkToFrom row30343Orientation.signs (fun _ => false) box30343_1_gram15_left = true :=
  Tree.checkToFrom_split_eq box30343_1_gram16_run box30343_1_gram16_left_eq box30343_1_gram16_right_eq box30343_1_gram17_checked box30343_1_gram18_checked

private def box30343_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram15_right.bind (run row30343Orientation.signs 31 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547153b775b4547175b4547175b4547175b4708354b143b84397b38787b48794ba74b174))).map Grid.toRows)
private def box30343_1_gram19_run0 : Option (Grid 12) := box30343_1_gram19_run0Rows.map Grid.ofRows
private theorem box30343_1_gram19_run0_eq : (box30343_1_gram15_right.bind (run row30343Orientation.signs 31 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547153b775b4547175b4547175b4547175b4708354b143b84397b38787b48794ba74b174)) = box30343_1_gram19_run0 := by decide +kernel

private theorem box30343_1_gram19_run : box30343_1_gram15_right.bind (run row30343Orientation.signs 31 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547153b775b4547175b4547175b4547175b4708354b143b84397b38787b48794ba74b174) = box30343_1_gram19_run0 :=
  box30343_1_gram19_run0_eq

private def box30343_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_1_gram19_run0 0 0 1 7 (-46996060501727) false).map Grid.toRows)
private def box30343_1_gram19_left : Option (Grid 12) := box30343_1_gram19_leftRows.map Grid.ofRows
private theorem box30343_1_gram19_left_eq : splitChild? row30343Orientation.signs box30343_1_gram19_run0 0 0 1 7 (-46996060501727) false = box30343_1_gram19_left := by decide +kernel

private def box30343_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_1_gram19_run0 0 0 1 7 (-46996060501727) true).map Grid.toRows)
private def box30343_1_gram19_right : Option (Grid 12) := box30343_1_gram19_rightRows.map Grid.ofRows
private theorem box30343_1_gram19_right_eq : splitChild? row30343Orientation.signs box30343_1_gram19_run0 0 0 1 7 (-46996060501727) true = box30343_1_gram19_right := by decide +kernel

private def box30343_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram19_left.bind (run row30343Orientation.signs 24 0x857387535310508685b475b480736052547170515041403165a853973197a5b485b475b491b4b154547175b4b1745471))).map Grid.toRows)
private def box30343_1_gram20_run0 : Option (Grid 12) := box30343_1_gram20_run0Rows.map Grid.ofRows
private theorem box30343_1_gram20_run0_eq : (box30343_1_gram19_left.bind (run row30343Orientation.signs 24 0x857387535310508685b475b480736052547170515041403165a853973197a5b485b475b491b4b154547175b4b1745471)) = box30343_1_gram20_run0 := by decide +kernel

private theorem box30343_1_gram20_run : box30343_1_gram19_left.bind (run row30343Orientation.signs 24 0x857387535310508685b475b480736052547170515041403165a853973197a5b485b475b491b4b154547175b4b1745471) = box30343_1_gram20_run0 :=
  box30343_1_gram20_run0_eq

def box30343_1_gram20 : Tree 12 := .close 24 0x857387535310508685b475b480736052547170515041403165a853973197a5b485b475b491b4b154547175b4b1745471
private theorem box30343_1_gram20_checked : box30343_1_gram20.checkToFrom row30343Orientation.signs (fun _ => false) box30343_1_gram19_left = true :=
  Tree.checkToFrom_close_eq box30343_1_gram20_run (by decide +kernel)

private def box30343_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram19_right.bind (run row30343Orientation.signs 12 0x75b4547175b4547175b4547175b4547175b4547175b45471))).map Grid.toRows)
private def box30343_1_gram21_run0 : Option (Grid 12) := box30343_1_gram21_run0Rows.map Grid.ofRows
private theorem box30343_1_gram21_run0_eq : (box30343_1_gram19_right.bind (run row30343Orientation.signs 12 0x75b4547175b4547175b4547175b4547175b4547175b45471)) = box30343_1_gram21_run0 := by decide +kernel

private theorem box30343_1_gram21_run : box30343_1_gram19_right.bind (run row30343Orientation.signs 12 0x75b4547175b4547175b4547175b4547175b4547175b45471) = box30343_1_gram21_run0 :=
  box30343_1_gram21_run0_eq

private def box30343_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_1_gram21_run0 0 0 4 7 (-41994664129889) false).map Grid.toRows)
private def box30343_1_gram21_left : Option (Grid 12) := box30343_1_gram21_leftRows.map Grid.ofRows
private theorem box30343_1_gram21_left_eq : splitChild? row30343Orientation.signs box30343_1_gram21_run0 0 0 4 7 (-41994664129889) false = box30343_1_gram21_left := by decide +kernel

private def box30343_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_1_gram21_run0 0 0 4 7 (-41994664129889) true).map Grid.toRows)
private def box30343_1_gram21_right : Option (Grid 12) := box30343_1_gram21_rightRows.map Grid.ofRows
private theorem box30343_1_gram21_right_eq : splitChild? row30343Orientation.signs box30343_1_gram21_run0 0 0 4 7 (-41994664129889) true = box30343_1_gram21_right := by decide +kernel

private def box30343_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram21_left.bind (run row30343Orientation.signs 31 0x70547093408380735043906250626052705190415041403193b843b865a8b39753973197b3875387a586a8b497b487b4a5b485b475b491b4ba74b1745471))).map Grid.toRows)
private def box30343_1_gram22_run0 : Option (Grid 12) := box30343_1_gram22_run0Rows.map Grid.ofRows
private theorem box30343_1_gram22_run0_eq : (box30343_1_gram21_left.bind (run row30343Orientation.signs 31 0x70547093408380735043906250626052705190415041403193b843b865a8b39753973197b3875387a586a8b497b487b4a5b485b475b491b4ba74b1745471)) = box30343_1_gram22_run0 := by decide +kernel

private theorem box30343_1_gram22_run : box30343_1_gram21_left.bind (run row30343Orientation.signs 31 0x70547093408380735043906250626052705190415041403193b843b865a8b39753973197b3875387a586a8b497b487b4a5b485b475b491b4ba74b1745471) = box30343_1_gram22_run0 :=
  box30343_1_gram22_run0_eq

def box30343_1_gram22 : Tree 12 := .close 31 0x70547093408380735043906250626052705190415041403193b843b865a8b39753973197b3875387a586a8b497b487b4a5b485b475b491b4ba74b1745471
private theorem box30343_1_gram22_checked : box30343_1_gram22.checkToFrom row30343Orientation.signs (fun _ => false) box30343_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box30343_1_gram22_run (by decide +kernel)

private def box30343_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram21_right.bind (run row30343Orientation.signs 20 0x907390626052705190415041403193b843b865a8b39743973197b38797b487b4a5b475b4ba745471))).map Grid.toRows)
private def box30343_1_gram23_run0 : Option (Grid 12) := box30343_1_gram23_run0Rows.map Grid.ofRows
private theorem box30343_1_gram23_run0_eq : (box30343_1_gram21_right.bind (run row30343Orientation.signs 20 0x907390626052705190415041403193b843b865a8b39743973197b38797b487b4a5b475b4ba745471)) = box30343_1_gram23_run0 := by decide +kernel

private theorem box30343_1_gram23_run : box30343_1_gram21_right.bind (run row30343Orientation.signs 20 0x907390626052705190415041403193b843b865a8b39743973197b38797b487b4a5b475b4ba745471) = box30343_1_gram23_run0 :=
  box30343_1_gram23_run0_eq

def box30343_1_gram23 : Tree 12 := .close 20 0x907390626052705190415041403193b843b865a8b39743973197b38797b487b4a5b475b4ba745471
private theorem box30343_1_gram23_checked : box30343_1_gram23.checkToFrom row30343Orientation.signs (fun _ => false) box30343_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box30343_1_gram23_run (by decide +kernel)

def box30343_1_gram21 : Tree 12 := .split 12 0x75b4547175b4547175b4547175b4547175b4547175b45471 4 7 (-41994664129889) box30343_1_gram22 box30343_1_gram23
private theorem box30343_1_gram21_checked : box30343_1_gram21.checkToFrom row30343Orientation.signs (fun _ => false) box30343_1_gram19_right = true :=
  Tree.checkToFrom_split_eq box30343_1_gram21_run box30343_1_gram21_left_eq box30343_1_gram21_right_eq box30343_1_gram22_checked box30343_1_gram23_checked

def box30343_1_gram19 : Tree 12 := .split 31 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547153b775b4547175b4547175b4547175b4708354b143b84397b38787b48794ba74b174 1 7 (-46996060501727) box30343_1_gram20 box30343_1_gram21
private theorem box30343_1_gram19_checked : box30343_1_gram19.checkToFrom row30343Orientation.signs (fun _ => false) box30343_1_gram15_right = true :=
  Tree.checkToFrom_split_eq box30343_1_gram19_run box30343_1_gram19_left_eq box30343_1_gram19_right_eq box30343_1_gram20_checked box30343_1_gram21_checked

def box30343_1_gram15 : Tree 12 := .split 0 0x0 4 7 (-69308594030137) box30343_1_gram16 box30343_1_gram19
private theorem box30343_1_gram15_checked : box30343_1_gram15.checkToFrom row30343Orientation.signs (fun _ => false) box30343_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box30343_1_gram15_run box30343_1_gram15_left_eq box30343_1_gram15_right_eq box30343_1_gram16_checked box30343_1_gram19_checked

private def box30343_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram14_right.bind (run row30343Orientation.signs 11 0x50212130321074b154b121303210213032103197b174))).map Grid.toRows)
private def box30343_1_gram24_run0 : Option (Grid 12) := box30343_1_gram24_run0Rows.map Grid.ofRows
private theorem box30343_1_gram24_run0_eq : (box30343_1_gram14_right.bind (run row30343Orientation.signs 11 0x50212130321074b154b121303210213032103197b174)) = box30343_1_gram24_run0 := by decide +kernel

private theorem box30343_1_gram24_run : box30343_1_gram14_right.bind (run row30343Orientation.signs 11 0x50212130321074b154b121303210213032103197b174) = box30343_1_gram24_run0 :=
  box30343_1_gram24_run0_eq

private def box30343_1_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_1_gram24_run0 0 0 4 7 (-54822494166857) false).map Grid.toRows)
private def box30343_1_gram24_left : Option (Grid 12) := box30343_1_gram24_leftRows.map Grid.ofRows
private theorem box30343_1_gram24_left_eq : splitChild? row30343Orientation.signs box30343_1_gram24_run0 0 0 4 7 (-54822494166857) false = box30343_1_gram24_left := by decide +kernel

private def box30343_1_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_1_gram24_run0 0 0 4 7 (-54822494166857) true).map Grid.toRows)
private def box30343_1_gram24_right : Option (Grid 12) := box30343_1_gram24_rightRows.map Grid.ofRows
private theorem box30343_1_gram24_right_eq : splitChild? row30343Orientation.signs box30343_1_gram24_run0 0 0 4 7 (-54822494166857) true = box30343_1_gram24_right := by decide +kernel

private def box30343_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram24_left.bind (run row30343Orientation.signs 32 0x613063203120321021ba61a963b8b6a8b397b387a296a9b4a8b497b487b49184ba74a174605274b192717251a9b865a8a8b497b4a5b475b491b481b471b481a461a48794ba74b174a174))).map Grid.toRows)
private def box30343_1_gram25_run0 : Option (Grid 12) := box30343_1_gram25_run0Rows.map Grid.ofRows
private theorem box30343_1_gram25_run0_eq : (box30343_1_gram24_left.bind (run row30343Orientation.signs 32 0x613063203120321021ba61a963b8b6a8b397b387a296a9b4a8b497b487b49184ba74a174605274b192717251a9b865a8a8b497b4a5b475b491b481b471b481a461a48794ba74b174a174)) = box30343_1_gram25_run0 := by decide +kernel

private def box30343_1_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram25_run0.bind (run row30343Orientation.signs 5 0x613063203120321021ba))).map Grid.toRows)
private def box30343_1_gram25_run32 : Option (Grid 12) := box30343_1_gram25_run32Rows.map Grid.ofRows
private theorem box30343_1_gram25_run32_eq : (box30343_1_gram25_run0.bind (run row30343Orientation.signs 5 0x613063203120321021ba)) = box30343_1_gram25_run32 := by decide +kernel

private theorem box30343_1_gram25_run : box30343_1_gram24_left.bind (run row30343Orientation.signs 37 0x613063203120321021ba61a963b8b6a8b397b387a296a9b4a8b497b487b49184ba74a174605274b192717251a9b865a8a8b497b4a5b475b491b481b471b481a461a48794ba74b174a174) = box30343_1_gram25_run32 :=
  run_from_eq row30343Orientation.signs 32 5 0x613063203120321021ba61a963b8b6a8b397b387a296a9b4a8b497b487b49184ba74a174605274b192717251a9b865a8a8b497b4a5b475b491b481b471b481a461a48794ba74b174a174 box30343_1_gram25_run0_eq (box30343_1_gram25_run32_eq)

def box30343_1_gram25 : Tree 12 := .close 37 0x613063203120321021ba61a963b8b6a8b397b387a296a9b4a8b497b487b49184ba74a174605274b192717251a9b865a8a8b497b4a5b475b491b481b471b481a461a48794ba74b174a174
private theorem box30343_1_gram25_checked : box30343_1_gram25.checkToFrom row30343Orientation.signs (fun _ => false) box30343_1_gram24_left = true :=
  Tree.checkToFrom_close_eq box30343_1_gram25_run (by decide +kernel)

private def box30343_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram24_right.bind (run row30343Orientation.signs 17 0xb091903175b490847083807354b1403181b943b8b397b38797b487b48794ba74b174))).map Grid.toRows)
private def box30343_1_gram26_run0 : Option (Grid 12) := box30343_1_gram26_run0Rows.map Grid.ofRows
private theorem box30343_1_gram26_run0_eq : (box30343_1_gram24_right.bind (run row30343Orientation.signs 17 0xb091903175b490847083807354b1403181b943b8b397b38797b487b48794ba74b174)) = box30343_1_gram26_run0 := by decide +kernel

private theorem box30343_1_gram26_run : box30343_1_gram24_right.bind (run row30343Orientation.signs 17 0xb091903175b490847083807354b1403181b943b8b397b38797b487b48794ba74b174) = box30343_1_gram26_run0 :=
  box30343_1_gram26_run0_eq

private def box30343_1_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_1_gram26_run0 0 0 1 7 (9447001406009) false).map Grid.toRows)
private def box30343_1_gram26_left : Option (Grid 12) := box30343_1_gram26_leftRows.map Grid.ofRows
private theorem box30343_1_gram26_left_eq : splitChild? row30343Orientation.signs box30343_1_gram26_run0 0 0 1 7 (9447001406009) false = box30343_1_gram26_left := by decide +kernel

private def box30343_1_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_1_gram26_run0 0 0 1 7 (9447001406009) true).map Grid.toRows)
private def box30343_1_gram26_right : Option (Grid 12) := box30343_1_gram26_rightRows.map Grid.ofRows
private theorem box30343_1_gram26_right_eq : splitChild? row30343Orientation.signs box30343_1_gram26_run0 0 0 1 7 (9447001406009) true = box30343_1_gram26_right := by decide +kernel

private def box30343_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram26_left.bind (run row30343Orientation.signs 25 0x90626052927172517230652060a8a0b450b4b08490848073b051705175b450b45471b051a04175b4a1b4b174b04354714071))).map Grid.toRows)
private def box30343_1_gram27_run0 : Option (Grid 12) := box30343_1_gram27_run0Rows.map Grid.ofRows
private theorem box30343_1_gram27_run0_eq : (box30343_1_gram26_left.bind (run row30343Orientation.signs 25 0x90626052927172517230652060a8a0b450b4b08490848073b051705175b450b45471b051a04175b4a1b4b174b04354714071)) = box30343_1_gram27_run0 := by decide +kernel

private theorem box30343_1_gram27_run : box30343_1_gram26_left.bind (run row30343Orientation.signs 25 0x90626052927172517230652060a8a0b450b4b08490848073b051705175b450b45471b051a04175b4a1b4b174b04354714071) = box30343_1_gram27_run0 :=
  box30343_1_gram27_run0_eq

def box30343_1_gram27 : Tree 12 := .close 25 0x90626052927172517230652060a8a0b450b4b08490848073b051705175b450b45471b051a04175b4a1b4b174b04354714071
private theorem box30343_1_gram27_checked : box30343_1_gram27.checkToFrom row30343Orientation.signs (fun _ => false) box30343_1_gram26_left = true :=
  Tree.checkToFrom_close_eq box30343_1_gram27_run (by decide +kernel)

private def box30343_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram26_right.bind (run row30343Orientation.signs 25 0xa971547192717251803143b8b6a8b397319775b47193918454b15471b051a041319775b481b461a4b174a17497b1ba715471))).map Grid.toRows)
private def box30343_1_gram28_run0 : Option (Grid 12) := box30343_1_gram28_run0Rows.map Grid.ofRows
private theorem box30343_1_gram28_run0_eq : (box30343_1_gram26_right.bind (run row30343Orientation.signs 25 0xa971547192717251803143b8b6a8b397319775b47193918454b15471b051a041319775b481b461a4b174a17497b1ba715471)) = box30343_1_gram28_run0 := by decide +kernel

private theorem box30343_1_gram28_run : box30343_1_gram26_right.bind (run row30343Orientation.signs 25 0xa971547192717251803143b8b6a8b397319775b47193918454b15471b051a041319775b481b461a4b174a17497b1ba715471) = box30343_1_gram28_run0 :=
  box30343_1_gram28_run0_eq

private def box30343_1_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_1_gram28_run0 0 0 4 7 (-34751614198249) false).map Grid.toRows)
private def box30343_1_gram28_left : Option (Grid 12) := box30343_1_gram28_leftRows.map Grid.ofRows
private theorem box30343_1_gram28_left_eq : splitChild? row30343Orientation.signs box30343_1_gram28_run0 0 0 4 7 (-34751614198249) false = box30343_1_gram28_left := by decide +kernel

private def box30343_1_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_1_gram28_run0 0 0 4 7 (-34751614198249) true).map Grid.toRows)
private def box30343_1_gram28_right : Option (Grid 12) := box30343_1_gram28_rightRows.map Grid.ofRows
private theorem box30343_1_gram28_right_eq : splitChild? row30343Orientation.signs box30343_1_gram28_run0 0 0 4 7 (-34751614198249) true = box30343_1_gram28_right := by decide +kernel

private def box30343_1_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram28_left.bind (run row30343Orientation.signs 9 0x312021a9319792a6a296a9b497b4ba74a174))).map Grid.toRows)
private def box30343_1_gram29_run0 : Option (Grid 12) := box30343_1_gram29_run0Rows.map Grid.ofRows
private theorem box30343_1_gram29_run0_eq : (box30343_1_gram28_left.bind (run row30343Orientation.signs 9 0x312021a9319792a6a296a9b497b4ba74a174)) = box30343_1_gram29_run0 := by decide +kernel

private theorem box30343_1_gram29_run : box30343_1_gram28_left.bind (run row30343Orientation.signs 9 0x312021a9319792a6a296a9b497b4ba74a174) = box30343_1_gram29_run0 :=
  box30343_1_gram29_run0_eq

def box30343_1_gram29 : Tree 12 := .close 9 0x312021a9319792a6a296a9b497b4ba74a174
private theorem box30343_1_gram29_checked : box30343_1_gram29.checkToFrom row30343Orientation.signs (fun _ => false) box30343_1_gram28_left = true :=
  Tree.checkToFrom_close_eq box30343_1_gram29_run (by decide +kernel)

private def box30343_1_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_1_gram28_right.bind (run row30343Orientation.signs 32 0x9062605260b192715071b0517051b0319031612093b8b6a861a860a8b3973197b38772b5a8b497b487b475b481b4a0b460b4ba74b174a174b074507470434071))).map Grid.toRows)
private def box30343_1_gram30_run0 : Option (Grid 12) := box30343_1_gram30_run0Rows.map Grid.ofRows
private theorem box30343_1_gram30_run0_eq : (box30343_1_gram28_right.bind (run row30343Orientation.signs 32 0x9062605260b192715071b0517051b0319031612093b8b6a861a860a8b3973197b38772b5a8b497b487b475b481b4a0b460b4ba74b174a174b074507470434071)) = box30343_1_gram30_run0 := by decide +kernel

private theorem box30343_1_gram30_run : box30343_1_gram28_right.bind (run row30343Orientation.signs 32 0x9062605260b192715071b0517051b0319031612093b8b6a861a860a8b3973197b38772b5a8b497b487b475b481b4a0b460b4ba74b174a174b074507470434071) = box30343_1_gram30_run0 :=
  box30343_1_gram30_run0_eq

def box30343_1_gram30 : Tree 12 := .close 32 0x9062605260b192715071b0517051b0319031612093b8b6a861a860a8b3973197b38772b5a8b497b487b475b481b4a0b460b4ba74b174a174b074507470434071
private theorem box30343_1_gram30_checked : box30343_1_gram30.checkToFrom row30343Orientation.signs (fun _ => false) box30343_1_gram28_right = true :=
  Tree.checkToFrom_close_eq box30343_1_gram30_run (by decide +kernel)

def box30343_1_gram28 : Tree 12 := .split 25 0xa971547192717251803143b8b6a8b397319775b47193918454b15471b051a041319775b481b461a4b174a17497b1ba715471 4 7 (-34751614198249) box30343_1_gram29 box30343_1_gram30
private theorem box30343_1_gram28_checked : box30343_1_gram28.checkToFrom row30343Orientation.signs (fun _ => false) box30343_1_gram26_right = true :=
  Tree.checkToFrom_split_eq box30343_1_gram28_run box30343_1_gram28_left_eq box30343_1_gram28_right_eq box30343_1_gram29_checked box30343_1_gram30_checked

def box30343_1_gram26 : Tree 12 := .split 17 0xb091903175b490847083807354b1403181b943b8b397b38797b487b48794ba74b174 1 7 (9447001406009) box30343_1_gram27 box30343_1_gram28
private theorem box30343_1_gram26_checked : box30343_1_gram26.checkToFrom row30343Orientation.signs (fun _ => false) box30343_1_gram24_right = true :=
  Tree.checkToFrom_split_eq box30343_1_gram26_run box30343_1_gram26_left_eq box30343_1_gram26_right_eq box30343_1_gram27_checked box30343_1_gram28_checked

def box30343_1_gram24 : Tree 12 := .split 11 0x50212130321074b154b121303210213032103197b174 4 7 (-54822494166857) box30343_1_gram25 box30343_1_gram26
private theorem box30343_1_gram24_checked : box30343_1_gram24.checkToFrom row30343Orientation.signs (fun _ => false) box30343_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box30343_1_gram24_run box30343_1_gram24_left_eq box30343_1_gram24_right_eq box30343_1_gram25_checked box30343_1_gram26_checked

def box30343_1_gram14 : Tree 12 := .split 0 0x0 1 7 (-16815796497717) box30343_1_gram15 box30343_1_gram24
private theorem box30343_1_gram14_checked : box30343_1_gram14.checkToFrom row30343Orientation.signs (fun _ => false) box30343_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box30343_1_gram14_run box30343_1_gram14_left_eq box30343_1_gram14_right_eq box30343_1_gram15_checked box30343_1_gram24_checked

def box30343_1_gram0 : Tree 12 := .split 9 0x719354b174ba6398b397ba86a1b471b47230 1 7 (-77176324505737) box30343_1_gram1 box30343_1_gram14
private theorem box30343_1_gram0_checked : box30343_1_gram0.checkToFrom row30343Orientation.signs (fun _ => false) box30343_1_start = true :=
  Tree.checkToFrom_split_eq box30343_1_gram0_run box30343_1_gram0_left_eq box30343_1_gram0_right_eq box30343_1_gram1_checked box30343_1_gram14_checked

def box30343_1 : CoherenceTree 12 := .box box30343_1_gram0

theorem box30343_1_checked : box30343_1.withAngles row30343Pattern row30343Orientation.signs row30343Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30343Pattern) (s := row30343Orientation.signs) (cuts := row30343Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box30343_1_gram0)
    box30343_1_start_eq box30343_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
