module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30343 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30343_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30343Pattern row30343Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box30343_2_start : Option (Grid 12) := box30343_2_startRows.map Grid.ofRows
private theorem box30343_2_start_eq : (some (angleStart row30343Pattern row30343Cuts (204526754952379, 204896190859312))) = box30343_2_start := by decide +kernel

private def box30343_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_2_start.bind (run row30343Orientation.signs 12 0x54b174ba6398b3974397a1b471b4ba74b154749354b17230))).map Grid.toRows)
private def box30343_2_gram0_run0 : Option (Grid 12) := box30343_2_gram0_run0Rows.map Grid.ofRows
private theorem box30343_2_gram0_run0_eq : (box30343_2_start.bind (run row30343Orientation.signs 12 0x54b174ba6398b3974397a1b471b4ba74b154749354b17230)) = box30343_2_gram0_run0 := by decide +kernel

private theorem box30343_2_gram0_run : box30343_2_start.bind (run row30343Orientation.signs 12 0x54b174ba6398b3974397a1b471b4ba74b154749354b17230) = box30343_2_gram0_run0 :=
  box30343_2_gram0_run0_eq

private def box30343_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_2_gram0_run0 0 0 1 7 (-75876471493141) false).map Grid.toRows)
private def box30343_2_gram0_left : Option (Grid 12) := box30343_2_gram0_leftRows.map Grid.ofRows
private theorem box30343_2_gram0_left_eq : splitChild? row30343Orientation.signs box30343_2_gram0_run0 0 0 1 7 (-75876471493141) false = box30343_2_gram0_left := by decide +kernel

private def box30343_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_2_gram0_run0 0 0 1 7 (-75876471493141) true).map Grid.toRows)
private def box30343_2_gram0_right : Option (Grid 12) := box30343_2_gram0_rightRows.map Grid.ofRows
private theorem box30343_2_gram0_right_eq : splitChild? row30343Orientation.signs box30343_2_gram0_run0 0 0 1 7 (-75876471493141) true = box30343_2_gram0_right := by decide +kernel

private theorem box30343_2_gram1_run : box30343_2_gram0_left.bind (run row30343Orientation.signs 0 0x0) = box30343_2_gram0_left :=
  run_from_zero row30343Orientation.signs 0 box30343_2_gram0_left

private def box30343_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_2_gram0_left 0 0 1 7 (-137277712873163) false).map Grid.toRows)
private def box30343_2_gram1_left : Option (Grid 12) := box30343_2_gram1_leftRows.map Grid.ofRows
private theorem box30343_2_gram1_left_eq : splitChild? row30343Orientation.signs box30343_2_gram0_left 0 0 1 7 (-137277712873163) false = box30343_2_gram1_left := by decide +kernel

private def box30343_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_2_gram0_left 0 0 1 7 (-137277712873163) true).map Grid.toRows)
private def box30343_2_gram1_right : Option (Grid 12) := box30343_2_gram1_rightRows.map Grid.ofRows
private theorem box30343_2_gram1_right_eq : splitChild? row30343Orientation.signs box30343_2_gram0_left 0 0 1 7 (-137277712873163) true = box30343_2_gram1_right := by decide +kernel

private theorem box30343_2_gram2_run : box30343_2_gram1_left.bind (run row30343Orientation.signs 0 0x0) = box30343_2_gram1_left :=
  run_from_zero row30343Orientation.signs 0 box30343_2_gram1_left

private def box30343_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_2_gram1_left 0 0 4 7 (-69658443580149) false).map Grid.toRows)
private def box30343_2_gram2_left : Option (Grid 12) := box30343_2_gram2_leftRows.map Grid.ofRows
private theorem box30343_2_gram2_left_eq : splitChild? row30343Orientation.signs box30343_2_gram1_left 0 0 4 7 (-69658443580149) false = box30343_2_gram2_left := by decide +kernel

private def box30343_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_2_gram1_left 0 0 4 7 (-69658443580149) true).map Grid.toRows)
private def box30343_2_gram2_right : Option (Grid 12) := box30343_2_gram2_rightRows.map Grid.ofRows
private theorem box30343_2_gram2_right_eq : splitChild? row30343Orientation.signs box30343_2_gram1_left 0 0 4 7 (-69658443580149) true = box30343_2_gram2_right := by decide +kernel

private def box30343_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_2_gram2_left.bind (run row30343Orientation.signs 32 0x54b174ba64a9b6a876a892a6a29697b487b475b4a894ba74b15454b174baa9b4ba74b174b154719354b174ba76a491a4ba74b174a174b154719354b174ba64a964a8a8948794ba74b17474baa9b497b4ba7474baa9b8ba74))).map Grid.toRows)
private def box30343_2_gram3_run0 : Option (Grid 12) := box30343_2_gram3_run0Rows.map Grid.ofRows
private theorem box30343_2_gram3_run0_eq : (box30343_2_gram2_left.bind (run row30343Orientation.signs 32 0x54b174ba64a9b6a876a892a6a29697b487b475b4a894ba74b15454b174baa9b4ba74b174b154719354b174ba76a491a4ba74b174a174b154719354b174ba64a964a8a8948794ba74b17474baa9b497b4ba7474baa9b8ba74)) = box30343_2_gram3_run0 := by decide +kernel

private def box30343_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_2_gram3_run0.bind (run row30343Orientation.signs 12 0x54b174ba64a9b6a876a892a6a29697b487b475b4a894ba74))).map Grid.toRows)
private def box30343_2_gram3_run32 : Option (Grid 12) := box30343_2_gram3_run32Rows.map Grid.ofRows
private theorem box30343_2_gram3_run32_eq : (box30343_2_gram3_run0.bind (run row30343Orientation.signs 12 0x54b174ba64a9b6a876a892a6a29697b487b475b4a894ba74)) = box30343_2_gram3_run32 := by decide +kernel

private theorem box30343_2_gram3_run : box30343_2_gram2_left.bind (run row30343Orientation.signs 44 0x54b174ba64a9b6a876a892a6a29697b487b475b4a894ba74b15454b174baa9b4ba74b174b154719354b174ba76a491a4ba74b174a174b154719354b174ba64a964a8a8948794ba74b17474baa9b497b4ba7474baa9b8ba74) = box30343_2_gram3_run32 :=
  run_from_eq row30343Orientation.signs 32 12 0x54b174ba64a9b6a876a892a6a29697b487b475b4a894ba74b15454b174baa9b4ba74b174b154719354b174ba76a491a4ba74b174a174b154719354b174ba64a964a8a8948794ba74b17474baa9b497b4ba7474baa9b8ba74 box30343_2_gram3_run0_eq (box30343_2_gram3_run32_eq)

private def box30343_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_2_gram3_run32 0 0 1 7 (-167470723854571) false).map Grid.toRows)
private def box30343_2_gram3_left : Option (Grid 12) := box30343_2_gram3_leftRows.map Grid.ofRows
private theorem box30343_2_gram3_left_eq : splitChild? row30343Orientation.signs box30343_2_gram3_run32 0 0 1 7 (-167470723854571) false = box30343_2_gram3_left := by decide +kernel

private def box30343_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_2_gram3_run32 0 0 1 7 (-167470723854571) true).map Grid.toRows)
private def box30343_2_gram3_right : Option (Grid 12) := box30343_2_gram3_rightRows.map Grid.ofRows
private theorem box30343_2_gram3_right_eq : splitChild? row30343Orientation.signs box30343_2_gram3_run32 0 0 1 7 (-167470723854571) true = box30343_2_gram3_right := by decide +kernel

private def box30343_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_2_gram3_left.bind (run row30343Orientation.signs 25 0xb1a7b17575b4a1b471b4ba74b154547174517541543143b854b753b753973197b38787b495b475b471b49584b15454717541))).map Grid.toRows)
private def box30343_2_gram4_run0 : Option (Grid 12) := box30343_2_gram4_run0Rows.map Grid.ofRows
private theorem box30343_2_gram4_run0_eq : (box30343_2_gram3_left.bind (run row30343Orientation.signs 25 0xb1a7b17575b4a1b471b4ba74b154547174517541543143b854b753b753973197b38787b495b475b471b49584b15454717541)) = box30343_2_gram4_run0 := by decide +kernel

private theorem box30343_2_gram4_run : box30343_2_gram3_left.bind (run row30343Orientation.signs 25 0xb1a7b17575b4a1b471b4ba74b154547174517541543143b854b753b753973197b38787b495b475b471b49584b15454717541) = box30343_2_gram4_run0 :=
  box30343_2_gram4_run0_eq

def box30343_2_gram4 : Tree 12 := .close 25 0xb1a7b17575b4a1b471b4ba74b154547174517541543143b854b753b753973197b38787b495b475b471b49584b15454717541
private theorem box30343_2_gram4_checked : box30343_2_gram4.checkToFrom row30343Orientation.signs (fun _ => false) box30343_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box30343_2_gram4_run (by decide +kernel)

private def box30343_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_2_gram3_right.bind (run row30343Orientation.signs 32 0x8652821065a8a5868076a5b485b481b421b4b25460525471425121ba82b981b965a8508742b6a5b485b475b4a1b491a4b254b15450625471425165a842b642a6a296b295a5b495b475b4b6949584b174a174547175417041))).map Grid.toRows)
private def box30343_2_gram5_run0 : Option (Grid 12) := box30343_2_gram5_run0Rows.map Grid.ofRows
private theorem box30343_2_gram5_run0_eq : (box30343_2_gram3_right.bind (run row30343Orientation.signs 32 0x8652821065a8a5868076a5b485b481b421b4b25460525471425121ba82b981b965a8508742b6a5b485b475b4a1b491a4b254b15450625471425165a842b642a6a296b295a5b495b475b4b6949584b174a174547175417041)) = box30343_2_gram5_run0 := by decide +kernel

private def box30343_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_2_gram5_run0.bind (run row30343Orientation.signs 12 0x8652821065a8a5868076a5b485b481b421b4b25460525471))).map Grid.toRows)
private def box30343_2_gram5_run32 : Option (Grid 12) := box30343_2_gram5_run32Rows.map Grid.ofRows
private theorem box30343_2_gram5_run32_eq : (box30343_2_gram5_run0.bind (run row30343Orientation.signs 12 0x8652821065a8a5868076a5b485b481b421b4b25460525471)) = box30343_2_gram5_run32 := by decide +kernel

private theorem box30343_2_gram5_run : box30343_2_gram3_right.bind (run row30343Orientation.signs 44 0x8652821065a8a5868076a5b485b481b421b4b25460525471425121ba82b981b965a8508742b6a5b485b475b4a1b491a4b254b15450625471425165a842b642a6a296b295a5b495b475b4b6949584b174a174547175417041) = box30343_2_gram5_run32 :=
  run_from_eq row30343Orientation.signs 32 12 0x8652821065a8a5868076a5b485b481b421b4b25460525471425121ba82b981b965a8508742b6a5b485b475b4a1b491a4b254b15450625471425165a842b642a6a296b295a5b495b475b4b6949584b174a174547175417041 box30343_2_gram5_run0_eq (box30343_2_gram5_run32_eq)

def box30343_2_gram5 : Tree 12 := .close 44 0x8652821065a8a5868076a5b485b481b421b4b25460525471425121ba82b981b965a8508742b6a5b485b475b4a1b491a4b254b15450625471425165a842b642a6a296b295a5b495b475b4b6949584b174a174547175417041
private theorem box30343_2_gram5_checked : box30343_2_gram5.checkToFrom row30343Orientation.signs (fun _ => false) box30343_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box30343_2_gram5_run (by decide +kernel)

def box30343_2_gram3 : Tree 12 := .split 44 0x54b174ba64a9b6a876a892a6a29697b487b475b4a894ba74b15454b174baa9b4ba74b174b154719354b174ba76a491a4ba74b174a174b154719354b174ba64a964a8a8948794ba74b17474baa9b497b4ba7474baa9b8ba74 1 7 (-167470723854571) box30343_2_gram4 box30343_2_gram5
private theorem box30343_2_gram3_checked : box30343_2_gram3.checkToFrom row30343Orientation.signs (fun _ => false) box30343_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box30343_2_gram3_run box30343_2_gram3_left_eq box30343_2_gram3_right_eq box30343_2_gram4_checked box30343_2_gram5_checked

private def box30343_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_2_gram2_right.bind (run row30343Orientation.signs 4 0x745154b775b47541))).map Grid.toRows)
private def box30343_2_gram6_run0 : Option (Grid 12) := box30343_2_gram6_run0Rows.map Grid.ofRows
private theorem box30343_2_gram6_run0_eq : (box30343_2_gram2_right.bind (run row30343Orientation.signs 4 0x745154b775b47541)) = box30343_2_gram6_run0 := by decide +kernel

private theorem box30343_2_gram6_run : box30343_2_gram2_right.bind (run row30343Orientation.signs 4 0x745154b775b47541) = box30343_2_gram6_run0 :=
  box30343_2_gram6_run0_eq

def box30343_2_gram6 : Tree 12 := .close 4 0x745154b775b47541
private theorem box30343_2_gram6_checked : box30343_2_gram6.checkToFrom row30343Orientation.signs (fun _ => false) box30343_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box30343_2_gram6_run (by decide +kernel)

def box30343_2_gram2 : Tree 12 := .split 0 0x0 4 7 (-69658443580149) box30343_2_gram3 box30343_2_gram6
private theorem box30343_2_gram2_checked : box30343_2_gram2.checkToFrom row30343Orientation.signs (fun _ => false) box30343_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box30343_2_gram2_run box30343_2_gram2_left_eq box30343_2_gram2_right_eq box30343_2_gram3_checked box30343_2_gram6_checked

private theorem box30343_2_gram7_run : box30343_2_gram1_right.bind (run row30343Orientation.signs 0 0x0) = box30343_2_gram1_right :=
  run_from_zero row30343Orientation.signs 0 box30343_2_gram1_right

private def box30343_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_2_gram1_right 0 0 4 7 (-69658443580149) false).map Grid.toRows)
private def box30343_2_gram7_left : Option (Grid 12) := box30343_2_gram7_leftRows.map Grid.ofRows
private theorem box30343_2_gram7_left_eq : splitChild? row30343Orientation.signs box30343_2_gram1_right 0 0 4 7 (-69658443580149) false = box30343_2_gram7_left := by decide +kernel

private def box30343_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_2_gram1_right 0 0 4 7 (-69658443580149) true).map Grid.toRows)
private def box30343_2_gram7_right : Option (Grid 12) := box30343_2_gram7_rightRows.map Grid.ofRows
private theorem box30343_2_gram7_right_eq : splitChild? row30343Orientation.signs box30343_2_gram1_right 0 0 4 7 (-69658443580149) true = box30343_2_gram7_right := by decide +kernel

private def box30343_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_2_gram7_left.bind (run row30343Orientation.signs 32 0x76a897b487b481a4a89474baba7474ba63b8b38792a6a9b487b476a4b694ba7474ba64a964a8a9b4a8948794ba7474baa9b497b461a4ba74a17474baa9b8ba74))).map Grid.toRows)
private def box30343_2_gram8_run0 : Option (Grid 12) := box30343_2_gram8_run0Rows.map Grid.ofRows
private theorem box30343_2_gram8_run0_eq : (box30343_2_gram7_left.bind (run row30343Orientation.signs 32 0x76a897b487b481a4a89474baba7474ba63b8b38792a6a9b487b476a4b694ba7474ba64a964a8a9b4a8948794ba7474baa9b497b461a4ba74a17474baa9b8ba74)) = box30343_2_gram8_run0 := by decide +kernel

private theorem box30343_2_gram8_run : box30343_2_gram7_left.bind (run row30343Orientation.signs 32 0x76a897b487b481a4a89474baba7474ba63b8b38792a6a9b487b476a4b694ba7474ba64a964a8a9b4a8948794ba7474baa9b497b461a4ba74a17474baa9b8ba74) = box30343_2_gram8_run0 :=
  box30343_2_gram8_run0_eq

private def box30343_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_2_gram8_run0 0 0 1 7 (-106577092183152) false).map Grid.toRows)
private def box30343_2_gram8_left : Option (Grid 12) := box30343_2_gram8_leftRows.map Grid.ofRows
private theorem box30343_2_gram8_left_eq : splitChild? row30343Orientation.signs box30343_2_gram8_run0 0 0 1 7 (-106577092183152) false = box30343_2_gram8_left := by decide +kernel

private def box30343_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_2_gram8_run0 0 0 1 7 (-106577092183152) true).map Grid.toRows)
private def box30343_2_gram8_right : Option (Grid 12) := box30343_2_gram8_rightRows.map Grid.ofRows
private theorem box30343_2_gram8_right_eq : splitChild? row30343Orientation.signs box30343_2_gram8_run0 0 0 1 7 (-106577092183152) true = box30343_2_gram8_right := by decide +kernel

private def box30343_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_2_gram8_left.bind (run row30343Orientation.signs 32 0x956265425471425192312130321021ba65a8319742b675b49184b2543254b15454714251539742b64296b295a5b495b475b481b49584b154547164a943b8b6a853b7b38792a6a296a9b475b4b174a1745471))).map Grid.toRows)
private def box30343_2_gram9_run0 : Option (Grid 12) := box30343_2_gram9_run0Rows.map Grid.ofRows
private theorem box30343_2_gram9_run0_eq : (box30343_2_gram8_left.bind (run row30343Orientation.signs 32 0x956265425471425192312130321021ba65a8319742b675b49184b2543254b15454714251539742b64296b295a5b495b475b481b49584b154547164a943b8b6a853b7b38792a6a296a9b475b4b174a1745471)) = box30343_2_gram9_run0 := by decide +kernel

private def box30343_2_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_2_gram9_run0.bind (run row30343Orientation.signs 9 0x956265425471425192312130321021ba65a8))).map Grid.toRows)
private def box30343_2_gram9_run32 : Option (Grid 12) := box30343_2_gram9_run32Rows.map Grid.ofRows
private theorem box30343_2_gram9_run32_eq : (box30343_2_gram9_run0.bind (run row30343Orientation.signs 9 0x956265425471425192312130321021ba65a8)) = box30343_2_gram9_run32 := by decide +kernel

private theorem box30343_2_gram9_run : box30343_2_gram8_left.bind (run row30343Orientation.signs 41 0x956265425471425192312130321021ba65a8319742b675b49184b2543254b15454714251539742b64296b295a5b495b475b481b49584b154547164a943b8b6a853b7b38792a6a296a9b475b4b174a1745471) = box30343_2_gram9_run32 :=
  run_from_eq row30343Orientation.signs 32 9 0x956265425471425192312130321021ba65a8319742b675b49184b2543254b15454714251539742b64296b295a5b495b475b481b49584b154547164a943b8b6a853b7b38792a6a296a9b475b4b174a1745471 box30343_2_gram9_run0_eq (box30343_2_gram9_run32_eq)

def box30343_2_gram9 : Tree 12 := .close 41 0x956265425471425192312130321021ba65a8319742b675b49184b2543254b15454714251539742b64296b295a5b495b475b481b49584b154547164a943b8b6a853b7b38792a6a296a9b475b4b174a1745471
private theorem box30343_2_gram9_checked : box30343_2_gram9.checkToFrom row30343Orientation.signs (fun _ => false) box30343_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box30343_2_gram9_run (by decide +kernel)

private def box30343_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_2_gram8_right.bind (run row30343Orientation.signs 32 0x764161306310607470939062605276915041613065a8a5b460747093906260525471504165a8a5b475b4547175b4547175b47091547190414031319775b491846174547164a943b86397b38792a6a296a9b475b481b4b1a481a4b174a1745471))).map Grid.toRows)
private def box30343_2_gram10_run0 : Option (Grid 12) := box30343_2_gram10_run0Rows.map Grid.ofRows
private theorem box30343_2_gram10_run0_eq : (box30343_2_gram8_right.bind (run row30343Orientation.signs 32 0x764161306310607470939062605276915041613065a8a5b460747093906260525471504165a8a5b475b4547175b4547175b47091547190414031319775b491846174547164a943b86397b38792a6a296a9b475b481b4b1a481a4b174a1745471)) = box30343_2_gram10_run0 := by decide +kernel

private def box30343_2_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_2_gram10_run0.bind (run row30343Orientation.signs 16 0x764161306310607470939062605276915041613065a8a5b46074709390626052))).map Grid.toRows)
private def box30343_2_gram10_run32 : Option (Grid 12) := box30343_2_gram10_run32Rows.map Grid.ofRows
private theorem box30343_2_gram10_run32_eq : (box30343_2_gram10_run0.bind (run row30343Orientation.signs 16 0x764161306310607470939062605276915041613065a8a5b46074709390626052)) = box30343_2_gram10_run32 := by decide +kernel

private theorem box30343_2_gram10_run : box30343_2_gram8_right.bind (run row30343Orientation.signs 48 0x764161306310607470939062605276915041613065a8a5b460747093906260525471504165a8a5b475b4547175b4547175b47091547190414031319775b491846174547164a943b86397b38792a6a296a9b475b481b4b1a481a4b174a1745471) = box30343_2_gram10_run32 :=
  run_from_eq row30343Orientation.signs 32 16 0x764161306310607470939062605276915041613065a8a5b460747093906260525471504165a8a5b475b4547175b4547175b47091547190414031319775b491846174547164a943b86397b38792a6a296a9b475b481b4b1a481a4b174a1745471 box30343_2_gram10_run0_eq (box30343_2_gram10_run32_eq)

def box30343_2_gram10 : Tree 12 := .close 48 0x764161306310607470939062605276915041613065a8a5b460747093906260525471504165a8a5b475b4547175b4547175b47091547190414031319775b491846174547164a943b86397b38792a6a296a9b475b481b4b1a481a4b174a1745471
private theorem box30343_2_gram10_checked : box30343_2_gram10.checkToFrom row30343Orientation.signs (fun _ => false) box30343_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box30343_2_gram10_run (by decide +kernel)

def box30343_2_gram8 : Tree 12 := .split 32 0x76a897b487b481a4a89474baba7474ba63b8b38792a6a9b487b476a4b694ba7474ba64a964a8a9b4a8948794ba7474baa9b497b461a4ba74a17474baa9b8ba74 1 7 (-106577092183152) box30343_2_gram9 box30343_2_gram10
private theorem box30343_2_gram8_checked : box30343_2_gram8.checkToFrom row30343Orientation.signs (fun _ => false) box30343_2_gram7_left = true :=
  Tree.checkToFrom_split_eq box30343_2_gram8_run box30343_2_gram8_left_eq box30343_2_gram8_right_eq box30343_2_gram9_checked box30343_2_gram10_checked

private def box30343_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_2_gram7_right.bind (run row30343Orientation.signs 14 0x75b4547175b4547175b4547153b775b480735471b38787b475b48794))).map Grid.toRows)
private def box30343_2_gram11_run0 : Option (Grid 12) := box30343_2_gram11_run0Rows.map Grid.ofRows
private theorem box30343_2_gram11_run0_eq : (box30343_2_gram7_right.bind (run row30343Orientation.signs 14 0x75b4547175b4547175b4547153b775b480735471b38787b475b48794)) = box30343_2_gram11_run0 := by decide +kernel

private theorem box30343_2_gram11_run : box30343_2_gram7_right.bind (run row30343Orientation.signs 14 0x75b4547175b4547175b4547153b775b480735471b38787b475b48794) = box30343_2_gram11_run0 :=
  box30343_2_gram11_run0_eq

private def box30343_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_2_gram11_run0 0 0 1 7 (-106577092183152) false).map Grid.toRows)
private def box30343_2_gram11_left : Option (Grid 12) := box30343_2_gram11_leftRows.map Grid.ofRows
private theorem box30343_2_gram11_left_eq : splitChild? row30343Orientation.signs box30343_2_gram11_run0 0 0 1 7 (-106577092183152) false = box30343_2_gram11_left := by decide +kernel

private def box30343_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_2_gram11_run0 0 0 1 7 (-106577092183152) true).map Grid.toRows)
private def box30343_2_gram11_right : Option (Grid 12) := box30343_2_gram11_rightRows.map Grid.ofRows
private theorem box30343_2_gram11_right_eq : splitChild? row30343Orientation.signs box30343_2_gram11_run0 0 0 1 7 (-106577092183152) true = box30343_2_gram11_right := by decide +kernel

private def box30343_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_2_gram11_left.bind (run row30343Orientation.signs 32 0x321032ba21bab3973197b387a29697b592b5b295a385a375b175a9b487b4a5b495b475b4a1b471b4ba74b154a9715471745175415310539731975087a58697b487b4a5b495b485b475b491b471b49584b174b1545471745175417041))).map Grid.toRows)
private def box30343_2_gram12_run0 : Option (Grid 12) := box30343_2_gram12_run0Rows.map Grid.ofRows
private theorem box30343_2_gram12_run0_eq : (box30343_2_gram11_left.bind (run row30343Orientation.signs 32 0x321032ba21bab3973197b387a29697b592b5b295a385a375b175a9b487b4a5b495b475b4a1b471b4ba74b154a9715471745175415310539731975087a58697b487b4a5b495b485b475b491b471b49584b174b1545471745175417041)) = box30343_2_gram12_run0 := by decide +kernel

private def box30343_2_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_2_gram12_run0.bind (run row30343Orientation.signs 14 0x321032ba21bab3973197b387a29697b592b5b295a385a375b175a9b4))).map Grid.toRows)
private def box30343_2_gram12_run32 : Option (Grid 12) := box30343_2_gram12_run32Rows.map Grid.ofRows
private theorem box30343_2_gram12_run32_eq : (box30343_2_gram12_run0.bind (run row30343Orientation.signs 14 0x321032ba21bab3973197b387a29697b592b5b295a385a375b175a9b4)) = box30343_2_gram12_run32 := by decide +kernel

private theorem box30343_2_gram12_run : box30343_2_gram11_left.bind (run row30343Orientation.signs 46 0x321032ba21bab3973197b387a29697b592b5b295a385a375b175a9b487b4a5b495b475b4a1b471b4ba74b154a9715471745175415310539731975087a58697b487b4a5b495b485b475b491b471b49584b174b1545471745175417041) = box30343_2_gram12_run32 :=
  run_from_eq row30343Orientation.signs 32 14 0x321032ba21bab3973197b387a29697b592b5b295a385a375b175a9b487b4a5b495b475b4a1b471b4ba74b154a9715471745175415310539731975087a58697b487b4a5b495b485b475b491b471b49584b174b1545471745175417041 box30343_2_gram12_run0_eq (box30343_2_gram12_run32_eq)

def box30343_2_gram12 : Tree 12 := .close 46 0x321032ba21bab3973197b387a29697b592b5b295a385a375b175a9b487b4a5b495b475b4a1b471b4ba74b154a9715471745175415310539731975087a58697b487b4a5b495b485b475b491b471b49584b174b1545471745175417041
private theorem box30343_2_gram12_checked : box30343_2_gram12.checkToFrom row30343Orientation.signs (fun _ => false) box30343_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box30343_2_gram12_run (by decide +kernel)

private def box30343_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_2_gram11_right.bind (run row30343Orientation.signs 27 0x8753531053973197508697b48073605274b17051504165a8a5b4ba744081547185b475b481b4b154547181b975b491b4b174b1545471))).map Grid.toRows)
private def box30343_2_gram13_run0 : Option (Grid 12) := box30343_2_gram13_run0Rows.map Grid.ofRows
private theorem box30343_2_gram13_run0_eq : (box30343_2_gram11_right.bind (run row30343Orientation.signs 27 0x8753531053973197508697b48073605274b17051504165a8a5b4ba744081547185b475b481b4b154547181b975b491b4b174b1545471)) = box30343_2_gram13_run0 := by decide +kernel

private theorem box30343_2_gram13_run : box30343_2_gram11_right.bind (run row30343Orientation.signs 27 0x8753531053973197508697b48073605274b17051504165a8a5b4ba744081547185b475b481b4b154547181b975b491b4b174b1545471) = box30343_2_gram13_run0 :=
  box30343_2_gram13_run0_eq

def box30343_2_gram13 : Tree 12 := .close 27 0x8753531053973197508697b48073605274b17051504165a8a5b4ba744081547185b475b481b4b154547181b975b491b4b174b1545471
private theorem box30343_2_gram13_checked : box30343_2_gram13.checkToFrom row30343Orientation.signs (fun _ => false) box30343_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box30343_2_gram13_run (by decide +kernel)

def box30343_2_gram11 : Tree 12 := .split 14 0x75b4547175b4547175b4547153b775b480735471b38787b475b48794 1 7 (-106577092183152) box30343_2_gram12 box30343_2_gram13
private theorem box30343_2_gram11_checked : box30343_2_gram11.checkToFrom row30343Orientation.signs (fun _ => false) box30343_2_gram7_right = true :=
  Tree.checkToFrom_split_eq box30343_2_gram11_run box30343_2_gram11_left_eq box30343_2_gram11_right_eq box30343_2_gram12_checked box30343_2_gram13_checked

def box30343_2_gram7 : Tree 12 := .split 0 0x0 4 7 (-69658443580149) box30343_2_gram8 box30343_2_gram11
private theorem box30343_2_gram7_checked : box30343_2_gram7.checkToFrom row30343Orientation.signs (fun _ => false) box30343_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box30343_2_gram7_run box30343_2_gram7_left_eq box30343_2_gram7_right_eq box30343_2_gram8_checked box30343_2_gram11_checked

def box30343_2_gram1 : Tree 12 := .split 0 0x0 1 7 (-137277712873163) box30343_2_gram2 box30343_2_gram7
private theorem box30343_2_gram1_checked : box30343_2_gram1.checkToFrom row30343Orientation.signs (fun _ => false) box30343_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box30343_2_gram1_run box30343_2_gram1_left_eq box30343_2_gram1_right_eq box30343_2_gram2_checked box30343_2_gram7_checked

private theorem box30343_2_gram14_run : box30343_2_gram0_right.bind (run row30343Orientation.signs 0 0x0) = box30343_2_gram0_right :=
  run_from_zero row30343Orientation.signs 0 box30343_2_gram0_right

private def box30343_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_2_gram0_right 0 0 1 7 (-15404415394584) false).map Grid.toRows)
private def box30343_2_gram14_left : Option (Grid 12) := box30343_2_gram14_leftRows.map Grid.ofRows
private theorem box30343_2_gram14_left_eq : splitChild? row30343Orientation.signs box30343_2_gram0_right 0 0 1 7 (-15404415394584) false = box30343_2_gram14_left := by decide +kernel

private def box30343_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_2_gram0_right 0 0 1 7 (-15404415394584) true).map Grid.toRows)
private def box30343_2_gram14_right : Option (Grid 12) := box30343_2_gram14_rightRows.map Grid.ofRows
private theorem box30343_2_gram14_right_eq : splitChild? row30343Orientation.signs box30343_2_gram0_right 0 0 1 7 (-15404415394584) true = box30343_2_gram14_right := by decide +kernel

private theorem box30343_2_gram15_run : box30343_2_gram14_left.bind (run row30343Orientation.signs 0 0x0) = box30343_2_gram14_left :=
  run_from_zero row30343Orientation.signs 0 box30343_2_gram14_left

private def box30343_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_2_gram14_left 0 0 4 7 (-69658443580149) false).map Grid.toRows)
private def box30343_2_gram15_left : Option (Grid 12) := box30343_2_gram15_leftRows.map Grid.ofRows
private theorem box30343_2_gram15_left_eq : splitChild? row30343Orientation.signs box30343_2_gram14_left 0 0 4 7 (-69658443580149) false = box30343_2_gram15_left := by decide +kernel

private def box30343_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_2_gram14_left 0 0 4 7 (-69658443580149) true).map Grid.toRows)
private def box30343_2_gram15_right : Option (Grid 12) := box30343_2_gram15_rightRows.map Grid.ofRows
private theorem box30343_2_gram15_right_eq : splitChild? row30343Orientation.signs box30343_2_gram14_left 0 0 4 7 (-69658443580149) true = box30343_2_gram15_right := by decide +kernel

private def box30343_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_2_gram15_left.bind (run row30343Orientation.signs 32 0x918474ba3197219792a6a296a9b497b481b49184ba74b17454b17251213074ba63b8b694ba7474bab6a864a83197a8948794ba74b17474ba64a9a9b497b481b4ba74b17474baa9b8819787b475b4ba74b374))).map Grid.toRows)
private def box30343_2_gram16_run0 : Option (Grid 12) := box30343_2_gram16_run0Rows.map Grid.ofRows
private theorem box30343_2_gram16_run0_eq : (box30343_2_gram15_left.bind (run row30343Orientation.signs 32 0x918474ba3197219792a6a296a9b497b481b49184ba74b17454b17251213074ba63b8b694ba7474bab6a864a83197a8948794ba74b17474ba64a9a9b497b481b4ba74b17474baa9b8819787b475b4ba74b374)) = box30343_2_gram16_run0 := by decide +kernel

private def box30343_2_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_2_gram16_run0.bind (run row30343Orientation.signs 9 0x918474ba3197219792a6a296a9b497b481b4))).map Grid.toRows)
private def box30343_2_gram16_run32 : Option (Grid 12) := box30343_2_gram16_run32Rows.map Grid.ofRows
private theorem box30343_2_gram16_run32_eq : (box30343_2_gram16_run0.bind (run row30343Orientation.signs 9 0x918474ba3197219792a6a296a9b497b481b4)) = box30343_2_gram16_run32 := by decide +kernel

private theorem box30343_2_gram16_run : box30343_2_gram15_left.bind (run row30343Orientation.signs 41 0x918474ba3197219792a6a296a9b497b481b49184ba74b17454b17251213074ba63b8b694ba7474bab6a864a83197a8948794ba74b17474ba64a9a9b497b481b4ba74b17474baa9b8819787b475b4ba74b374) = box30343_2_gram16_run32 :=
  run_from_eq row30343Orientation.signs 32 9 0x918474ba3197219792a6a296a9b497b481b49184ba74b17454b17251213074ba63b8b694ba7474bab6a864a83197a8948794ba74b17474ba64a9a9b497b481b4ba74b17474baa9b8819787b475b4ba74b374 box30343_2_gram16_run0_eq (box30343_2_gram16_run32_eq)

private def box30343_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_2_gram16_run32 0 0 1 7 (-45640443443863) false).map Grid.toRows)
private def box30343_2_gram16_left : Option (Grid 12) := box30343_2_gram16_leftRows.map Grid.ofRows
private theorem box30343_2_gram16_left_eq : splitChild? row30343Orientation.signs box30343_2_gram16_run32 0 0 1 7 (-45640443443863) false = box30343_2_gram16_left := by decide +kernel

private def box30343_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_2_gram16_run32 0 0 1 7 (-45640443443863) true).map Grid.toRows)
private def box30343_2_gram16_right : Option (Grid 12) := box30343_2_gram16_rightRows.map Grid.ofRows
private theorem box30343_2_gram16_right_eq : splitChild? row30343Orientation.signs box30343_2_gram16_run32 0 0 1 7 (-45640443443863) true = box30343_2_gram16_right := by decide +kernel

private def box30343_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_2_gram16_left.bind (run row30343Orientation.signs 26 0x109790747093906260329231321021936052904150414031321043b865a831972197b38792a6a9b487b4a5b4a894ba7472512130))).map Grid.toRows)
private def box30343_2_gram17_run0 : Option (Grid 12) := box30343_2_gram17_run0Rows.map Grid.ofRows
private theorem box30343_2_gram17_run0_eq : (box30343_2_gram16_left.bind (run row30343Orientation.signs 26 0x109790747093906260329231321021936052904150414031321043b865a831972197b38792a6a9b487b4a5b4a894ba7472512130)) = box30343_2_gram17_run0 := by decide +kernel

private theorem box30343_2_gram17_run : box30343_2_gram16_left.bind (run row30343Orientation.signs 26 0x109790747093906260329231321021936052904150414031321043b865a831972197b38792a6a9b487b4a5b4a894ba7472512130) = box30343_2_gram17_run0 :=
  box30343_2_gram17_run0_eq

def box30343_2_gram17 : Tree 12 := .close 26 0x109790747093906260329231321021936052904150414031321043b865a831972197b38792a6a9b487b4a5b4a894ba7472512130
private theorem box30343_2_gram17_checked : box30343_2_gram17.checkToFrom row30343Orientation.signs (fun _ => false) box30343_2_gram16_left = true :=
  Tree.checkToFrom_close_eq box30343_2_gram17_run (by decide +kernel)

private def box30343_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_2_gram16_right.bind (run row30343Orientation.signs 14 0xa962a2919231213032103197219792a6a296a9b4ba74a17472512130))).map Grid.toRows)
private def box30343_2_gram18_run0 : Option (Grid 12) := box30343_2_gram18_run0Rows.map Grid.ofRows
private theorem box30343_2_gram18_run0_eq : (box30343_2_gram16_right.bind (run row30343Orientation.signs 14 0xa962a2919231213032103197219792a6a296a9b4ba74a17472512130)) = box30343_2_gram18_run0 := by decide +kernel

private theorem box30343_2_gram18_run : box30343_2_gram16_right.bind (run row30343Orientation.signs 14 0xa962a2919231213032103197219792a6a296a9b4ba74a17472512130) = box30343_2_gram18_run0 :=
  box30343_2_gram18_run0_eq

def box30343_2_gram18 : Tree 12 := .close 14 0xa962a2919231213032103197219792a6a296a9b4ba74a17472512130
private theorem box30343_2_gram18_checked : box30343_2_gram18.checkToFrom row30343Orientation.signs (fun _ => false) box30343_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box30343_2_gram18_run (by decide +kernel)

def box30343_2_gram16 : Tree 12 := .split 41 0x918474ba3197219792a6a296a9b497b481b49184ba74b17454b17251213074ba63b8b694ba7474bab6a864a83197a8948794ba74b17474ba64a9a9b497b481b4ba74b17474baa9b8819787b475b4ba74b374 1 7 (-45640443443863) box30343_2_gram17 box30343_2_gram18
private theorem box30343_2_gram16_checked : box30343_2_gram16.checkToFrom row30343Orientation.signs (fun _ => false) box30343_2_gram15_left = true :=
  Tree.checkToFrom_split_eq box30343_2_gram16_run box30343_2_gram16_left_eq box30343_2_gram16_right_eq box30343_2_gram17_checked box30343_2_gram18_checked

private def box30343_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_2_gram15_right.bind (run row30343Orientation.signs 9 0x75b4708354b143b8b38787b48794ba74b174))).map Grid.toRows)
private def box30343_2_gram19_run0 : Option (Grid 12) := box30343_2_gram19_run0Rows.map Grid.ofRows
private theorem box30343_2_gram19_run0_eq : (box30343_2_gram15_right.bind (run row30343Orientation.signs 9 0x75b4708354b143b8b38787b48794ba74b174)) = box30343_2_gram19_run0 := by decide +kernel

private theorem box30343_2_gram19_run : box30343_2_gram15_right.bind (run row30343Orientation.signs 9 0x75b4708354b143b8b38787b48794ba74b174) = box30343_2_gram19_run0 :=
  box30343_2_gram19_run0_eq

private def box30343_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_2_gram19_run0 0 0 1 7 (-45640443443863) false).map Grid.toRows)
private def box30343_2_gram19_left : Option (Grid 12) := box30343_2_gram19_leftRows.map Grid.ofRows
private theorem box30343_2_gram19_left_eq : splitChild? row30343Orientation.signs box30343_2_gram19_run0 0 0 1 7 (-45640443443863) false = box30343_2_gram19_left := by decide +kernel

private def box30343_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_2_gram19_run0 0 0 1 7 (-45640443443863) true).map Grid.toRows)
private def box30343_2_gram19_right : Option (Grid 12) := box30343_2_gram19_rightRows.map Grid.ofRows
private theorem box30343_2_gram19_right_eq : splitChild? row30343Orientation.signs box30343_2_gram19_run0 0 0 1 7 (-45640443443863) true = box30343_2_gram19_right := by decide +kernel

private def box30343_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_2_gram19_left.bind (run row30343Orientation.signs 31 0x408585b4508480548073408154717051508685b481b48073605270515041403181b965a83197a5b475b491b4b154547175b4547175b4547175b4b1745471))).map Grid.toRows)
private def box30343_2_gram20_run0 : Option (Grid 12) := box30343_2_gram20_run0Rows.map Grid.ofRows
private theorem box30343_2_gram20_run0_eq : (box30343_2_gram19_left.bind (run row30343Orientation.signs 31 0x408585b4508480548073408154717051508685b481b48073605270515041403181b965a83197a5b475b491b4b154547175b4547175b4547175b4b1745471)) = box30343_2_gram20_run0 := by decide +kernel

private theorem box30343_2_gram20_run : box30343_2_gram19_left.bind (run row30343Orientation.signs 31 0x408585b4508480548073408154717051508685b481b48073605270515041403181b965a83197a5b475b491b4b154547175b4547175b4547175b4b1745471) = box30343_2_gram20_run0 :=
  box30343_2_gram20_run0_eq

def box30343_2_gram20 : Tree 12 := .close 31 0x408585b4508480548073408154717051508685b481b48073605270515041403181b965a83197a5b475b491b4b154547175b4547175b4547175b4b1745471
private theorem box30343_2_gram20_checked : box30343_2_gram20.checkToFrom row30343Orientation.signs (fun _ => false) box30343_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box30343_2_gram20_run (by decide +kernel)

private def box30343_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_2_gram19_right.bind (run row30343Orientation.signs 22 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b45471))).map Grid.toRows)
private def box30343_2_gram21_run0 : Option (Grid 12) := box30343_2_gram21_run0Rows.map Grid.ofRows
private theorem box30343_2_gram21_run0_eq : (box30343_2_gram19_right.bind (run row30343Orientation.signs 22 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b45471)) = box30343_2_gram21_run0 := by decide +kernel

private theorem box30343_2_gram21_run : box30343_2_gram19_right.bind (run row30343Orientation.signs 22 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b45471) = box30343_2_gram21_run0 :=
  box30343_2_gram21_run0_eq

private def box30343_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_2_gram21_run0 0 0 4 7 (-42705986752018) false).map Grid.toRows)
private def box30343_2_gram21_left : Option (Grid 12) := box30343_2_gram21_leftRows.map Grid.ofRows
private theorem box30343_2_gram21_left_eq : splitChild? row30343Orientation.signs box30343_2_gram21_run0 0 0 4 7 (-42705986752018) false = box30343_2_gram21_left := by decide +kernel

private def box30343_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_2_gram21_run0 0 0 4 7 (-42705986752018) true).map Grid.toRows)
private def box30343_2_gram21_right : Option (Grid 12) := box30343_2_gram21_rightRows.map Grid.ofRows
private theorem box30343_2_gram21_right_eq : splitChild? row30343Orientation.signs box30343_2_gram21_run0 0 0 4 7 (-42705986752018) true = box30343_2_gram21_right := by decide +kernel

private def box30343_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_2_gram21_left.bind (run row30343Orientation.signs 28 0x408540755074805470938073906250626052705190415041403193b843b865a8b3973197b387a8b497b487b4a5b475b491b4ba74b1745471))).map Grid.toRows)
private def box30343_2_gram22_run0 : Option (Grid 12) := box30343_2_gram22_run0Rows.map Grid.ofRows
private theorem box30343_2_gram22_run0_eq : (box30343_2_gram21_left.bind (run row30343Orientation.signs 28 0x408540755074805470938073906250626052705190415041403193b843b865a8b3973197b387a8b497b487b4a5b475b491b4ba74b1745471)) = box30343_2_gram22_run0 := by decide +kernel

private theorem box30343_2_gram22_run : box30343_2_gram21_left.bind (run row30343Orientation.signs 28 0x408540755074805470938073906250626052705190415041403193b843b865a8b3973197b387a8b497b487b4a5b475b491b4ba74b1745471) = box30343_2_gram22_run0 :=
  box30343_2_gram22_run0_eq

def box30343_2_gram22 : Tree 12 := .close 28 0x408540755074805470938073906250626052705190415041403193b843b865a8b3973197b387a8b497b487b4a5b475b491b4ba74b1745471
private theorem box30343_2_gram22_checked : box30343_2_gram22.checkToFrom row30343Orientation.signs (fun _ => false) box30343_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box30343_2_gram22_run (by decide +kernel)

private def box30343_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_2_gram21_right.bind (run row30343Orientation.signs 17 0x805440838073547170515041403143b8b3974397319797b487b485b475b491745471))).map Grid.toRows)
private def box30343_2_gram23_run0 : Option (Grid 12) := box30343_2_gram23_run0Rows.map Grid.ofRows
private theorem box30343_2_gram23_run0_eq : (box30343_2_gram21_right.bind (run row30343Orientation.signs 17 0x805440838073547170515041403143b8b3974397319797b487b485b475b491745471)) = box30343_2_gram23_run0 := by decide +kernel

private theorem box30343_2_gram23_run : box30343_2_gram21_right.bind (run row30343Orientation.signs 17 0x805440838073547170515041403143b8b3974397319797b487b485b475b491745471) = box30343_2_gram23_run0 :=
  box30343_2_gram23_run0_eq

def box30343_2_gram23 : Tree 12 := .close 17 0x805440838073547170515041403143b8b3974397319797b487b485b475b491745471
private theorem box30343_2_gram23_checked : box30343_2_gram23.checkToFrom row30343Orientation.signs (fun _ => false) box30343_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box30343_2_gram23_run (by decide +kernel)

def box30343_2_gram21 : Tree 12 := .split 22 0x75b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b4547175b45471 4 7 (-42705986752018) box30343_2_gram22 box30343_2_gram23
private theorem box30343_2_gram21_checked : box30343_2_gram21.checkToFrom row30343Orientation.signs (fun _ => false) box30343_2_gram19_right = true :=
  Tree.checkToFrom_split_eq box30343_2_gram21_run box30343_2_gram21_left_eq box30343_2_gram21_right_eq box30343_2_gram22_checked box30343_2_gram23_checked

def box30343_2_gram19 : Tree 12 := .split 9 0x75b4708354b143b8b38787b48794ba74b174 1 7 (-45640443443863) box30343_2_gram20 box30343_2_gram21
private theorem box30343_2_gram19_checked : box30343_2_gram19.checkToFrom row30343Orientation.signs (fun _ => false) box30343_2_gram15_right = true :=
  Tree.checkToFrom_split_eq box30343_2_gram19_run box30343_2_gram19_left_eq box30343_2_gram19_right_eq box30343_2_gram20_checked box30343_2_gram21_checked

def box30343_2_gram15 : Tree 12 := .split 0 0x0 4 7 (-69658443580149) box30343_2_gram16 box30343_2_gram19
private theorem box30343_2_gram15_checked : box30343_2_gram15.checkToFrom row30343Orientation.signs (fun _ => false) box30343_2_gram14_left = true :=
  Tree.checkToFrom_split_eq box30343_2_gram15_run box30343_2_gram15_left_eq box30343_2_gram15_right_eq box30343_2_gram16_checked box30343_2_gram19_checked

private def box30343_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_2_gram14_right.bind (run row30343Orientation.signs 12 0x50212130321081b974b154b121303197b17474b1b17474b1))).map Grid.toRows)
private def box30343_2_gram24_run0 : Option (Grid 12) := box30343_2_gram24_run0Rows.map Grid.ofRows
private theorem box30343_2_gram24_run0_eq : (box30343_2_gram14_right.bind (run row30343Orientation.signs 12 0x50212130321081b974b154b121303197b17474b1b17474b1)) = box30343_2_gram24_run0 := by decide +kernel

private theorem box30343_2_gram24_run : box30343_2_gram14_right.bind (run row30343Orientation.signs 12 0x50212130321081b974b154b121303197b17474b1b17474b1) = box30343_2_gram24_run0 :=
  box30343_2_gram24_run0_eq

private def box30343_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_2_gram24_run0 0 0 4 7 (-52673622995832) false).map Grid.toRows)
private def box30343_2_gram24_left : Option (Grid 12) := box30343_2_gram24_leftRows.map Grid.ofRows
private theorem box30343_2_gram24_left_eq : splitChild? row30343Orientation.signs box30343_2_gram24_run0 0 0 4 7 (-52673622995832) false = box30343_2_gram24_left := by decide +kernel

private def box30343_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_2_gram24_run0 0 0 4 7 (-52673622995832) true).map Grid.toRows)
private def box30343_2_gram24_right : Option (Grid 12) := box30343_2_gram24_rightRows.map Grid.ofRows
private theorem box30343_2_gram24_right_eq : splitChild? row30343Orientation.signs box30343_2_gram24_run0 0 0 4 7 (-52673622995832) true = box30343_2_gram24_right := by decide +kernel

private def box30343_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_2_gram24_left.bind (run row30343Orientation.signs 32 0x613063203120321021ba61a963b8b6a8b387a296a9b4a8b487b4ba74a174605274b1a9719271725165a8a8b497b4a5b475b491b471b461a48794ba74b174a174))).map Grid.toRows)
private def box30343_2_gram25_run0 : Option (Grid 12) := box30343_2_gram25_run0Rows.map Grid.ofRows
private theorem box30343_2_gram25_run0_eq : (box30343_2_gram24_left.bind (run row30343Orientation.signs 32 0x613063203120321021ba61a963b8b6a8b387a296a9b4a8b487b4ba74a174605274b1a9719271725165a8a8b497b4a5b475b491b471b461a48794ba74b174a174)) = box30343_2_gram25_run0 := by decide +kernel

private theorem box30343_2_gram25_run : box30343_2_gram24_left.bind (run row30343Orientation.signs 32 0x613063203120321021ba61a963b8b6a8b387a296a9b4a8b487b4ba74a174605274b1a9719271725165a8a8b497b4a5b475b491b471b461a48794ba74b174a174) = box30343_2_gram25_run0 :=
  box30343_2_gram25_run0_eq

def box30343_2_gram25 : Tree 12 := .close 32 0x613063203120321021ba61a963b8b6a8b387a296a9b4a8b487b4ba74a174605274b1a9719271725165a8a8b497b4a5b475b491b471b461a48794ba74b174a174
private theorem box30343_2_gram25_checked : box30343_2_gram25.checkToFrom row30343Orientation.signs (fun _ => false) box30343_2_gram24_left = true :=
  Tree.checkToFrom_close_eq box30343_2_gram25_run (by decide +kernel)

private def box30343_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_2_gram24_right.bind (run row30343Orientation.signs 17 0x72a675b4b083708354b18031403143b876a8b397b38797b487b481b48794ba74b174))).map Grid.toRows)
private def box30343_2_gram26_run0 : Option (Grid 12) := box30343_2_gram26_run0Rows.map Grid.ofRows
private theorem box30343_2_gram26_run0_eq : (box30343_2_gram24_right.bind (run row30343Orientation.signs 17 0x72a675b4b083708354b18031403143b876a8b397b38797b487b481b48794ba74b174)) = box30343_2_gram26_run0 := by decide +kernel

private theorem box30343_2_gram26_run : box30343_2_gram24_right.bind (run row30343Orientation.signs 17 0x72a675b4b083708354b18031403143b876a8b397b38797b487b481b48794ba74b174) = box30343_2_gram26_run0 :=
  box30343_2_gram26_run0_eq

private def box30343_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_2_gram26_run0 0 0 1 7 (10399369242635) false).map Grid.toRows)
private def box30343_2_gram26_left : Option (Grid 12) := box30343_2_gram26_leftRows.map Grid.ofRows
private theorem box30343_2_gram26_left_eq : splitChild? row30343Orientation.signs box30343_2_gram26_run0 0 0 1 7 (10399369242635) false = box30343_2_gram26_left := by decide +kernel

private def box30343_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_2_gram26_run0 0 0 1 7 (10399369242635) true).map Grid.toRows)
private def box30343_2_gram26_right : Option (Grid 12) := box30343_2_gram26_rightRows.map Grid.ofRows
private theorem box30343_2_gram26_right_eq : splitChild? row30343Orientation.signs box30343_2_gram26_run0 0 0 1 7 (10399369242635) true = box30343_2_gram26_right := by decide +kernel

private def box30343_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_2_gram26_left.bind (run row30343Orientation.signs 31 0x9062605292717251652060a875b4a0b450b4b08490848073a0b154714071b051705175b450b491845074b04354714071b051a04175b4a1b4b174a1745471))).map Grid.toRows)
private def box30343_2_gram27_run0 : Option (Grid 12) := box30343_2_gram27_run0Rows.map Grid.ofRows
private theorem box30343_2_gram27_run0_eq : (box30343_2_gram26_left.bind (run row30343Orientation.signs 31 0x9062605292717251652060a875b4a0b450b4b08490848073a0b154714071b051705175b450b491845074b04354714071b051a04175b4a1b4b174a1745471)) = box30343_2_gram27_run0 := by decide +kernel

private theorem box30343_2_gram27_run : box30343_2_gram26_left.bind (run row30343Orientation.signs 31 0x9062605292717251652060a875b4a0b450b4b08490848073a0b154714071b051705175b450b491845074b04354714071b051a04175b4a1b4b174a1745471) = box30343_2_gram27_run0 :=
  box30343_2_gram27_run0_eq

def box30343_2_gram27 : Tree 12 := .close 31 0x9062605292717251652060a875b4a0b450b4b08490848073a0b154714071b051705175b450b491845074b04354714071b051a04175b4a1b4b174a1745471
private theorem box30343_2_gram27_checked : box30343_2_gram27.checkToFrom row30343Orientation.signs (fun _ => false) box30343_2_gram26_left = true :=
  Tree.checkToFrom_close_eq box30343_2_gram27_run (by decide +kernel)

private def box30343_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_2_gram26_right.bind (run row30343Orientation.signs 18 0x9271725175b4a9715471719393b8b397319775b4719397b154719184719381b4b174a174))).map Grid.toRows)
private def box30343_2_gram28_run0 : Option (Grid 12) := box30343_2_gram28_run0Rows.map Grid.ofRows
private theorem box30343_2_gram28_run0_eq : (box30343_2_gram26_right.bind (run row30343Orientation.signs 18 0x9271725175b4a9715471719393b8b397319775b4719397b154719184719381b4b174a174)) = box30343_2_gram28_run0 := by decide +kernel

private theorem box30343_2_gram28_run : box30343_2_gram26_right.bind (run row30343Orientation.signs 18 0x9271725175b4a9715471719393b8b397319775b4719397b154719184719381b4b174a174) = box30343_2_gram28_run0 :=
  box30343_2_gram28_run0_eq

private def box30343_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_2_gram28_run0 0 0 4 7 (-34213576459859) false).map Grid.toRows)
private def box30343_2_gram28_left : Option (Grid 12) := box30343_2_gram28_leftRows.map Grid.ofRows
private theorem box30343_2_gram28_left_eq : splitChild? row30343Orientation.signs box30343_2_gram28_run0 0 0 4 7 (-34213576459859) false = box30343_2_gram28_left := by decide +kernel

private def box30343_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_2_gram28_run0 0 0 4 7 (-34213576459859) true).map Grid.toRows)
private def box30343_2_gram28_right : Option (Grid 12) := box30343_2_gram28_rightRows.map Grid.ofRows
private theorem box30343_2_gram28_right_eq : splitChild? row30343Orientation.signs box30343_2_gram28_run0 0 0 4 7 (-34213576459859) true = box30343_2_gram28_right := by decide +kernel

private def box30343_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_2_gram28_left.bind (run row30343Orientation.signs 9 0x312021a9319792a6a296a9b497b4ba74a174))).map Grid.toRows)
private def box30343_2_gram29_run0 : Option (Grid 12) := box30343_2_gram29_run0Rows.map Grid.ofRows
private theorem box30343_2_gram29_run0_eq : (box30343_2_gram28_left.bind (run row30343Orientation.signs 9 0x312021a9319792a6a296a9b497b4ba74a174)) = box30343_2_gram29_run0 := by decide +kernel

private theorem box30343_2_gram29_run : box30343_2_gram28_left.bind (run row30343Orientation.signs 9 0x312021a9319792a6a296a9b497b4ba74a174) = box30343_2_gram29_run0 :=
  box30343_2_gram29_run0_eq

def box30343_2_gram29 : Tree 12 := .close 9 0x312021a9319792a6a296a9b497b4ba74a174
private theorem box30343_2_gram29_checked : box30343_2_gram29.checkToFrom row30343Orientation.signs (fun _ => false) box30343_2_gram28_left = true :=
  Tree.checkToFrom_close_eq box30343_2_gram29_run (by decide +kernel)

private def box30343_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_2_gram28_right.bind (run row30343Orientation.signs 20 0xb4323291427121304210321021a993b843b8b3973197b38792a642a6a296a9b497b487b4ba74a174))).map Grid.toRows)
private def box30343_2_gram30_run0 : Option (Grid 12) := box30343_2_gram30_run0Rows.map Grid.ofRows
private theorem box30343_2_gram30_run0_eq : (box30343_2_gram28_right.bind (run row30343Orientation.signs 20 0xb4323291427121304210321021a993b843b8b3973197b38792a642a6a296a9b497b487b4ba74a174)) = box30343_2_gram30_run0 := by decide +kernel

private theorem box30343_2_gram30_run : box30343_2_gram28_right.bind (run row30343Orientation.signs 20 0xb4323291427121304210321021a993b843b8b3973197b38792a642a6a296a9b497b487b4ba74a174) = box30343_2_gram30_run0 :=
  box30343_2_gram30_run0_eq

def box30343_2_gram30 : Tree 12 := .close 20 0xb4323291427121304210321021a993b843b8b3973197b38792a642a6a296a9b497b487b4ba74a174
private theorem box30343_2_gram30_checked : box30343_2_gram30.checkToFrom row30343Orientation.signs (fun _ => false) box30343_2_gram28_right = true :=
  Tree.checkToFrom_close_eq box30343_2_gram30_run (by decide +kernel)

def box30343_2_gram28 : Tree 12 := .split 18 0x9271725175b4a9715471719393b8b397319775b4719397b154719184719381b4b174a174 4 7 (-34213576459859) box30343_2_gram29 box30343_2_gram30
private theorem box30343_2_gram28_checked : box30343_2_gram28.checkToFrom row30343Orientation.signs (fun _ => false) box30343_2_gram26_right = true :=
  Tree.checkToFrom_split_eq box30343_2_gram28_run box30343_2_gram28_left_eq box30343_2_gram28_right_eq box30343_2_gram29_checked box30343_2_gram30_checked

def box30343_2_gram26 : Tree 12 := .split 17 0x72a675b4b083708354b18031403143b876a8b397b38797b487b481b48794ba74b174 1 7 (10399369242635) box30343_2_gram27 box30343_2_gram28
private theorem box30343_2_gram26_checked : box30343_2_gram26.checkToFrom row30343Orientation.signs (fun _ => false) box30343_2_gram24_right = true :=
  Tree.checkToFrom_split_eq box30343_2_gram26_run box30343_2_gram26_left_eq box30343_2_gram26_right_eq box30343_2_gram27_checked box30343_2_gram28_checked

def box30343_2_gram24 : Tree 12 := .split 12 0x50212130321081b974b154b121303197b17474b1b17474b1 4 7 (-52673622995832) box30343_2_gram25 box30343_2_gram26
private theorem box30343_2_gram24_checked : box30343_2_gram24.checkToFrom row30343Orientation.signs (fun _ => false) box30343_2_gram14_right = true :=
  Tree.checkToFrom_split_eq box30343_2_gram24_run box30343_2_gram24_left_eq box30343_2_gram24_right_eq box30343_2_gram25_checked box30343_2_gram26_checked

def box30343_2_gram14 : Tree 12 := .split 0 0x0 1 7 (-15404415394584) box30343_2_gram15 box30343_2_gram24
private theorem box30343_2_gram14_checked : box30343_2_gram14.checkToFrom row30343Orientation.signs (fun _ => false) box30343_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box30343_2_gram14_run box30343_2_gram14_left_eq box30343_2_gram14_right_eq box30343_2_gram15_checked box30343_2_gram24_checked

def box30343_2_gram0 : Tree 12 := .split 12 0x54b174ba6398b3974397a1b471b4ba74b154749354b17230 1 7 (-75876471493141) box30343_2_gram1 box30343_2_gram14
private theorem box30343_2_gram0_checked : box30343_2_gram0.checkToFrom row30343Orientation.signs (fun _ => false) box30343_2_start = true :=
  Tree.checkToFrom_split_eq box30343_2_gram0_run box30343_2_gram0_left_eq box30343_2_gram0_right_eq box30343_2_gram1_checked box30343_2_gram14_checked

def box30343_2 : CoherenceTree 12 := .box box30343_2_gram0

theorem box30343_2_checked : box30343_2.withAngles row30343Pattern row30343Orientation.signs row30343Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30343Pattern) (s := row30343Orientation.signs) (cuts := row30343Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box30343_2_gram0)
    box30343_2_start_eq box30343_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
