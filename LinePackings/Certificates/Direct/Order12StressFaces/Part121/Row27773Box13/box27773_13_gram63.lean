module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box13.Bounds

/-! # Gram checks for row 27773 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram62_left.bind (run row27773Orientation.signs 2 0xa2878271))).map Grid.toRows)
private def box27773_13_gram63_run0 : Option (Grid 12) := box27773_13_gram63_run0Rows.map Grid.ofRows
private theorem box27773_13_gram63_run0_eq : (box27773_13_gram62_left.bind (run row27773Orientation.signs 2 0xa2878271)) = box27773_13_gram63_run0 := by decide +kernel

private theorem box27773_13_gram63_run : box27773_13_gram62_left.bind (run row27773Orientation.signs 2 0xa2878271) = box27773_13_gram63_run0 :=
  box27773_13_gram63_run0_eq

private def box27773_13_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram63_run0 0 0 0 5 (142481401950508) false).map Grid.toRows)
private def box27773_13_gram63_left : Option (Grid 12) := box27773_13_gram63_leftRows.map Grid.ofRows
private theorem box27773_13_gram63_left_eq : splitChild? row27773Orientation.signs box27773_13_gram63_run0 0 0 0 5 (142481401950508) false = box27773_13_gram63_left := by decide +kernel

private def box27773_13_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram63_run0 0 0 0 5 (142481401950508) true).map Grid.toRows)
private def box27773_13_gram63_right : Option (Grid 12) := box27773_13_gram63_rightRows.map Grid.ofRows
private theorem box27773_13_gram63_right_eq : splitChild? row27773Orientation.signs box27773_13_gram63_run0 0 0 0 5 (142481401950508) true = box27773_13_gram63_right := by decide +kernel

private def box27773_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram63_left.bind (run row27773Orientation.signs 1 0x7642))).map Grid.toRows)
private def box27773_13_gram64_run0 : Option (Grid 12) := box27773_13_gram64_run0Rows.map Grid.ofRows
private theorem box27773_13_gram64_run0_eq : (box27773_13_gram63_left.bind (run row27773Orientation.signs 1 0x7642)) = box27773_13_gram64_run0 := by decide +kernel

private theorem box27773_13_gram64_run : box27773_13_gram63_left.bind (run row27773Orientation.signs 1 0x7642) = box27773_13_gram64_run0 :=
  box27773_13_gram64_run0_eq

private def box27773_13_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram64_run0 0 0 1 2 (43664604216673) false).map Grid.toRows)
private def box27773_13_gram64_left : Option (Grid 12) := box27773_13_gram64_leftRows.map Grid.ofRows
private theorem box27773_13_gram64_left_eq : splitChild? row27773Orientation.signs box27773_13_gram64_run0 0 0 1 2 (43664604216673) false = box27773_13_gram64_left := by decide +kernel

private def box27773_13_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram64_run0 0 0 1 2 (43664604216673) true).map Grid.toRows)
private def box27773_13_gram64_right : Option (Grid 12) := box27773_13_gram64_rightRows.map Grid.ofRows
private theorem box27773_13_gram64_right_eq : splitChild? row27773Orientation.signs box27773_13_gram64_run0 0 0 1 2 (43664604216673) true = box27773_13_gram64_right := by decide +kernel

private def box27773_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram64_left.bind (run row27773Orientation.signs 4 0xa265a28152103210))).map Grid.toRows)
private def box27773_13_gram65_run0 : Option (Grid 12) := box27773_13_gram65_run0Rows.map Grid.ofRows
private theorem box27773_13_gram65_run0_eq : (box27773_13_gram64_left.bind (run row27773Orientation.signs 4 0xa265a28152103210)) = box27773_13_gram65_run0 := by decide +kernel

private theorem box27773_13_gram65_run : box27773_13_gram64_left.bind (run row27773Orientation.signs 4 0xa265a28152103210) = box27773_13_gram65_run0 :=
  box27773_13_gram65_run0_eq

private def box27773_13_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram65_run0 0 0 0 5 (131401637969664) false).map Grid.toRows)
private def box27773_13_gram65_left : Option (Grid 12) := box27773_13_gram65_leftRows.map Grid.ofRows
private theorem box27773_13_gram65_left_eq : splitChild? row27773Orientation.signs box27773_13_gram65_run0 0 0 0 5 (131401637969664) false = box27773_13_gram65_left := by decide +kernel

private def box27773_13_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram65_run0 0 0 0 5 (131401637969664) true).map Grid.toRows)
private def box27773_13_gram65_right : Option (Grid 12) := box27773_13_gram65_rightRows.map Grid.ofRows
private theorem box27773_13_gram65_right_eq : splitChild? row27773Orientation.signs box27773_13_gram65_run0 0 0 0 5 (131401637969664) true = box27773_13_gram65_right := by decide +kernel

private def box27773_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram65_left.bind (run row27773Orientation.signs 32 0x50a3a053a38282a1a2818271a321a021a210a365a06571546072a15270428132a2818271a621752163406120a2104276a065715463726072764270428132a2818271a62175217321427671548132a28182717621756471546154705464726152605275324251405175217321325053105210))).map Grid.toRows)
private def box27773_13_gram66_run0 : Option (Grid 12) := box27773_13_gram66_run0Rows.map Grid.ofRows
private theorem box27773_13_gram66_run0_eq : (box27773_13_gram65_left.bind (run row27773Orientation.signs 32 0x50a3a053a38282a1a2818271a321a021a210a365a06571546072a15270428132a2818271a621752163406120a2104276a065715463726072764270428132a2818271a62175217321427671548132a28182717621756471546154705464726152605275324251405175217321325053105210)) = box27773_13_gram66_run0 := by decide +kernel

private def box27773_13_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram66_run0.bind (run row27773Orientation.signs 25 0x50a3a053a38282a1a2818271a321a021a210a365a06571546072a15270428132a2818271a621752163406120a2104276a065))).map Grid.toRows)
private def box27773_13_gram66_run32 : Option (Grid 12) := box27773_13_gram66_run32Rows.map Grid.ofRows
private theorem box27773_13_gram66_run32_eq : (box27773_13_gram66_run0.bind (run row27773Orientation.signs 25 0x50a3a053a38282a1a2818271a321a021a210a365a06571546072a15270428132a2818271a621752163406120a2104276a065)) = box27773_13_gram66_run32 := by decide +kernel

private theorem box27773_13_gram66_run : box27773_13_gram65_left.bind (run row27773Orientation.signs 57 0x50a3a053a38282a1a2818271a321a021a210a365a06571546072a15270428132a2818271a621752163406120a2104276a065715463726072764270428132a2818271a62175217321427671548132a28182717621756471546154705464726152605275324251405175217321325053105210) = box27773_13_gram66_run32 :=
  run_from_eq row27773Orientation.signs 32 25 0x50a3a053a38282a1a2818271a321a021a210a365a06571546072a15270428132a2818271a621752163406120a2104276a065715463726072764270428132a2818271a62175217321427671548132a28182717621756471546154705464726152605275324251405175217321325053105210 box27773_13_gram66_run0_eq (box27773_13_gram66_run32_eq)

def box27773_13_gram66 : Tree 12 := .close 57 0x50a3a053a38282a1a2818271a321a021a210a365a06571546072a15270428132a2818271a621752163406120a2104276a065715463726072764270428132a2818271a62175217321427671548132a28182717621756471546154705464726152605275324251405175217321325053105210
private theorem box27773_13_gram66_checked : box27773_13_gram66.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram65_left = true :=
  Tree.checkToFrom_close_eq box27773_13_gram66_run (by decide +kernel)

private def box27773_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram65_right.bind (run row27773Orientation.signs 8 0x43909053435061509540605240515310))).map Grid.toRows)
private def box27773_13_gram67_run0 : Option (Grid 12) := box27773_13_gram67_run0Rows.map Grid.ofRows
private theorem box27773_13_gram67_run0_eq : (box27773_13_gram65_right.bind (run row27773Orientation.signs 8 0x43909053435061509540605240515310)) = box27773_13_gram67_run0 := by decide +kernel

private theorem box27773_13_gram67_run : box27773_13_gram65_right.bind (run row27773Orientation.signs 8 0x43909053435061509540605240515310) = box27773_13_gram67_run0 :=
  box27773_13_gram67_run0_eq

private def box27773_13_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram67_run0 0 0 1 2 (35673448159500) false).map Grid.toRows)
private def box27773_13_gram67_left : Option (Grid 12) := box27773_13_gram67_leftRows.map Grid.ofRows
private theorem box27773_13_gram67_left_eq : splitChild? row27773Orientation.signs box27773_13_gram67_run0 0 0 1 2 (35673448159500) false = box27773_13_gram67_left := by decide +kernel

private def box27773_13_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram67_run0 0 0 1 2 (35673448159500) true).map Grid.toRows)
private def box27773_13_gram67_right : Option (Grid 12) := box27773_13_gram67_rightRows.map Grid.ofRows
private theorem box27773_13_gram67_right_eq : splitChild? row27773Orientation.signs box27773_13_gram67_run0 0 0 1 2 (35673448159500) true = box27773_13_gram67_right := by decide +kernel

private def box27773_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram67_left.bind (run row27773Orientation.signs 3 0x647242515210))).map Grid.toRows)
private def box27773_13_gram68_run0 : Option (Grid 12) := box27773_13_gram68_run0Rows.map Grid.ofRows
private theorem box27773_13_gram68_run0_eq : (box27773_13_gram67_left.bind (run row27773Orientation.signs 3 0x647242515210)) = box27773_13_gram68_run0 := by decide +kernel

private theorem box27773_13_gram68_run : box27773_13_gram67_left.bind (run row27773Orientation.signs 3 0x647242515210) = box27773_13_gram68_run0 :=
  box27773_13_gram68_run0_eq

def box27773_13_gram68 : Tree 12 := .close 3 0x647242515210
private theorem box27773_13_gram68_checked : box27773_13_gram68.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram67_left = true :=
  Tree.checkToFrom_close_eq box27773_13_gram68_run (by decide +kernel)

private def box27773_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram67_right.bind (run row27773Orientation.signs 32 0xa182a162813282a1a28182713271615073a8a2b6a365a165715461a260a2638263726072704276327532813282a1a2818271a721a621862173216321a021615073a8a2b6427686a560a5a365a165a065715461a263726072a1527042763285327532813282a1a2818271a721a621852173216321a021615073a8a2b6427660a5a365715461a26372a15276327532813282a1a2818271a721a6217321a0216150634073a8a2b660a5a365715461a26372a1527532813282a1a2818271a721a62176217521a3217321a02161506340a2b660a57154a152813282a1a2818271a6217521a021a2b67154a15275328132a2818271a621752173217154a15275328132a2818271752173216150a265b264715464726152605275328132703282714251a6217521732152103210))).map Grid.toRows)
private def box27773_13_gram69_run0 : Option (Grid 12) := box27773_13_gram69_run0Rows.map Grid.ofRows
private theorem box27773_13_gram69_run0_eq : (box27773_13_gram67_right.bind (run row27773Orientation.signs 32 0xa182a162813282a1a28182713271615073a8a2b6a365a165715461a260a2638263726072704276327532813282a1a2818271a721a621862173216321a021615073a8a2b6427686a560a5a365a165a065715461a263726072a1527042763285327532813282a1a2818271a721a621852173216321a021615073a8a2b6427660a5a365715461a26372a15276327532813282a1a2818271a721a6217321a0216150634073a8a2b660a5a365715461a26372a1527532813282a1a2818271a721a62176217521a3217321a02161506340a2b660a57154a152813282a1a2818271a6217521a021a2b67154a15275328132a2818271a621752173217154a15275328132a2818271752173216150a265b264715464726152605275328132703282714251a6217521732152103210)) = box27773_13_gram69_run0 := by decide +kernel

private def box27773_13_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram69_run0.bind (run row27773Orientation.signs 32 0xa182a162813282a1a28182713271615073a8a2b6a365a165715461a260a2638263726072704276327532813282a1a2818271a721a621862173216321a021615073a8a2b6427686a560a5a365a165a065715461a263726072a1527042763285327532813282a1a2818271a721a621852173216321a021615073a8a2b6427660a5a365715461a26372a15276327532813282a1a2818271a721a6217321a0216150634073a8a2b660a5a365715461a26372a1527532813282a1a2818271a721a62176217521a3217321a02161506340a2b660a57154a152813282a1a2818271a6217521a021a2b67154a152))).map Grid.toRows)
private def box27773_13_gram69_run32 : Option (Grid 12) := box27773_13_gram69_run32Rows.map Grid.ofRows
private theorem box27773_13_gram69_run32_eq : (box27773_13_gram69_run0.bind (run row27773Orientation.signs 32 0xa182a162813282a1a28182713271615073a8a2b6a365a165715461a260a2638263726072704276327532813282a1a2818271a721a621862173216321a021615073a8a2b6427686a560a5a365a165a065715461a263726072a1527042763285327532813282a1a2818271a721a621852173216321a021615073a8a2b6427660a5a365715461a26372a15276327532813282a1a2818271a721a6217321a0216150634073a8a2b660a5a365715461a26372a1527532813282a1a2818271a721a62176217521a3217321a02161506340a2b660a57154a152813282a1a2818271a6217521a021a2b67154a152)) = box27773_13_gram69_run32 := by decide +kernel

private def box27773_13_gram69_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram69_run32.bind (run row27773Orientation.signs 32 0xa182a162813282a1a28182713271615073a8a2b6a365a165715461a260a2638263726072704276327532813282a1a2818271a721a621862173216321a021615073a8a2b6427686a560a5a365a165a065715461a263726072a1527042763285327532813282a1a2818271a721a621852173216321a021615073a8a2b6427660a5a365715461a26372a15276327532813282a1a2818271a721a6217321a0216150634073a8a2b660a5a365))).map Grid.toRows)
private def box27773_13_gram69_run64 : Option (Grid 12) := box27773_13_gram69_run64Rows.map Grid.ofRows
private theorem box27773_13_gram69_run64_eq : (box27773_13_gram69_run32.bind (run row27773Orientation.signs 32 0xa182a162813282a1a28182713271615073a8a2b6a365a165715461a260a2638263726072704276327532813282a1a2818271a721a621862173216321a021615073a8a2b6427686a560a5a365a165a065715461a263726072a1527042763285327532813282a1a2818271a721a621852173216321a021615073a8a2b6427660a5a365715461a26372a15276327532813282a1a2818271a721a6217321a0216150634073a8a2b660a5a365)) = box27773_13_gram69_run64 := by decide +kernel

private def box27773_13_gram69_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram69_run64.bind (run row27773Orientation.signs 32 0xa182a162813282a1a28182713271615073a8a2b6a365a165715461a260a2638263726072704276327532813282a1a2818271a721a621862173216321a021615073a8a2b6427686a560a5a365a165a065715461a263726072a1527042763285327532813282a1a2818271))).map Grid.toRows)
private def box27773_13_gram69_run96 : Option (Grid 12) := box27773_13_gram69_run96Rows.map Grid.ofRows
private theorem box27773_13_gram69_run96_eq : (box27773_13_gram69_run64.bind (run row27773Orientation.signs 32 0xa182a162813282a1a28182713271615073a8a2b6a365a165715461a260a2638263726072704276327532813282a1a2818271a721a621862173216321a021615073a8a2b6427686a560a5a365a165a065715461a263726072a1527042763285327532813282a1a2818271)) = box27773_13_gram69_run96 := by decide +kernel

private def box27773_13_gram69_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram69_run96.bind (run row27773Orientation.signs 21 0xa182a162813282a1a28182713271615073a8a2b6a365a165715461a260a2638263726072704276327532))).map Grid.toRows)
private def box27773_13_gram69_run128 : Option (Grid 12) := box27773_13_gram69_run128Rows.map Grid.ofRows
private theorem box27773_13_gram69_run128_eq : (box27773_13_gram69_run96.bind (run row27773Orientation.signs 21 0xa182a162813282a1a28182713271615073a8a2b6a365a165715461a260a2638263726072704276327532)) = box27773_13_gram69_run128 := by decide +kernel

private theorem box27773_13_gram69_run : box27773_13_gram67_right.bind (run row27773Orientation.signs 149 0xa182a162813282a1a28182713271615073a8a2b6a365a165715461a260a2638263726072704276327532813282a1a2818271a721a621862173216321a021615073a8a2b6427686a560a5a365a165a065715461a263726072a1527042763285327532813282a1a2818271a721a621852173216321a021615073a8a2b6427660a5a365715461a26372a15276327532813282a1a2818271a721a6217321a0216150634073a8a2b660a5a365715461a26372a1527532813282a1a2818271a721a62176217521a3217321a02161506340a2b660a57154a152813282a1a2818271a6217521a021a2b67154a15275328132a2818271a621752173217154a15275328132a2818271752173216150a265b264715464726152605275328132703282714251a6217521732152103210) = box27773_13_gram69_run128 :=
  run_from_eq row27773Orientation.signs 32 117 0xa182a162813282a1a28182713271615073a8a2b6a365a165715461a260a2638263726072704276327532813282a1a2818271a721a621862173216321a021615073a8a2b6427686a560a5a365a165a065715461a263726072a1527042763285327532813282a1a2818271a721a621852173216321a021615073a8a2b6427660a5a365715461a26372a15276327532813282a1a2818271a721a6217321a0216150634073a8a2b660a5a365715461a26372a1527532813282a1a2818271a721a62176217521a3217321a02161506340a2b660a57154a152813282a1a2818271a6217521a021a2b67154a15275328132a2818271a621752173217154a15275328132a2818271752173216150a265b264715464726152605275328132703282714251a6217521732152103210 box27773_13_gram69_run0_eq (run_from_eq row27773Orientation.signs 32 85 0xa182a162813282a1a28182713271615073a8a2b6a365a165715461a260a2638263726072704276327532813282a1a2818271a721a621862173216321a021615073a8a2b6427686a560a5a365a165a065715461a263726072a1527042763285327532813282a1a2818271a721a621852173216321a021615073a8a2b6427660a5a365715461a26372a15276327532813282a1a2818271a721a6217321a0216150634073a8a2b660a5a365715461a26372a1527532813282a1a2818271a721a62176217521a3217321a02161506340a2b660a57154a152813282a1a2818271a6217521a021a2b67154a152 box27773_13_gram69_run32_eq (run_from_eq row27773Orientation.signs 32 53 0xa182a162813282a1a28182713271615073a8a2b6a365a165715461a260a2638263726072704276327532813282a1a2818271a721a621862173216321a021615073a8a2b6427686a560a5a365a165a065715461a263726072a1527042763285327532813282a1a2818271a721a621852173216321a021615073a8a2b6427660a5a365715461a26372a15276327532813282a1a2818271a721a6217321a0216150634073a8a2b660a5a365 box27773_13_gram69_run64_eq (run_from_eq row27773Orientation.signs 32 21 0xa182a162813282a1a28182713271615073a8a2b6a365a165715461a260a2638263726072704276327532813282a1a2818271a721a621862173216321a021615073a8a2b6427686a560a5a365a165a065715461a263726072a1527042763285327532813282a1a2818271 box27773_13_gram69_run96_eq (box27773_13_gram69_run128_eq))))

def box27773_13_gram69 : Tree 12 := .close 149 0xa182a162813282a1a28182713271615073a8a2b6a365a165715461a260a2638263726072704276327532813282a1a2818271a721a621862173216321a021615073a8a2b6427686a560a5a365a165a065715461a263726072a1527042763285327532813282a1a2818271a721a621852173216321a021615073a8a2b6427660a5a365715461a26372a15276327532813282a1a2818271a721a6217321a0216150634073a8a2b660a5a365715461a26372a1527532813282a1a2818271a721a62176217521a3217321a02161506340a2b660a57154a152813282a1a2818271a6217521a021a2b67154a15275328132a2818271a621752173217154a15275328132a2818271752173216150a265b264715464726152605275328132703282714251a6217521732152103210
private theorem box27773_13_gram69_checked : box27773_13_gram69.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram67_right = true :=
  Tree.checkToFrom_close_eq box27773_13_gram69_run (by decide +kernel)

def box27773_13_gram67 : Tree 12 := .split 8 0x43909053435061509540605240515310 1 2 (35673448159500) box27773_13_gram68 box27773_13_gram69
private theorem box27773_13_gram67_checked : box27773_13_gram67.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram65_right = true :=
  Tree.checkToFrom_split_eq box27773_13_gram67_run box27773_13_gram67_left_eq box27773_13_gram67_right_eq box27773_13_gram68_checked box27773_13_gram69_checked

def box27773_13_gram65 : Tree 12 := .split 4 0xa265a28152103210 0 5 (131401637969664) box27773_13_gram66 box27773_13_gram67
private theorem box27773_13_gram65_checked : box27773_13_gram65.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram64_left = true :=
  Tree.checkToFrom_split_eq box27773_13_gram65_run box27773_13_gram65_left_eq box27773_13_gram65_right_eq box27773_13_gram66_checked box27773_13_gram67_checked

private def box27773_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram64_right.bind (run row27773Orientation.signs 2 0xa2813210))).map Grid.toRows)
private def box27773_13_gram70_run0 : Option (Grid 12) := box27773_13_gram70_run0Rows.map Grid.ofRows
private theorem box27773_13_gram70_run0_eq : (box27773_13_gram64_right.bind (run row27773Orientation.signs 2 0xa2813210)) = box27773_13_gram70_run0 := by decide +kernel

private theorem box27773_13_gram70_run : box27773_13_gram64_right.bind (run row27773Orientation.signs 2 0xa2813210) = box27773_13_gram70_run0 :=
  box27773_13_gram70_run0_eq

private def box27773_13_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram70_run0 0 0 0 5 (131401637969664) false).map Grid.toRows)
private def box27773_13_gram70_left : Option (Grid 12) := box27773_13_gram70_leftRows.map Grid.ofRows
private theorem box27773_13_gram70_left_eq : splitChild? row27773Orientation.signs box27773_13_gram70_run0 0 0 0 5 (131401637969664) false = box27773_13_gram70_left := by decide +kernel

private def box27773_13_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram70_run0 0 0 0 5 (131401637969664) true).map Grid.toRows)
private def box27773_13_gram70_right : Option (Grid 12) := box27773_13_gram70_rightRows.map Grid.ofRows
private theorem box27773_13_gram70_right_eq : splitChild? row27773Orientation.signs box27773_13_gram70_run0 0 0 0 5 (131401637969664) true = box27773_13_gram70_right := by decide +kernel

private def box27773_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram70_left.bind (run row27773Orientation.signs 11 0xa695a265435061509540905361526052405153105210))).map Grid.toRows)
private def box27773_13_gram71_run0 : Option (Grid 12) := box27773_13_gram71_run0Rows.map Grid.ofRows
private theorem box27773_13_gram71_run0_eq : (box27773_13_gram70_left.bind (run row27773Orientation.signs 11 0xa695a265435061509540905361526052405153105210)) = box27773_13_gram71_run0 := by decide +kernel

private theorem box27773_13_gram71_run : box27773_13_gram70_left.bind (run row27773Orientation.signs 11 0xa695a265435061509540905361526052405153105210) = box27773_13_gram71_run0 :=
  box27773_13_gram71_run0_eq

private def box27773_13_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram71_run0 0 0 1 2 (51655760273845) false).map Grid.toRows)
private def box27773_13_gram71_left : Option (Grid 12) := box27773_13_gram71_leftRows.map Grid.ofRows
private theorem box27773_13_gram71_left_eq : splitChild? row27773Orientation.signs box27773_13_gram71_run0 0 0 1 2 (51655760273845) false = box27773_13_gram71_left := by decide +kernel

private def box27773_13_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram71_run0 0 0 1 2 (51655760273845) true).map Grid.toRows)
private def box27773_13_gram71_right : Option (Grid 12) := box27773_13_gram71_rightRows.map Grid.ofRows
private theorem box27773_13_gram71_right_eq : splitChild? row27773Orientation.signs box27773_13_gram71_run0 0 0 1 2 (51655760273845) true = box27773_13_gram71_right := by decide +kernel

private def box27773_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram71_left.bind (run row27773Orientation.signs 32 0x2174715442737543437275327132732173a87154a3527532a72173a8a2657154a283a352a1528271a721a6217521a321a265715461527532a28182714251a621732152103210))).map Grid.toRows)
private def box27773_13_gram72_run0 : Option (Grid 12) := box27773_13_gram72_run0Rows.map Grid.ofRows
private theorem box27773_13_gram72_run0_eq : (box27773_13_gram71_left.bind (run row27773Orientation.signs 32 0x2174715442737543437275327132732173a87154a3527532a72173a8a2657154a283a352a1528271a721a6217521a321a265715461527532a28182714251a621732152103210)) = box27773_13_gram72_run0 := by decide +kernel

private def box27773_13_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram72_run0.bind (run row27773Orientation.signs 3 0x217471544273))).map Grid.toRows)
private def box27773_13_gram72_run32 : Option (Grid 12) := box27773_13_gram72_run32Rows.map Grid.ofRows
private theorem box27773_13_gram72_run32_eq : (box27773_13_gram72_run0.bind (run row27773Orientation.signs 3 0x217471544273)) = box27773_13_gram72_run32 := by decide +kernel

private theorem box27773_13_gram72_run : box27773_13_gram71_left.bind (run row27773Orientation.signs 35 0x2174715442737543437275327132732173a87154a3527532a72173a8a2657154a283a352a1528271a721a6217521a321a265715461527532a28182714251a621732152103210) = box27773_13_gram72_run32 :=
  run_from_eq row27773Orientation.signs 32 3 0x2174715442737543437275327132732173a87154a3527532a72173a8a2657154a283a352a1528271a721a6217521a321a265715461527532a28182714251a621732152103210 box27773_13_gram72_run0_eq (box27773_13_gram72_run32_eq)

def box27773_13_gram72 : Tree 12 := .close 35 0x2174715442737543437275327132732173a87154a3527532a72173a8a2657154a283a352a1528271a721a6217521a321a265715461527532a28182714251a621732152103210
private theorem box27773_13_gram72_checked : box27773_13_gram72.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram71_left = true :=
  Tree.checkToFrom_close_eq box27773_13_gram72_run (by decide +kernel)

private def box27773_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram71_right.bind (run row27773Orientation.signs 22 0x2174715442737543437275327132732173a8a352a2818271a721a321a265715475324251a621732152103210))).map Grid.toRows)
private def box27773_13_gram73_run0 : Option (Grid 12) := box27773_13_gram73_run0Rows.map Grid.ofRows
private theorem box27773_13_gram73_run0_eq : (box27773_13_gram71_right.bind (run row27773Orientation.signs 22 0x2174715442737543437275327132732173a8a352a2818271a721a321a265715475324251a621732152103210)) = box27773_13_gram73_run0 := by decide +kernel

private theorem box27773_13_gram73_run : box27773_13_gram71_right.bind (run row27773Orientation.signs 22 0x2174715442737543437275327132732173a8a352a2818271a721a321a265715475324251a621732152103210) = box27773_13_gram73_run0 :=
  box27773_13_gram73_run0_eq

def box27773_13_gram73 : Tree 12 := .close 22 0x2174715442737543437275327132732173a8a352a2818271a721a321a265715475324251a621732152103210
private theorem box27773_13_gram73_checked : box27773_13_gram73.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram71_right = true :=
  Tree.checkToFrom_close_eq box27773_13_gram73_run (by decide +kernel)

def box27773_13_gram71 : Tree 12 := .split 11 0xa695a265435061509540905361526052405153105210 1 2 (51655760273845) box27773_13_gram72 box27773_13_gram73
private theorem box27773_13_gram71_checked : box27773_13_gram71.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram70_left = true :=
  Tree.checkToFrom_split_eq box27773_13_gram71_run box27773_13_gram71_left_eq box27773_13_gram71_right_eq box27773_13_gram72_checked box27773_13_gram73_checked

private def box27773_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram70_right.bind (run row27773Orientation.signs 11 0x73a8a721a321a265a6214350a2656152405153105210))).map Grid.toRows)
private def box27773_13_gram74_run0 : Option (Grid 12) := box27773_13_gram74_run0Rows.map Grid.ofRows
private theorem box27773_13_gram74_run0_eq : (box27773_13_gram70_right.bind (run row27773Orientation.signs 11 0x73a8a721a321a265a6214350a2656152405153105210)) = box27773_13_gram74_run0 := by decide +kernel

private theorem box27773_13_gram74_run : box27773_13_gram70_right.bind (run row27773Orientation.signs 11 0x73a8a721a321a265a6214350a2656152405153105210) = box27773_13_gram74_run0 :=
  box27773_13_gram74_run0_eq

private def box27773_13_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram74_run0 0 0 1 2 (51655760273845) false).map Grid.toRows)
private def box27773_13_gram74_left : Option (Grid 12) := box27773_13_gram74_leftRows.map Grid.ofRows
private theorem box27773_13_gram74_left_eq : splitChild? row27773Orientation.signs box27773_13_gram74_run0 0 0 1 2 (51655760273845) false = box27773_13_gram74_left := by decide +kernel

private def box27773_13_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_13_gram74_run0 0 0 1 2 (51655760273845) true).map Grid.toRows)
private def box27773_13_gram74_right : Option (Grid 12) := box27773_13_gram74_rightRows.map Grid.ofRows
private theorem box27773_13_gram74_right_eq : splitChild? row27773Orientation.signs box27773_13_gram74_run0 0 0 1 2 (51655760273845) true = box27773_13_gram74_right := by decide +kernel

private def box27773_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram74_left.bind (run row27773Orientation.signs 21 0x327173a871547543a3527532a2818271a72173a8a2657154a352a1527532a2818271a721732152103210))).map Grid.toRows)
private def box27773_13_gram75_run0 : Option (Grid 12) := box27773_13_gram75_run0Rows.map Grid.ofRows
private theorem box27773_13_gram75_run0_eq : (box27773_13_gram74_left.bind (run row27773Orientation.signs 21 0x327173a871547543a3527532a2818271a72173a8a2657154a352a1527532a2818271a721732152103210)) = box27773_13_gram75_run0 := by decide +kernel

private theorem box27773_13_gram75_run : box27773_13_gram74_left.bind (run row27773Orientation.signs 21 0x327173a871547543a3527532a2818271a72173a8a2657154a352a1527532a2818271a721732152103210) = box27773_13_gram75_run0 :=
  box27773_13_gram75_run0_eq

def box27773_13_gram75 : Tree 12 := .close 21 0x327173a871547543a3527532a2818271a72173a8a2657154a352a1527532a2818271a721732152103210
private theorem box27773_13_gram75_checked : box27773_13_gram75.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram74_left = true :=
  Tree.checkToFrom_close_eq box27773_13_gram75_run (by decide +kernel)

private def box27773_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram74_right.bind (run row27773Orientation.signs 12 0x2174715442737532713273a8a721a321a265425152103210))).map Grid.toRows)
private def box27773_13_gram76_run0 : Option (Grid 12) := box27773_13_gram76_run0Rows.map Grid.ofRows
private theorem box27773_13_gram76_run0_eq : (box27773_13_gram74_right.bind (run row27773Orientation.signs 12 0x2174715442737532713273a8a721a321a265425152103210)) = box27773_13_gram76_run0 := by decide +kernel

private theorem box27773_13_gram76_run : box27773_13_gram74_right.bind (run row27773Orientation.signs 12 0x2174715442737532713273a8a721a321a265425152103210) = box27773_13_gram76_run0 :=
  box27773_13_gram76_run0_eq

def box27773_13_gram76 : Tree 12 := .close 12 0x2174715442737532713273a8a721a321a265425152103210
private theorem box27773_13_gram76_checked : box27773_13_gram76.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram74_right = true :=
  Tree.checkToFrom_close_eq box27773_13_gram76_run (by decide +kernel)

def box27773_13_gram74 : Tree 12 := .split 11 0x73a8a721a321a265a6214350a2656152405153105210 1 2 (51655760273845) box27773_13_gram75 box27773_13_gram76
private theorem box27773_13_gram74_checked : box27773_13_gram74.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram70_right = true :=
  Tree.checkToFrom_split_eq box27773_13_gram74_run box27773_13_gram74_left_eq box27773_13_gram74_right_eq box27773_13_gram75_checked box27773_13_gram76_checked

def box27773_13_gram70 : Tree 12 := .split 2 0xa2813210 0 5 (131401637969664) box27773_13_gram71 box27773_13_gram74
private theorem box27773_13_gram70_checked : box27773_13_gram70.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram64_right = true :=
  Tree.checkToFrom_split_eq box27773_13_gram70_run box27773_13_gram70_left_eq box27773_13_gram70_right_eq box27773_13_gram71_checked box27773_13_gram74_checked

def box27773_13_gram64 : Tree 12 := .split 1 0x7642 1 2 (43664604216673) box27773_13_gram65 box27773_13_gram70
private theorem box27773_13_gram64_checked : box27773_13_gram64.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram63_left = true :=
  Tree.checkToFrom_split_eq box27773_13_gram64_run box27773_13_gram64_left_eq box27773_13_gram64_right_eq box27773_13_gram65_checked box27773_13_gram70_checked

private def box27773_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram63_right.bind (run row27773Orientation.signs 32 0x9410409550949053914390515341403153904390954043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431090435043534140314390431090434031439090434390431090534051435095405310))).map Grid.toRows)
private def box27773_13_gram77_run0 : Option (Grid 12) := box27773_13_gram77_run0Rows.map Grid.ofRows
private theorem box27773_13_gram77_run0_eq : (box27773_13_gram63_right.bind (run row27773Orientation.signs 32 0x9410409550949053914390515341403153904390954043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431090435043534140314390431090434031439090434390431090534051435095405310)) = box27773_13_gram77_run0 := by decide +kernel

private def box27773_13_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_13_gram77_run0.bind (run row27773Orientation.signs 29 0x94104095509490539143905153414031539043909540431050949053534140314390954053104310509490535341403143909540531043105094))).map Grid.toRows)
private def box27773_13_gram77_run32 : Option (Grid 12) := box27773_13_gram77_run32Rows.map Grid.ofRows
private theorem box27773_13_gram77_run32_eq : (box27773_13_gram77_run0.bind (run row27773Orientation.signs 29 0x94104095509490539143905153414031539043909540431050949053534140314390954053104310509490535341403143909540531043105094)) = box27773_13_gram77_run32 := by decide +kernel

private theorem box27773_13_gram77_run : box27773_13_gram63_right.bind (run row27773Orientation.signs 61 0x9410409550949053914390515341403153904390954043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431090435043534140314390431090434031439090434390431090534051435095405310) = box27773_13_gram77_run32 :=
  run_from_eq row27773Orientation.signs 32 29 0x9410409550949053914390515341403153904390954043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431090435043534140314390431090434031439090434390431090534051435095405310 box27773_13_gram77_run0_eq (box27773_13_gram77_run32_eq)

def box27773_13_gram77 : Tree 12 := .close 61 0x9410409550949053914390515341403153904390954043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095405310431090435043534140314390431090434031439090434390431090534051435095405310
private theorem box27773_13_gram77_checked : box27773_13_gram77.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram63_right = true :=
  Tree.checkToFrom_close_eq box27773_13_gram77_run (by decide +kernel)

def box27773_13_gram63 : Tree 12 := .split 2 0xa2878271 0 5 (142481401950508) box27773_13_gram64 box27773_13_gram77
theorem box27773_13_gram63_checked : box27773_13_gram63.checkToFrom row27773Orientation.signs (fun _ => false) box27773_13_gram62_left = true :=
  Tree.checkToFrom_split_eq box27773_13_gram63_run box27773_13_gram63_left_eq box27773_13_gram63_right_eq box27773_13_gram64_checked box27773_13_gram77_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
