module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11654Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11654 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11654_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11654Pattern row11654Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box11654_15_start : Option (Grid 12) := box11654_15_startRows.map Grid.ofRows
private theorem box11654_15_start_eq : (some (angleStart row11654Pattern row11654Cuts (209329421742506, 209698857649439))) = box11654_15_start := by decide +kernel

private def box11654_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_start.bind (run row11654Orientation.signs 8 0x908382b993b8b083b263603240313260))).map Grid.toRows)
private def box11654_15_gram0_run0 : Option (Grid 12) := box11654_15_gram0_run0Rows.map Grid.ofRows
private theorem box11654_15_gram0_run0_eq : (box11654_15_start.bind (run row11654Orientation.signs 8 0x908382b993b8b083b263603240313260)) = box11654_15_gram0_run0 := by decide +kernel

private theorem box11654_15_gram0_run : box11654_15_start.bind (run row11654Orientation.signs 8 0x908382b993b8b083b263603240313260) = box11654_15_gram0_run0 :=
  box11654_15_gram0_run0_eq

private def box11654_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram0_run0 0 0 0 11 (84530323044557) false).map Grid.toRows)
private def box11654_15_gram0_left : Option (Grid 12) := box11654_15_gram0_leftRows.map Grid.ofRows
private theorem box11654_15_gram0_left_eq : splitChild? row11654Orientation.signs box11654_15_gram0_run0 0 0 0 11 (84530323044557) false = box11654_15_gram0_left := by decide +kernel

private def box11654_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram0_run0 0 0 0 11 (84530323044557) true).map Grid.toRows)
private def box11654_15_gram0_right : Option (Grid 12) := box11654_15_gram0_rightRows.map Grid.ofRows
private theorem box11654_15_gram0_right_eq : splitChild? row11654Orientation.signs box11654_15_gram0_run0 0 0 0 11 (84530323044557) true = box11654_15_gram0_right := by decide +kernel

private theorem box11654_15_gram1_run : box11654_15_gram0_left.bind (run row11654Orientation.signs 0 0x0) = box11654_15_gram0_left :=
  run_from_zero row11654Orientation.signs 0 box11654_15_gram0_left

private def box11654_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram0_left 0 0 0 11 (21946055742116) false).map Grid.toRows)
private def box11654_15_gram1_left : Option (Grid 12) := box11654_15_gram1_leftRows.map Grid.ofRows
private theorem box11654_15_gram1_left_eq : splitChild? row11654Orientation.signs box11654_15_gram0_left 0 0 0 11 (21946055742116) false = box11654_15_gram1_left := by decide +kernel

private def box11654_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram0_left 0 0 0 11 (21946055742116) true).map Grid.toRows)
private def box11654_15_gram1_right : Option (Grid 12) := box11654_15_gram1_rightRows.map Grid.ofRows
private theorem box11654_15_gram1_right_eq : splitChild? row11654Orientation.signs box11654_15_gram0_left 0 0 0 11 (21946055742116) true = box11654_15_gram1_right := by decide +kernel

private def box11654_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram1_left.bind (run row11654Orientation.signs 12 0x9031913093b891649380613063b890b860b890b660b3b380))).map Grid.toRows)
private def box11654_15_gram2_run0 : Option (Grid 12) := box11654_15_gram2_run0Rows.map Grid.ofRows
private theorem box11654_15_gram2_run0_eq : (box11654_15_gram1_left.bind (run row11654Orientation.signs 12 0x9031913093b891649380613063b890b860b890b660b3b380)) = box11654_15_gram2_run0 := by decide +kernel

private theorem box11654_15_gram2_run : box11654_15_gram1_left.bind (run row11654Orientation.signs 12 0x9031913093b891649380613063b890b860b890b660b3b380) = box11654_15_gram2_run0 :=
  box11654_15_gram2_run0_eq

def box11654_15_gram2 : Tree 12 := .close 12 0x9031913093b891649380613063b890b860b890b660b3b380
private theorem box11654_15_gram2_checked : box11654_15_gram2.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box11654_15_gram2_run (by decide +kernel)

private def box11654_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram1_right.bind (run row11654Orientation.signs 4 0x938090b890b6b380))).map Grid.toRows)
private def box11654_15_gram3_run0 : Option (Grid 12) := box11654_15_gram3_run0Rows.map Grid.ofRows
private theorem box11654_15_gram3_run0_eq : (box11654_15_gram1_right.bind (run row11654Orientation.signs 4 0x938090b890b6b380)) = box11654_15_gram3_run0 := by decide +kernel

private theorem box11654_15_gram3_run : box11654_15_gram1_right.bind (run row11654Orientation.signs 4 0x938090b890b6b380) = box11654_15_gram3_run0 :=
  box11654_15_gram3_run0_eq

private def box11654_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram3_run0 0 0 3 11 (79570377402520) false).map Grid.toRows)
private def box11654_15_gram3_left : Option (Grid 12) := box11654_15_gram3_leftRows.map Grid.ofRows
private theorem box11654_15_gram3_left_eq : splitChild? row11654Orientation.signs box11654_15_gram3_run0 0 0 3 11 (79570377402520) false = box11654_15_gram3_left := by decide +kernel

private def box11654_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram3_run0 0 0 3 11 (79570377402520) true).map Grid.toRows)
private def box11654_15_gram3_right : Option (Grid 12) := box11654_15_gram3_rightRows.map Grid.ofRows
private theorem box11654_15_gram3_right_eq : splitChild? row11654Orientation.signs box11654_15_gram3_run0 0 0 3 11 (79570377402520) true = box11654_15_gram3_right := by decide +kernel

private def box11654_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram3_left.bind (run row11654Orientation.signs 32 0x309880b4849340636032b491409143619031403132b0b290b480b260b13091306130931084b961b980b960b96198b098b1948493b46343919031913063989183903193b893b681b3b130))).map Grid.toRows)
private def box11654_15_gram4_run0 : Option (Grid 12) := box11654_15_gram4_run0Rows.map Grid.ofRows
private theorem box11654_15_gram4_run0_eq : (box11654_15_gram3_left.bind (run row11654Orientation.signs 32 0x309880b4849340636032b491409143619031403132b0b290b480b260b13091306130931084b961b980b960b96198b098b1948493b46343919031913063989183903193b893b681b3b130)) = box11654_15_gram4_run0 := by decide +kernel

private def box11654_15_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram4_run0.bind (run row11654Orientation.signs 5 0x309880b4849340636032))).map Grid.toRows)
private def box11654_15_gram4_run32 : Option (Grid 12) := box11654_15_gram4_run32Rows.map Grid.ofRows
private theorem box11654_15_gram4_run32_eq : (box11654_15_gram4_run0.bind (run row11654Orientation.signs 5 0x309880b4849340636032)) = box11654_15_gram4_run32 := by decide +kernel

private theorem box11654_15_gram4_run : box11654_15_gram3_left.bind (run row11654Orientation.signs 37 0x309880b4849340636032b491409143619031403132b0b290b480b260b13091306130931084b961b980b960b96198b098b1948493b46343919031913063989183903193b893b681b3b130) = box11654_15_gram4_run32 :=
  run_from_eq row11654Orientation.signs 32 5 0x309880b4849340636032b491409143619031403132b0b290b480b260b13091306130931084b961b980b960b96198b098b1948493b46343919031913063989183903193b893b681b3b130 box11654_15_gram4_run0_eq (box11654_15_gram4_run32_eq)

def box11654_15_gram4 : Tree 12 := .close 37 0x309880b4849340636032b491409143619031403132b0b290b480b260b13091306130931084b961b980b960b96198b098b1948493b46343919031913063989183903193b893b681b3b130
private theorem box11654_15_gram4_checked : box11654_15_gram4.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box11654_15_gram4_run (by decide +kernel)

private def box11654_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram3_right.bind (run row11654Orientation.signs 11 0x931090b880b39031b3809380913093b890b880b3b083))).map Grid.toRows)
private def box11654_15_gram5_run0 : Option (Grid 12) := box11654_15_gram5_run0Rows.map Grid.ofRows
private theorem box11654_15_gram5_run0_eq : (box11654_15_gram3_right.bind (run row11654Orientation.signs 11 0x931090b880b39031b3809380913093b890b880b3b083)) = box11654_15_gram5_run0 := by decide +kernel

private theorem box11654_15_gram5_run : box11654_15_gram3_right.bind (run row11654Orientation.signs 11 0x931090b880b39031b3809380913093b890b880b3b083) = box11654_15_gram5_run0 :=
  box11654_15_gram5_run0_eq

def box11654_15_gram5 : Tree 12 := .close 11 0x931090b880b39031b3809380913093b890b880b3b083
private theorem box11654_15_gram5_checked : box11654_15_gram5.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box11654_15_gram5_run (by decide +kernel)

def box11654_15_gram3 : Tree 12 := .split 4 0x938090b890b6b380 3 11 (79570377402520) box11654_15_gram4 box11654_15_gram5
private theorem box11654_15_gram3_checked : box11654_15_gram3.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box11654_15_gram3_run box11654_15_gram3_left_eq box11654_15_gram3_right_eq box11654_15_gram4_checked box11654_15_gram5_checked

def box11654_15_gram1 : Tree 12 := .split 0 0x0 0 11 (21946055742116) box11654_15_gram2 box11654_15_gram3
private theorem box11654_15_gram1_checked : box11654_15_gram1.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box11654_15_gram1_run box11654_15_gram1_left_eq box11654_15_gram1_right_eq box11654_15_gram2_checked box11654_15_gram3_checked

private theorem box11654_15_gram6_run : box11654_15_gram0_right.bind (run row11654Orientation.signs 0 0x0) = box11654_15_gram0_right :=
  run_from_zero row11654Orientation.signs 0 box11654_15_gram0_right

private def box11654_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram0_right 0 0 3 11 (93911658186324) false).map Grid.toRows)
private def box11654_15_gram6_left : Option (Grid 12) := box11654_15_gram6_leftRows.map Grid.ofRows
private theorem box11654_15_gram6_left_eq : splitChild? row11654Orientation.signs box11654_15_gram0_right 0 0 3 11 (93911658186324) false = box11654_15_gram6_left := by decide +kernel

private def box11654_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram0_right 0 0 3 11 (93911658186324) true).map Grid.toRows)
private def box11654_15_gram6_right : Option (Grid 12) := box11654_15_gram6_rightRows.map Grid.ofRows
private theorem box11654_15_gram6_right_eq : splitChild? row11654Orientation.signs box11654_15_gram0_right 0 0 3 11 (93911658186324) true = box11654_15_gram6_right := by decide +kernel

private def box11654_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram6_left.bind (run row11654Orientation.signs 2 0x93b663b8))).map Grid.toRows)
private def box11654_15_gram7_run0 : Option (Grid 12) := box11654_15_gram7_run0Rows.map Grid.ofRows
private theorem box11654_15_gram7_run0_eq : (box11654_15_gram6_left.bind (run row11654Orientation.signs 2 0x93b663b8)) = box11654_15_gram7_run0 := by decide +kernel

private theorem box11654_15_gram7_run : box11654_15_gram6_left.bind (run row11654Orientation.signs 2 0x93b663b8) = box11654_15_gram7_run0 :=
  box11654_15_gram7_run0_eq

private def box11654_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram7_run0 0 0 0 11 (147114590346998) false).map Grid.toRows)
private def box11654_15_gram7_left : Option (Grid 12) := box11654_15_gram7_leftRows.map Grid.ofRows
private theorem box11654_15_gram7_left_eq : splitChild? row11654Orientation.signs box11654_15_gram7_run0 0 0 0 11 (147114590346998) false = box11654_15_gram7_left := by decide +kernel

private def box11654_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram7_run0 0 0 0 11 (147114590346998) true).map Grid.toRows)
private def box11654_15_gram7_right : Option (Grid 12) := box11654_15_gram7_rightRows.map Grid.ofRows
private theorem box11654_15_gram7_right_eq : splitChild? row11654Orientation.signs box11654_15_gram7_run0 0 0 0 11 (147114590346998) true = box11654_15_gram7_right := by decide +kernel

private def box11654_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram7_left.bind (run row11654Orientation.signs 3 0x90b860b890b6))).map Grid.toRows)
private def box11654_15_gram8_run0 : Option (Grid 12) := box11654_15_gram8_run0Rows.map Grid.ofRows
private theorem box11654_15_gram8_run0_eq : (box11654_15_gram7_left.bind (run row11654Orientation.signs 3 0x90b860b890b6)) = box11654_15_gram8_run0 := by decide +kernel

private theorem box11654_15_gram8_run : box11654_15_gram7_left.bind (run row11654Orientation.signs 3 0x90b860b890b6) = box11654_15_gram8_run0 :=
  box11654_15_gram8_run0_eq

private def box11654_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram8_run0 0 0 3 11 (61894015069963) false).map Grid.toRows)
private def box11654_15_gram8_left : Option (Grid 12) := box11654_15_gram8_leftRows.map Grid.ofRows
private theorem box11654_15_gram8_left_eq : splitChild? row11654Orientation.signs box11654_15_gram8_run0 0 0 3 11 (61894015069963) false = box11654_15_gram8_left := by decide +kernel

private def box11654_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram8_run0 0 0 3 11 (61894015069963) true).map Grid.toRows)
private def box11654_15_gram8_right : Option (Grid 12) := box11654_15_gram8_rightRows.map Grid.ofRows
private theorem box11654_15_gram8_right_eq : splitChild? row11654Orientation.signs box11654_15_gram8_run0 0 0 3 11 (61894015069963) true = box11654_15_gram8_right := by decide +kernel

private def box11654_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram8_left.bind (run row11654Orientation.signs 32 0x93212130321092b6b296916321636132923132b021306193b26391632163b063603232b061306198b2638163b0639132603232b0b23061302130639881939173b2636032326093b863b8))).map Grid.toRows)
private def box11654_15_gram9_run0 : Option (Grid 12) := box11654_15_gram9_run0Rows.map Grid.ofRows
private theorem box11654_15_gram9_run0_eq : (box11654_15_gram8_left.bind (run row11654Orientation.signs 32 0x93212130321092b6b296916321636132923132b021306193b26391632163b063603232b061306198b2638163b0639132603232b0b23061302130639881939173b2636032326093b863b8)) = box11654_15_gram9_run0 := by decide +kernel

private def box11654_15_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram9_run0.bind (run row11654Orientation.signs 5 0x93212130321092b6b296))).map Grid.toRows)
private def box11654_15_gram9_run32 : Option (Grid 12) := box11654_15_gram9_run32Rows.map Grid.ofRows
private theorem box11654_15_gram9_run32_eq : (box11654_15_gram9_run0.bind (run row11654Orientation.signs 5 0x93212130321092b6b296)) = box11654_15_gram9_run32 := by decide +kernel

private theorem box11654_15_gram9_run : box11654_15_gram8_left.bind (run row11654Orientation.signs 37 0x93212130321092b6b296916321636132923132b021306193b26391632163b063603232b061306198b2638163b0639132603232b0b23061302130639881939173b2636032326093b863b8) = box11654_15_gram9_run32 :=
  run_from_eq row11654Orientation.signs 32 5 0x93212130321092b6b296916321636132923132b021306193b26391632163b063603232b061306198b2638163b0639132603232b0b23061302130639881939173b2636032326093b863b8 box11654_15_gram9_run0_eq (box11654_15_gram9_run32_eq)

def box11654_15_gram9 : Tree 12 := .close 37 0x93212130321092b6b296916321636132923132b021306193b26391632163b063603232b061306198b2638163b0639132603232b0b23061302130639881939173b2636032326093b863b8
private theorem box11654_15_gram9_checked : box11654_15_gram9.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram8_left = true :=
  Tree.checkToFrom_close_eq box11654_15_gram9_run (by decide +kernel)

private def box11654_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram8_right.bind (run row11654Orientation.signs 32 0xb26391634361403132b0613061986098b2639163906340636032436132b06198b2639163816332b0613061986098b263916390636032903132b06198b2639163816332b0613061986098b2636032903132b0b263329032609130639881939031913093b881b3b130))).map Grid.toRows)
private def box11654_15_gram10_run0 : Option (Grid 12) := box11654_15_gram10_run0Rows.map Grid.ofRows
private theorem box11654_15_gram10_run0_eq : (box11654_15_gram8_right.bind (run row11654Orientation.signs 32 0xb26391634361403132b0613061986098b2639163906340636032436132b06198b2639163816332b0613061986098b263916390636032903132b06198b2639163816332b0613061986098b2636032903132b0b263329032609130639881939031913093b881b3b130)) = box11654_15_gram10_run0 := by decide +kernel

private def box11654_15_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram10_run0.bind (run row11654Orientation.signs 20 0xb26391634361403132b0613061986098b2639163906340636032436132b06198b2639163816332b0))).map Grid.toRows)
private def box11654_15_gram10_run32 : Option (Grid 12) := box11654_15_gram10_run32Rows.map Grid.ofRows
private theorem box11654_15_gram10_run32_eq : (box11654_15_gram10_run0.bind (run row11654Orientation.signs 20 0xb26391634361403132b0613061986098b2639163906340636032436132b06198b2639163816332b0)) = box11654_15_gram10_run32 := by decide +kernel

private theorem box11654_15_gram10_run : box11654_15_gram8_right.bind (run row11654Orientation.signs 52 0xb26391634361403132b0613061986098b2639163906340636032436132b06198b2639163816332b0613061986098b263916390636032903132b06198b2639163816332b0613061986098b2636032903132b0b263329032609130639881939031913093b881b3b130) = box11654_15_gram10_run32 :=
  run_from_eq row11654Orientation.signs 32 20 0xb26391634361403132b0613061986098b2639163906340636032436132b06198b2639163816332b0613061986098b263916390636032903132b06198b2639163816332b0613061986098b2636032903132b0b263329032609130639881939031913093b881b3b130 box11654_15_gram10_run0_eq (box11654_15_gram10_run32_eq)

private def box11654_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram10_run32 0 0 0 11 (115822456695777) false).map Grid.toRows)
private def box11654_15_gram10_left : Option (Grid 12) := box11654_15_gram10_leftRows.map Grid.ofRows
private theorem box11654_15_gram10_left_eq : splitChild? row11654Orientation.signs box11654_15_gram10_run32 0 0 0 11 (115822456695777) false = box11654_15_gram10_left := by decide +kernel

private def box11654_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram10_run32 0 0 0 11 (115822456695777) true).map Grid.toRows)
private def box11654_15_gram10_right : Option (Grid 12) := box11654_15_gram10_rightRows.map Grid.ofRows
private theorem box11654_15_gram10_right_eq : splitChild? row11654Orientation.signs box11654_15_gram10_run32 0 0 0 11 (115822456695777) true = box11654_15_gram10_right := by decide +kernel

private def box11654_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram10_left.bind (run row11654Orientation.signs 32 0x906363929362603292319031932132b091302130321092b690b6b2969263216360436032436192319031403132b09130213061b991b690b6b194b263613260324361903132b0b43091306130213061b991b86198609890b6b19481b3b26360329031403132b0b430b130))).map Grid.toRows)
private def box11654_15_gram11_run0 : Option (Grid 12) := box11654_15_gram11_run0Rows.map Grid.ofRows
private theorem box11654_15_gram11_run0_eq : (box11654_15_gram10_left.bind (run row11654Orientation.signs 32 0x906363929362603292319031932132b091302130321092b690b6b2969263216360436032436192319031403132b09130213061b991b690b6b194b263613260324361903132b0b43091306130213061b991b86198609890b6b19481b3b26360329031403132b0b430b130)) = box11654_15_gram11_run0 := by decide +kernel

private def box11654_15_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram11_run0.bind (run row11654Orientation.signs 21 0x906363929362603292319031932132b091302130321092b690b6b2969263216360436032436192319031))).map Grid.toRows)
private def box11654_15_gram11_run32 : Option (Grid 12) := box11654_15_gram11_run32Rows.map Grid.ofRows
private theorem box11654_15_gram11_run32_eq : (box11654_15_gram11_run0.bind (run row11654Orientation.signs 21 0x906363929362603292319031932132b091302130321092b690b6b2969263216360436032436192319031)) = box11654_15_gram11_run32 := by decide +kernel

private theorem box11654_15_gram11_run : box11654_15_gram10_left.bind (run row11654Orientation.signs 53 0x906363929362603292319031932132b091302130321092b690b6b2969263216360436032436192319031403132b09130213061b991b690b6b194b263613260324361903132b0b43091306130213061b991b86198609890b6b19481b3b26360329031403132b0b430b130) = box11654_15_gram11_run32 :=
  run_from_eq row11654Orientation.signs 32 21 0x906363929362603292319031932132b091302130321092b690b6b2969263216360436032436192319031403132b09130213061b991b690b6b194b263613260324361903132b0b43091306130213061b991b86198609890b6b19481b3b26360329031403132b0b430b130 box11654_15_gram11_run0_eq (box11654_15_gram11_run32_eq)

def box11654_15_gram11 : Tree 12 := .close 53 0x906363929362603292319031932132b091302130321092b690b6b2969263216360436032436192319031403132b09130213061b991b690b6b194b263613260324361903132b0b43091306130213061b991b86198609890b6b19481b3b26360329031403132b0b430b130
private theorem box11654_15_gram11_checked : box11654_15_gram11.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box11654_15_gram11_run (by decide +kernel)

private def box11654_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram10_right.bind (run row11654Orientation.signs 19 0x93623291923193212130321092b6b2962193913292319321213092b632b02193b26332b0b230))).map Grid.toRows)
private def box11654_15_gram12_run0 : Option (Grid 12) := box11654_15_gram12_run0Rows.map Grid.ofRows
private theorem box11654_15_gram12_run0_eq : (box11654_15_gram10_right.bind (run row11654Orientation.signs 19 0x93623291923193212130321092b6b2962193913292319321213092b632b02193b26332b0b230)) = box11654_15_gram12_run0 := by decide +kernel

private theorem box11654_15_gram12_run : box11654_15_gram10_right.bind (run row11654Orientation.signs 19 0x93623291923193212130321092b6b2962193913292319321213092b632b02193b26332b0b230) = box11654_15_gram12_run0 :=
  box11654_15_gram12_run0_eq

def box11654_15_gram12 : Tree 12 := .close 19 0x93623291923193212130321092b6b2962193913292319321213092b632b02193b26332b0b230
private theorem box11654_15_gram12_checked : box11654_15_gram12.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box11654_15_gram12_run (by decide +kernel)

def box11654_15_gram10 : Tree 12 := .split 52 0xb26391634361403132b0613061986098b2639163906340636032436132b06198b2639163816332b0613061986098b263916390636032903132b06198b2639163816332b0613061986098b2636032903132b0b263329032609130639881939031913093b881b3b130 0 11 (115822456695777) box11654_15_gram11 box11654_15_gram12
private theorem box11654_15_gram10_checked : box11654_15_gram10.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box11654_15_gram10_run box11654_15_gram10_left_eq box11654_15_gram10_right_eq box11654_15_gram11_checked box11654_15_gram12_checked

def box11654_15_gram8 : Tree 12 := .split 3 0x90b860b890b6 3 11 (61894015069963) box11654_15_gram9 box11654_15_gram10
private theorem box11654_15_gram8_checked : box11654_15_gram8.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box11654_15_gram8_run box11654_15_gram8_left_eq box11654_15_gram8_right_eq box11654_15_gram9_checked box11654_15_gram10_checked

private def box11654_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram7_right.bind (run row11654Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11654_15_gram13_run0 : Option (Grid 12) := box11654_15_gram13_run0Rows.map Grid.ofRows
private theorem box11654_15_gram13_run0_eq : (box11654_15_gram7_right.bind (run row11654Orientation.signs 1 0xb230)) = box11654_15_gram13_run0 := by decide +kernel

private theorem box11654_15_gram13_run : box11654_15_gram7_right.bind (run row11654Orientation.signs 1 0xb230) = box11654_15_gram13_run0 :=
  box11654_15_gram13_run0_eq

private def box11654_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram13_run0 0 0 3 11 (61894015069963) false).map Grid.toRows)
private def box11654_15_gram13_left : Option (Grid 12) := box11654_15_gram13_leftRows.map Grid.ofRows
private theorem box11654_15_gram13_left_eq : splitChild? row11654Orientation.signs box11654_15_gram13_run0 0 0 3 11 (61894015069963) false = box11654_15_gram13_left := by decide +kernel

private def box11654_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram13_run0 0 0 3 11 (61894015069963) true).map Grid.toRows)
private def box11654_15_gram13_right : Option (Grid 12) := box11654_15_gram13_rightRows.map Grid.ofRows
private theorem box11654_15_gram13_right_eq : splitChild? row11654Orientation.signs box11654_15_gram13_run0 0 0 3 11 (61894015069963) true = box11654_15_gram13_right := by decide +kernel

private def box11654_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram13_left.bind (run row11654Orientation.signs 4 0xb320329893b682b6))).map Grid.toRows)
private def box11654_15_gram14_run0 : Option (Grid 12) := box11654_15_gram14_run0Rows.map Grid.ofRows
private theorem box11654_15_gram14_run0_eq : (box11654_15_gram13_left.bind (run row11654Orientation.signs 4 0xb320329893b682b6)) = box11654_15_gram14_run0 := by decide +kernel

private theorem box11654_15_gram14_run : box11654_15_gram13_left.bind (run row11654Orientation.signs 4 0xb320329893b682b6) = box11654_15_gram14_run0 :=
  box11654_15_gram14_run0_eq

def box11654_15_gram14 : Tree 12 := .close 4 0xb320329893b682b6
private theorem box11654_15_gram14_checked : box11654_15_gram14.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box11654_15_gram14_run (by decide +kernel)

private def box11654_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram13_right.bind (run row11654Orientation.signs 7 0x6320329882b660b3b06393b863b8))).map Grid.toRows)
private def box11654_15_gram15_run0 : Option (Grid 12) := box11654_15_gram15_run0Rows.map Grid.ofRows
private theorem box11654_15_gram15_run0_eq : (box11654_15_gram13_right.bind (run row11654Orientation.signs 7 0x6320329882b660b3b06393b863b8)) = box11654_15_gram15_run0 := by decide +kernel

private theorem box11654_15_gram15_run : box11654_15_gram13_right.bind (run row11654Orientation.signs 7 0x6320329882b660b3b06393b863b8) = box11654_15_gram15_run0 :=
  box11654_15_gram15_run0_eq

def box11654_15_gram15 : Tree 12 := .close 7 0x6320329882b660b3b06393b863b8
private theorem box11654_15_gram15_checked : box11654_15_gram15.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram13_right = true :=
  Tree.checkToFrom_close_eq box11654_15_gram15_run (by decide +kernel)

def box11654_15_gram13 : Tree 12 := .split 1 0xb230 3 11 (61894015069963) box11654_15_gram14 box11654_15_gram15
private theorem box11654_15_gram13_checked : box11654_15_gram13.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box11654_15_gram13_run box11654_15_gram13_left_eq box11654_15_gram13_right_eq box11654_15_gram14_checked box11654_15_gram15_checked

def box11654_15_gram7 : Tree 12 := .split 2 0x93b663b8 0 11 (147114590346998) box11654_15_gram8 box11654_15_gram13
private theorem box11654_15_gram7_checked : box11654_15_gram7.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box11654_15_gram7_run box11654_15_gram7_left_eq box11654_15_gram7_right_eq box11654_15_gram8_checked box11654_15_gram13_checked

private def box11654_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram6_right.bind (run row11654Orientation.signs 6 0xb3969083a3b893b863b7b263))).map Grid.toRows)
private def box11654_15_gram16_run0 : Option (Grid 12) := box11654_15_gram16_run0Rows.map Grid.ofRows
private theorem box11654_15_gram16_run0_eq : (box11654_15_gram6_right.bind (run row11654Orientation.signs 6 0xb3969083a3b893b863b7b263)) = box11654_15_gram16_run0 := by decide +kernel

private theorem box11654_15_gram16_run : box11654_15_gram6_right.bind (run row11654Orientation.signs 6 0xb3969083a3b893b863b7b263) = box11654_15_gram16_run0 :=
  box11654_15_gram16_run0_eq

private def box11654_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram16_run0 0 0 0 11 (147114590346998) false).map Grid.toRows)
private def box11654_15_gram16_left : Option (Grid 12) := box11654_15_gram16_leftRows.map Grid.ofRows
private theorem box11654_15_gram16_left_eq : splitChild? row11654Orientation.signs box11654_15_gram16_run0 0 0 0 11 (147114590346998) false = box11654_15_gram16_left := by decide +kernel

private def box11654_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram16_run0 0 0 0 11 (147114590346998) true).map Grid.toRows)
private def box11654_15_gram16_right : Option (Grid 12) := box11654_15_gram16_rightRows.map Grid.ofRows
private theorem box11654_15_gram16_right_eq : splitChild? row11654Orientation.signs box11654_15_gram16_run0 0 0 0 11 (147114590346998) true = box11654_15_gram16_right := by decide +kernel

private def box11654_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram16_left.bind (run row11654Orientation.signs 4 0x4391913090b890b6))).map Grid.toRows)
private def box11654_15_gram17_run0 : Option (Grid 12) := box11654_15_gram17_run0Rows.map Grid.ofRows
private theorem box11654_15_gram17_run0_eq : (box11654_15_gram16_left.bind (run row11654Orientation.signs 4 0x4391913090b890b6)) = box11654_15_gram17_run0 := by decide +kernel

private theorem box11654_15_gram17_run : box11654_15_gram16_left.bind (run row11654Orientation.signs 4 0x4391913090b890b6) = box11654_15_gram17_run0 :=
  box11654_15_gram17_run0_eq

private def box11654_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram17_run0 0 0 0 11 (115822456695777) false).map Grid.toRows)
private def box11654_15_gram17_left : Option (Grid 12) := box11654_15_gram17_leftRows.map Grid.ofRows
private theorem box11654_15_gram17_left_eq : splitChild? row11654Orientation.signs box11654_15_gram17_run0 0 0 0 11 (115822456695777) false = box11654_15_gram17_left := by decide +kernel

private def box11654_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram17_run0 0 0 0 11 (115822456695777) true).map Grid.toRows)
private def box11654_15_gram17_right : Option (Grid 12) := box11654_15_gram17_rightRows.map Grid.ofRows
private theorem box11654_15_gram17_right_eq : splitChild? row11654Orientation.signs box11654_15_gram17_run0 0 0 0 11 (115822456695777) true = box11654_15_gram17_right := by decide +kernel

private def box11654_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram17_left.bind (run row11654Orientation.signs 32 0x9380931080b990b880b390414031b3809130431080b9409390414031431040934361403161b890b8619881b361b3807343619380b13090b8619887b381b361b370b3b380b130))).map Grid.toRows)
private def box11654_15_gram18_run0 : Option (Grid 12) := box11654_15_gram18_run0Rows.map Grid.ofRows
private theorem box11654_15_gram18_run0_eq : (box11654_15_gram17_left.bind (run row11654Orientation.signs 32 0x9380931080b990b880b390414031b3809130431080b9409390414031431040934361403161b890b8619881b361b3807343619380b13090b8619887b381b361b370b3b380b130)) = box11654_15_gram18_run0 := by decide +kernel

private def box11654_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram18_run0.bind (run row11654Orientation.signs 3 0x9380931080b9))).map Grid.toRows)
private def box11654_15_gram18_run32 : Option (Grid 12) := box11654_15_gram18_run32Rows.map Grid.ofRows
private theorem box11654_15_gram18_run32_eq : (box11654_15_gram18_run0.bind (run row11654Orientation.signs 3 0x9380931080b9)) = box11654_15_gram18_run32 := by decide +kernel

private theorem box11654_15_gram18_run : box11654_15_gram17_left.bind (run row11654Orientation.signs 35 0x9380931080b990b880b390414031b3809130431080b9409390414031431040934361403161b890b8619881b361b3807343619380b13090b8619887b381b361b370b3b380b130) = box11654_15_gram18_run32 :=
  run_from_eq row11654Orientation.signs 32 3 0x9380931080b990b880b390414031b3809130431080b9409390414031431040934361403161b890b8619881b361b3807343619380b13090b8619887b381b361b370b3b380b130 box11654_15_gram18_run0_eq (box11654_15_gram18_run32_eq)

def box11654_15_gram18 : Tree 12 := .close 35 0x9380931080b990b880b390414031b3809130431080b9409390414031431040934361403161b890b8619881b361b3807343619380b13090b8619887b381b361b370b3b380b130
private theorem box11654_15_gram18_checked : box11654_15_gram18.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box11654_15_gram18_run (by decide +kernel)

private def box11654_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram17_right.bind (run row11654Orientation.signs 1 0x60b8))).map Grid.toRows)
private def box11654_15_gram19_run0 : Option (Grid 12) := box11654_15_gram19_run0Rows.map Grid.ofRows
private theorem box11654_15_gram19_run0_eq : (box11654_15_gram17_right.bind (run row11654Orientation.signs 1 0x60b8)) = box11654_15_gram19_run0 := by decide +kernel

private theorem box11654_15_gram19_run : box11654_15_gram17_right.bind (run row11654Orientation.signs 1 0x60b8) = box11654_15_gram19_run0 :=
  box11654_15_gram19_run0_eq

private def box11654_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram19_run0 0 0 3 11 (124714160652562) false).map Grid.toRows)
private def box11654_15_gram19_left : Option (Grid 12) := box11654_15_gram19_leftRows.map Grid.ofRows
private theorem box11654_15_gram19_left_eq : splitChild? row11654Orientation.signs box11654_15_gram19_run0 0 0 3 11 (124714160652562) false = box11654_15_gram19_left := by decide +kernel

private def box11654_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram19_run0 0 0 3 11 (124714160652562) true).map Grid.toRows)
private def box11654_15_gram19_right : Option (Grid 12) := box11654_15_gram19_rightRows.map Grid.ofRows
private theorem box11654_15_gram19_right_eq : splitChild? row11654Orientation.signs box11654_15_gram19_run0 0 0 3 11 (124714160652562) true = box11654_15_gram19_right := by decide +kernel

private def box11654_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram19_left.bind (run row11654Orientation.signs 32 0x90414031409343619380617084b690b6603276b032b0b260b430213061b860b8619880b64093706360324361403132b0b26091b890b860b8619880b681b361b370b3ba73603232b0b260b130))).map Grid.toRows)
private def box11654_15_gram20_run0 : Option (Grid 12) := box11654_15_gram20_run0Rows.map Grid.ofRows
private theorem box11654_15_gram20_run0_eq : (box11654_15_gram19_left.bind (run row11654Orientation.signs 32 0x90414031409343619380617084b690b6603276b032b0b260b430213061b860b8619880b64093706360324361403132b0b26091b890b860b8619880b681b361b370b3ba73603232b0b260b130)) = box11654_15_gram20_run0 := by decide +kernel

private def box11654_15_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram20_run0.bind (run row11654Orientation.signs 6 0x904140314093436193806170))).map Grid.toRows)
private def box11654_15_gram20_run32 : Option (Grid 12) := box11654_15_gram20_run32Rows.map Grid.ofRows
private theorem box11654_15_gram20_run32_eq : (box11654_15_gram20_run0.bind (run row11654Orientation.signs 6 0x904140314093436193806170)) = box11654_15_gram20_run32 := by decide +kernel

private theorem box11654_15_gram20_run : box11654_15_gram19_left.bind (run row11654Orientation.signs 38 0x90414031409343619380617084b690b6603276b032b0b260b430213061b860b8619880b64093706360324361403132b0b26091b890b860b8619880b681b361b370b3ba73603232b0b260b130) = box11654_15_gram20_run32 :=
  run_from_eq row11654Orientation.signs 32 6 0x90414031409343619380617084b690b6603276b032b0b260b430213061b860b8619880b64093706360324361403132b0b26091b890b860b8619880b681b361b370b3ba73603232b0b260b130 box11654_15_gram20_run0_eq (box11654_15_gram20_run32_eq)

private def box11654_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram20_run32 0 0 0 11 (131468523521387) false).map Grid.toRows)
private def box11654_15_gram20_left : Option (Grid 12) := box11654_15_gram20_leftRows.map Grid.ofRows
private theorem box11654_15_gram20_left_eq : splitChild? row11654Orientation.signs box11654_15_gram20_run32 0 0 0 11 (131468523521387) false = box11654_15_gram20_left := by decide +kernel

private def box11654_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram20_run32 0 0 0 11 (131468523521387) true).map Grid.toRows)
private def box11654_15_gram20_right : Option (Grid 12) := box11654_15_gram20_rightRows.map Grid.ofRows
private theorem box11654_15_gram20_right_eq : splitChild? row11654Orientation.signs box11654_15_gram20_run32 0 0 0 11 (131468523521387) true = box11654_15_gram20_right := by decide +kernel

private def box11654_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram20_left.bind (run row11654Orientation.signs 32 0x6432436132b0b290642063986198609892b6b28642a5a25464934293a4838243814361329041403132b0a290934091302130431084b9639892b690b6b28642a542934093a483a273a073b46372637063a092603243619041403163b082b072b032b09340b430431084b961b860b892b690b680b6b2866493a293409370638143613260324361403163b082b032b043909340b430213084b961b8a0b860b892b690b680b6b28681b361b370b36032436163b082b032b0b260b430b130))).map Grid.toRows)
private def box11654_15_gram21_run0 : Option (Grid 12) := box11654_15_gram21_run0Rows.map Grid.ofRows
private theorem box11654_15_gram21_run0_eq : (box11654_15_gram20_left.bind (run row11654Orientation.signs 32 0x6432436132b0b290642063986198609892b6b28642a5a25464934293a4838243814361329041403132b0a290934091302130431084b9639892b690b6b28642a542934093a483a273a073b46372637063a092603243619041403163b082b072b032b09340b430431084b961b860b892b690b680b6b2866493a293409370638143613260324361403163b082b032b043909340b430213084b961b8a0b860b892b690b680b6b28681b361b370b36032436163b082b032b0b260b430b130)) = box11654_15_gram21_run0 := by decide +kernel

private def box11654_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram21_run0.bind (run row11654Orientation.signs 32 0x6432436132b0b290642063986198609892b6b28642a5a25464934293a4838243814361329041403132b0a290934091302130431084b9639892b690b6b28642a542934093a483a273a073b46372637063a092603243619041403163b082b072b032b09340b430431084b961b860b892b690b680b6b2866493a2934093))).map Grid.toRows)
private def box11654_15_gram21_run32 : Option (Grid 12) := box11654_15_gram21_run32Rows.map Grid.ofRows
private theorem box11654_15_gram21_run32_eq : (box11654_15_gram21_run0.bind (run row11654Orientation.signs 32 0x6432436132b0b290642063986198609892b6b28642a5a25464934293a4838243814361329041403132b0a290934091302130431084b9639892b690b6b28642a542934093a483a273a073b46372637063a092603243619041403163b082b072b032b09340b430431084b961b860b892b690b680b6b2866493a2934093)) = box11654_15_gram21_run32 := by decide +kernel

private def box11654_15_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram21_run32.bind (run row11654Orientation.signs 30 0x6432436132b0b290642063986198609892b6b28642a5a25464934293a4838243814361329041403132b0a290934091302130431084b9639892b690b6))).map Grid.toRows)
private def box11654_15_gram21_run64 : Option (Grid 12) := box11654_15_gram21_run64Rows.map Grid.ofRows
private theorem box11654_15_gram21_run64_eq : (box11654_15_gram21_run32.bind (run row11654Orientation.signs 30 0x6432436132b0b290642063986198609892b6b28642a5a25464934293a4838243814361329041403132b0a290934091302130431084b9639892b690b6)) = box11654_15_gram21_run64 := by decide +kernel

private theorem box11654_15_gram21_run : box11654_15_gram20_left.bind (run row11654Orientation.signs 94 0x6432436132b0b290642063986198609892b6b28642a5a25464934293a4838243814361329041403132b0a290934091302130431084b9639892b690b6b28642a542934093a483a273a073b46372637063a092603243619041403163b082b072b032b09340b430431084b961b860b892b690b680b6b2866493a293409370638143613260324361403163b082b032b043909340b430213084b961b8a0b860b892b690b680b6b28681b361b370b36032436163b082b032b0b260b430b130) = box11654_15_gram21_run64 :=
  run_from_eq row11654Orientation.signs 32 62 0x6432436132b0b290642063986198609892b6b28642a5a25464934293a4838243814361329041403132b0a290934091302130431084b9639892b690b6b28642a542934093a483a273a073b46372637063a092603243619041403163b082b072b032b09340b430431084b961b860b892b690b680b6b2866493a293409370638143613260324361403163b082b032b043909340b430213084b961b8a0b860b892b690b680b6b28681b361b370b36032436163b082b032b0b260b430b130 box11654_15_gram21_run0_eq (run_from_eq row11654Orientation.signs 32 30 0x6432436132b0b290642063986198609892b6b28642a5a25464934293a4838243814361329041403132b0a290934091302130431084b9639892b690b6b28642a542934093a483a273a073b46372637063a092603243619041403163b082b072b032b09340b430431084b961b860b892b690b680b6b2866493a2934093 box11654_15_gram21_run32_eq (box11654_15_gram21_run64_eq))

def box11654_15_gram21 : Tree 12 := .close 94 0x6432436132b0b290642063986198609892b6b28642a5a25464934293a4838243814361329041403132b0a290934091302130431084b9639892b690b6b28642a542934093a483a273a073b46372637063a092603243619041403163b082b072b032b09340b430431084b961b860b892b690b680b6b2866493a293409370638143613260324361403163b082b032b043909340b430213084b961b8a0b860b892b690b680b6b28681b361b370b36032436163b082b032b0b260b430b130
private theorem box11654_15_gram21_checked : box11654_15_gram21.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box11654_15_gram21_run (by decide +kernel)

private def box11654_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram20_right.bind (run row11654Orientation.signs 32 0x436232b06398b28642a5a2546493a48382434361a2909340632084b964b9a9b861b8a0b860b892b690b680b642a542934093a483b463814361326032ba7143619041403132b0a290b2609340b430213084b9a9b861b8a0b892b664934093a183a073b4637063814361326032ba714361403132b09380b260b43081302130632061b890b860b890b680b66493a1838143613260324361403132b043909380b26081302130632084b961b890b860b890b680b681b36132603232b0b260b430b130))).map Grid.toRows)
private def box11654_15_gram22_run0 : Option (Grid 12) := box11654_15_gram22_run0Rows.map Grid.ofRows
private theorem box11654_15_gram22_run0_eq : (box11654_15_gram20_right.bind (run row11654Orientation.signs 32 0x436232b06398b28642a5a2546493a48382434361a2909340632084b964b9a9b861b8a0b860b892b690b680b642a542934093a483b463814361326032ba7143619041403132b0a290b2609340b430213084b9a9b861b8a0b892b664934093a183a073b4637063814361326032ba714361403132b09380b260b43081302130632061b890b860b890b680b66493a1838143613260324361403132b043909380b26081302130632084b961b890b860b890b680b681b36132603232b0b260b430b130)) = box11654_15_gram22_run0 := by decide +kernel

private def box11654_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram22_run0.bind (run row11654Orientation.signs 32 0x436232b06398b28642a5a2546493a48382434361a2909340632084b964b9a9b861b8a0b860b892b690b680b642a542934093a483b463814361326032ba7143619041403132b0a290b2609340b430213084b9a9b861b8a0b892b664934093a183a073b4637063814361326032ba714361403132b09380b260b430813021306320))).map Grid.toRows)
private def box11654_15_gram22_run32 : Option (Grid 12) := box11654_15_gram22_run32Rows.map Grid.ofRows
private theorem box11654_15_gram22_run32_eq : (box11654_15_gram22_run0.bind (run row11654Orientation.signs 32 0x436232b06398b28642a5a2546493a48382434361a2909340632084b964b9a9b861b8a0b860b892b690b680b642a542934093a483b463814361326032ba7143619041403132b0a290b2609340b430213084b9a9b861b8a0b892b664934093a183a073b4637063814361326032ba714361403132b09380b260b430813021306320)) = box11654_15_gram22_run32 := by decide +kernel

private def box11654_15_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram22_run32.bind (run row11654Orientation.signs 32 0x436232b06398b28642a5a2546493a48382434361a2909340632084b964b9a9b861b8a0b860b892b690b680b642a542934093a483b463814361326032ba714361))).map Grid.toRows)
private def box11654_15_gram22_run64 : Option (Grid 12) := box11654_15_gram22_run64Rows.map Grid.ofRows
private theorem box11654_15_gram22_run64_eq : (box11654_15_gram22_run32.bind (run row11654Orientation.signs 32 0x436232b06398b28642a5a2546493a48382434361a2909340632084b964b9a9b861b8a0b860b892b690b680b642a542934093a483b463814361326032ba714361)) = box11654_15_gram22_run64 := by decide +kernel

private theorem box11654_15_gram22_run : box11654_15_gram20_right.bind (run row11654Orientation.signs 96 0x436232b06398b28642a5a2546493a48382434361a2909340632084b964b9a9b861b8a0b860b892b690b680b642a542934093a483b463814361326032ba7143619041403132b0a290b2609340b430213084b9a9b861b8a0b892b664934093a183a073b4637063814361326032ba714361403132b09380b260b43081302130632061b890b860b890b680b66493a1838143613260324361403132b043909380b26081302130632084b961b890b860b890b680b681b36132603232b0b260b430b130) = box11654_15_gram22_run64 :=
  run_from_eq row11654Orientation.signs 32 64 0x436232b06398b28642a5a2546493a48382434361a2909340632084b964b9a9b861b8a0b860b892b690b680b642a542934093a483b463814361326032ba7143619041403132b0a290b2609340b430213084b9a9b861b8a0b892b664934093a183a073b4637063814361326032ba714361403132b09380b260b43081302130632061b890b860b890b680b66493a1838143613260324361403132b043909380b26081302130632084b961b890b860b890b680b681b36132603232b0b260b430b130 box11654_15_gram22_run0_eq (run_from_eq row11654Orientation.signs 32 32 0x436232b06398b28642a5a2546493a48382434361a2909340632084b964b9a9b861b8a0b860b892b690b680b642a542934093a483b463814361326032ba7143619041403132b0a290b2609340b430213084b9a9b861b8a0b892b664934093a183a073b4637063814361326032ba714361403132b09380b260b430813021306320 box11654_15_gram22_run32_eq (box11654_15_gram22_run64_eq))

def box11654_15_gram22 : Tree 12 := .close 96 0x436232b06398b28642a5a2546493a48382434361a2909340632084b964b9a9b861b8a0b860b892b690b680b642a542934093a483b463814361326032ba7143619041403132b0a290b2609340b430213084b9a9b861b8a0b892b664934093a183a073b4637063814361326032ba714361403132b09380b260b43081302130632061b890b860b890b680b66493a1838143613260324361403132b043909380b26081302130632084b961b890b860b890b680b681b36132603232b0b260b430b130
private theorem box11654_15_gram22_checked : box11654_15_gram22.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box11654_15_gram22_run (by decide +kernel)

def box11654_15_gram20 : Tree 12 := .split 38 0x90414031409343619380617084b690b6603276b032b0b260b430213061b860b8619880b64093706360324361403132b0b26091b890b860b8619880b681b361b370b3ba73603232b0b260b130 0 11 (131468523521387) box11654_15_gram21 box11654_15_gram22
private theorem box11654_15_gram20_checked : box11654_15_gram20.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box11654_15_gram20_run box11654_15_gram20_left_eq box11654_15_gram20_right_eq box11654_15_gram21_checked box11654_15_gram22_checked

private def box11654_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram19_right.bind (run row11654Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11654_15_gram23_run0 : Option (Grid 12) := box11654_15_gram23_run0Rows.map Grid.ofRows
private theorem box11654_15_gram23_run0_eq : (box11654_15_gram19_right.bind (run row11654Orientation.signs 1 0xb083)) = box11654_15_gram23_run0 := by decide +kernel

private theorem box11654_15_gram23_run : box11654_15_gram19_right.bind (run row11654Orientation.signs 1 0xb083) = box11654_15_gram23_run0 :=
  box11654_15_gram23_run0_eq

def box11654_15_gram23 : Tree 12 := .close 1 0xb083
private theorem box11654_15_gram23_checked : box11654_15_gram23.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box11654_15_gram23_run (by decide +kernel)

def box11654_15_gram19 : Tree 12 := .split 1 0x60b8 3 11 (124714160652562) box11654_15_gram20 box11654_15_gram23
private theorem box11654_15_gram19_checked : box11654_15_gram19.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box11654_15_gram19_run box11654_15_gram19_left_eq box11654_15_gram19_right_eq box11654_15_gram20_checked box11654_15_gram23_checked

def box11654_15_gram17 : Tree 12 := .split 4 0x4391913090b890b6 0 11 (115822456695777) box11654_15_gram18 box11654_15_gram19
private theorem box11654_15_gram17_checked : box11654_15_gram17.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box11654_15_gram17_run box11654_15_gram17_left_eq box11654_15_gram17_right_eq box11654_15_gram18_checked box11654_15_gram19_checked

private def box11654_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram16_right.bind (run row11654Orientation.signs 1 0x90b8))).map Grid.toRows)
private def box11654_15_gram24_run0 : Option (Grid 12) := box11654_15_gram24_run0Rows.map Grid.ofRows
private theorem box11654_15_gram24_run0_eq : (box11654_15_gram16_right.bind (run row11654Orientation.signs 1 0x90b8)) = box11654_15_gram24_run0 := by decide +kernel

private theorem box11654_15_gram24_run : box11654_15_gram16_right.bind (run row11654Orientation.signs 1 0x90b8) = box11654_15_gram24_run0 :=
  box11654_15_gram24_run0_eq

private def box11654_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram24_run0 0 0 0 11 (178406723998218) false).map Grid.toRows)
private def box11654_15_gram24_left : Option (Grid 12) := box11654_15_gram24_leftRows.map Grid.ofRows
private theorem box11654_15_gram24_left_eq : splitChild? row11654Orientation.signs box11654_15_gram24_run0 0 0 0 11 (178406723998218) false = box11654_15_gram24_left := by decide +kernel

private def box11654_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram24_run0 0 0 0 11 (178406723998218) true).map Grid.toRows)
private def box11654_15_gram24_right : Option (Grid 12) := box11654_15_gram24_rightRows.map Grid.ofRows
private theorem box11654_15_gram24_right_eq : splitChild? row11654Orientation.signs box11654_15_gram24_run0 0 0 0 11 (178406723998218) true = box11654_15_gram24_right := by decide +kernel

private def box11654_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram24_left.bind (run row11654Orientation.signs 4 0x609890b681b3b130))).map Grid.toRows)
private def box11654_15_gram25_run0 : Option (Grid 12) := box11654_15_gram25_run0Rows.map Grid.ofRows
private theorem box11654_15_gram25_run0_eq : (box11654_15_gram24_left.bind (run row11654Orientation.signs 4 0x609890b681b3b130)) = box11654_15_gram25_run0 := by decide +kernel

private theorem box11654_15_gram25_run : box11654_15_gram24_left.bind (run row11654Orientation.signs 4 0x609890b681b3b130) = box11654_15_gram25_run0 :=
  box11654_15_gram25_run0_eq

private def box11654_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram25_run0 0 0 3 11 (124339003092851) false).map Grid.toRows)
private def box11654_15_gram25_left : Option (Grid 12) := box11654_15_gram25_leftRows.map Grid.ofRows
private theorem box11654_15_gram25_left_eq : splitChild? row11654Orientation.signs box11654_15_gram25_run0 0 0 3 11 (124339003092851) false = box11654_15_gram25_left := by decide +kernel

private def box11654_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram25_run0 0 0 3 11 (124339003092851) true).map Grid.toRows)
private def box11654_15_gram25_right : Option (Grid 12) := box11654_15_gram25_rightRows.map Grid.ofRows
private theorem box11654_15_gram25_right_eq : splitChild? row11654Orientation.signs box11654_15_gram25_run0 0 0 3 11 (124339003092851) true = box11654_15_gram25_right := by decide +kernel

private def box11654_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram25_left.bind (run row11654Orientation.signs 17 0xa1834361813061302130632060b880b6603232b0b26060b880b660b8603232b0b230))).map Grid.toRows)
private def box11654_15_gram26_run0 : Option (Grid 12) := box11654_15_gram26_run0Rows.map Grid.ofRows
private theorem box11654_15_gram26_run0_eq : (box11654_15_gram25_left.bind (run row11654Orientation.signs 17 0xa1834361813061302130632060b880b6603232b0b26060b880b660b8603232b0b230)) = box11654_15_gram26_run0 := by decide +kernel

private theorem box11654_15_gram26_run : box11654_15_gram25_left.bind (run row11654Orientation.signs 17 0xa1834361813061302130632060b880b6603232b0b26060b880b660b8603232b0b230) = box11654_15_gram26_run0 :=
  box11654_15_gram26_run0_eq

private def box11654_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram26_run0 0 0 0 11 (162760657172608) false).map Grid.toRows)
private def box11654_15_gram26_left : Option (Grid 12) := box11654_15_gram26_leftRows.map Grid.ofRows
private theorem box11654_15_gram26_left_eq : splitChild? row11654Orientation.signs box11654_15_gram26_run0 0 0 0 11 (162760657172608) false = box11654_15_gram26_left := by decide +kernel

private def box11654_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram26_run0 0 0 0 11 (162760657172608) true).map Grid.toRows)
private def box11654_15_gram26_right : Option (Grid 12) := box11654_15_gram26_rightRows.map Grid.ofRows
private theorem box11654_15_gram26_right_eq : splitChild? row11654Orientation.signs box11654_15_gram26_run0 0 0 0 11 (162760657172608) true = box11654_15_gram26_right := by decide +kernel

private def box11654_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram26_left.bind (run row11654Orientation.signs 32 0x42a5a25442634361a490a290a9b861b8a0b890b892b690b680b6a495649340936032ba714361403132b0a183a083a07371637063613276b1436176b09380b26081302130632061b860b890b680b66132603232b0b260b130))).map Grid.toRows)
private def box11654_15_gram27_run0 : Option (Grid 12) := box11654_15_gram27_run0Rows.map Grid.ofRows
private theorem box11654_15_gram27_run0_eq : (box11654_15_gram26_left.bind (run row11654Orientation.signs 32 0x42a5a25442634361a490a290a9b861b8a0b890b892b690b680b6a495649340936032ba714361403132b0a183a083a07371637063613276b1436176b09380b26081302130632061b860b890b680b66132603232b0b260b130)) = box11654_15_gram27_run0 := by decide +kernel

private def box11654_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram27_run0.bind (run row11654Orientation.signs 12 0x42a5a25442634361a490a290a9b861b8a0b890b892b690b6))).map Grid.toRows)
private def box11654_15_gram27_run32 : Option (Grid 12) := box11654_15_gram27_run32Rows.map Grid.ofRows
private theorem box11654_15_gram27_run32_eq : (box11654_15_gram27_run0.bind (run row11654Orientation.signs 12 0x42a5a25442634361a490a290a9b861b8a0b890b892b690b6)) = box11654_15_gram27_run32 := by decide +kernel

private theorem box11654_15_gram27_run : box11654_15_gram26_left.bind (run row11654Orientation.signs 44 0x42a5a25442634361a490a290a9b861b8a0b890b892b690b680b6a495649340936032ba714361403132b0a183a083a07371637063613276b1436176b09380b26081302130632061b860b890b680b66132603232b0b260b130) = box11654_15_gram27_run32 :=
  run_from_eq row11654Orientation.signs 32 12 0x42a5a25442634361a490a290a9b861b8a0b890b892b690b680b6a495649340936032ba714361403132b0a183a083a07371637063613276b1436176b09380b26081302130632061b860b890b680b66132603232b0b260b130 box11654_15_gram27_run0_eq (box11654_15_gram27_run32_eq)

def box11654_15_gram27 : Tree 12 := .close 44 0x42a5a25442634361a490a290a9b861b8a0b890b892b690b680b6a495649340936032ba714361403132b0a183a083a07371637063613276b1436176b09380b26081302130632061b860b890b680b66132603232b0b260b130
private theorem box11654_15_gram27_checked : box11654_15_gram27.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box11654_15_gram27_run (by decide +kernel)

private def box11654_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram26_right.bind (run row11654Orientation.signs 32 0x42a54293938243618231a490a29021802130321061b8a0b892b690b680b6a2862183a083a073908281326032403182b032b0b2802130a9b8a6b860b882b680b670b36032ba7132b0b260b230b130))).map Grid.toRows)
private def box11654_15_gram28_run0 : Option (Grid 12) := box11654_15_gram28_run0Rows.map Grid.ofRows
private theorem box11654_15_gram28_run0_eq : (box11654_15_gram26_right.bind (run row11654Orientation.signs 32 0x42a54293938243618231a490a29021802130321061b8a0b892b690b680b6a2862183a083a073908281326032403182b032b0b2802130a9b8a6b860b882b680b670b36032ba7132b0b260b230b130)) = box11654_15_gram28_run0 := by decide +kernel

private def box11654_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram28_run0.bind (run row11654Orientation.signs 7 0x42a54293938243618231a490a290))).map Grid.toRows)
private def box11654_15_gram28_run32 : Option (Grid 12) := box11654_15_gram28_run32Rows.map Grid.ofRows
private theorem box11654_15_gram28_run32_eq : (box11654_15_gram28_run0.bind (run row11654Orientation.signs 7 0x42a54293938243618231a490a290)) = box11654_15_gram28_run32 := by decide +kernel

private theorem box11654_15_gram28_run : box11654_15_gram26_right.bind (run row11654Orientation.signs 39 0x42a54293938243618231a490a29021802130321061b8a0b892b690b680b6a2862183a083a073908281326032403182b032b0b2802130a9b8a6b860b882b680b670b36032ba7132b0b260b230b130) = box11654_15_gram28_run32 :=
  run_from_eq row11654Orientation.signs 32 7 0x42a54293938243618231a490a29021802130321061b8a0b892b690b680b6a2862183a083a073908281326032403182b032b0b2802130a9b8a6b860b882b680b670b36032ba7132b0b260b230b130 box11654_15_gram28_run0_eq (box11654_15_gram28_run32_eq)

def box11654_15_gram28 : Tree 12 := .close 39 0x42a54293938243618231a490a29021802130321061b8a0b892b690b680b6a2862183a083a073908281326032403182b032b0b2802130a9b8a6b860b882b680b670b36032ba7132b0b260b230b130
private theorem box11654_15_gram28_checked : box11654_15_gram28.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram26_right = true :=
  Tree.checkToFrom_close_eq box11654_15_gram28_run (by decide +kernel)

def box11654_15_gram26 : Tree 12 := .split 17 0xa1834361813061302130632060b880b6603232b0b26060b880b660b8603232b0b230 0 11 (162760657172608) box11654_15_gram27 box11654_15_gram28
private theorem box11654_15_gram26_checked : box11654_15_gram26.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram25_left = true :=
  Tree.checkToFrom_split_eq box11654_15_gram26_run box11654_15_gram26_left_eq box11654_15_gram26_right_eq box11654_15_gram27_checked box11654_15_gram28_checked

private def box11654_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram25_right.bind (run row11654Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11654_15_gram29_run0 : Option (Grid 12) := box11654_15_gram29_run0Rows.map Grid.ofRows
private theorem box11654_15_gram29_run0_eq : (box11654_15_gram25_right.bind (run row11654Orientation.signs 1 0xb083)) = box11654_15_gram29_run0 := by decide +kernel

private theorem box11654_15_gram29_run : box11654_15_gram25_right.bind (run row11654Orientation.signs 1 0xb083) = box11654_15_gram29_run0 :=
  box11654_15_gram29_run0_eq

def box11654_15_gram29 : Tree 12 := .close 1 0xb083
private theorem box11654_15_gram29_checked : box11654_15_gram29.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box11654_15_gram29_run (by decide +kernel)

def box11654_15_gram25 : Tree 12 := .split 4 0x609890b681b3b130 3 11 (124339003092851) box11654_15_gram26 box11654_15_gram29
private theorem box11654_15_gram25_checked : box11654_15_gram25.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box11654_15_gram25_run box11654_15_gram25_left_eq box11654_15_gram25_right_eq box11654_15_gram26_checked box11654_15_gram29_checked

private theorem box11654_15_gram30_run : box11654_15_gram24_right.bind (run row11654Orientation.signs 0 0x0) = box11654_15_gram24_right :=
  run_from_zero row11654Orientation.signs 0 box11654_15_gram24_right

private def box11654_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram24_right 0 0 3 11 (125032927264553) false).map Grid.toRows)
private def box11654_15_gram30_left : Option (Grid 12) := box11654_15_gram30_leftRows.map Grid.ofRows
private theorem box11654_15_gram30_left_eq : splitChild? row11654Orientation.signs box11654_15_gram24_right 0 0 3 11 (125032927264553) false = box11654_15_gram30_left := by decide +kernel

private def box11654_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram24_right 0 0 3 11 (125032927264553) true).map Grid.toRows)
private def box11654_15_gram30_right : Option (Grid 12) := box11654_15_gram30_rightRows.map Grid.ofRows
private theorem box11654_15_gram30_right_eq : splitChild? row11654Orientation.signs box11654_15_gram24_right 0 0 3 11 (125032927264553) true = box11654_15_gram30_right := by decide +kernel

private def box11654_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram30_left.bind (run row11654Orientation.signs 5 0x82b672b632b0b2302130))).map Grid.toRows)
private def box11654_15_gram31_run0 : Option (Grid 12) := box11654_15_gram31_run0Rows.map Grid.ofRows
private theorem box11654_15_gram31_run0_eq : (box11654_15_gram30_left.bind (run row11654Orientation.signs 5 0x82b672b632b0b2302130)) = box11654_15_gram31_run0 := by decide +kernel

private theorem box11654_15_gram31_run : box11654_15_gram30_left.bind (run row11654Orientation.signs 5 0x82b672b632b0b2302130) = box11654_15_gram31_run0 :=
  box11654_15_gram31_run0_eq

private def box11654_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram31_run0 0 0 0 11 (194052790823828) false).map Grid.toRows)
private def box11654_15_gram31_left : Option (Grid 12) := box11654_15_gram31_leftRows.map Grid.ofRows
private theorem box11654_15_gram31_left_eq : splitChild? row11654Orientation.signs box11654_15_gram31_run0 0 0 0 11 (194052790823828) false = box11654_15_gram31_left := by decide +kernel

private def box11654_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11654Orientation.signs box11654_15_gram31_run0 0 0 0 11 (194052790823828) true).map Grid.toRows)
private def box11654_15_gram31_right : Option (Grid 12) := box11654_15_gram31_rightRows.map Grid.ofRows
private theorem box11654_15_gram31_right_eq : splitChild? row11654Orientation.signs box11654_15_gram31_run0 0 0 0 11 (194052790823828) true = box11654_15_gram31_right := by decide +kernel

private def box11654_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram31_left.bind (run row11654Orientation.signs 17 0xb821b280b230b13081302130b32082b6218380b28172873272b172b032b0b280b130))).map Grid.toRows)
private def box11654_15_gram32_run0 : Option (Grid 12) := box11654_15_gram32_run0Rows.map Grid.ofRows
private theorem box11654_15_gram32_run0_eq : (box11654_15_gram31_left.bind (run row11654Orientation.signs 17 0xb821b280b230b13081302130b32082b6218380b28172873272b172b032b0b280b130)) = box11654_15_gram32_run0 := by decide +kernel

private theorem box11654_15_gram32_run : box11654_15_gram31_left.bind (run row11654Orientation.signs 17 0xb821b280b230b13081302130b32082b6218380b28172873272b172b032b0b280b130) = box11654_15_gram32_run0 :=
  box11654_15_gram32_run0_eq

def box11654_15_gram32 : Tree 12 := .close 17 0xb821b280b230b13081302130b32082b6218380b28172873272b172b032b0b280b130
private theorem box11654_15_gram32_checked : box11654_15_gram32.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box11654_15_gram32_run (by decide +kernel)

private def box11654_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram31_right.bind (run row11654Orientation.signs 6 0xb280b23082b632b0b280b230))).map Grid.toRows)
private def box11654_15_gram33_run0 : Option (Grid 12) := box11654_15_gram33_run0Rows.map Grid.ofRows
private theorem box11654_15_gram33_run0_eq : (box11654_15_gram31_right.bind (run row11654Orientation.signs 6 0xb280b23082b632b0b280b230)) = box11654_15_gram33_run0 := by decide +kernel

private theorem box11654_15_gram33_run : box11654_15_gram31_right.bind (run row11654Orientation.signs 6 0xb280b23082b632b0b280b230) = box11654_15_gram33_run0 :=
  box11654_15_gram33_run0_eq

def box11654_15_gram33 : Tree 12 := .close 6 0xb280b23082b632b0b280b230
private theorem box11654_15_gram33_checked : box11654_15_gram33.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box11654_15_gram33_run (by decide +kernel)

def box11654_15_gram31 : Tree 12 := .split 5 0x82b672b632b0b2302130 0 11 (194052790823828) box11654_15_gram32 box11654_15_gram33
private theorem box11654_15_gram31_checked : box11654_15_gram31.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box11654_15_gram31_run box11654_15_gram31_left_eq box11654_15_gram31_right_eq box11654_15_gram32_checked box11654_15_gram33_checked

private def box11654_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11654_15_gram30_right.bind (run row11654Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11654_15_gram34_run0 : Option (Grid 12) := box11654_15_gram34_run0Rows.map Grid.ofRows
private theorem box11654_15_gram34_run0_eq : (box11654_15_gram30_right.bind (run row11654Orientation.signs 1 0xb083)) = box11654_15_gram34_run0 := by decide +kernel

private theorem box11654_15_gram34_run : box11654_15_gram30_right.bind (run row11654Orientation.signs 1 0xb083) = box11654_15_gram34_run0 :=
  box11654_15_gram34_run0_eq

def box11654_15_gram34 : Tree 12 := .close 1 0xb083
private theorem box11654_15_gram34_checked : box11654_15_gram34.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box11654_15_gram34_run (by decide +kernel)

def box11654_15_gram30 : Tree 12 := .split 0 0x0 3 11 (125032927264553) box11654_15_gram31 box11654_15_gram34
private theorem box11654_15_gram30_checked : box11654_15_gram30.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box11654_15_gram30_run box11654_15_gram30_left_eq box11654_15_gram30_right_eq box11654_15_gram31_checked box11654_15_gram34_checked

def box11654_15_gram24 : Tree 12 := .split 1 0x90b8 0 11 (178406723998218) box11654_15_gram25 box11654_15_gram30
private theorem box11654_15_gram24_checked : box11654_15_gram24.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram16_right = true :=
  Tree.checkToFrom_split_eq box11654_15_gram24_run box11654_15_gram24_left_eq box11654_15_gram24_right_eq box11654_15_gram25_checked box11654_15_gram30_checked

def box11654_15_gram16 : Tree 12 := .split 6 0xb3969083a3b893b863b7b263 0 11 (147114590346998) box11654_15_gram17 box11654_15_gram24
private theorem box11654_15_gram16_checked : box11654_15_gram16.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box11654_15_gram16_run box11654_15_gram16_left_eq box11654_15_gram16_right_eq box11654_15_gram17_checked box11654_15_gram24_checked

def box11654_15_gram6 : Tree 12 := .split 0 0x0 3 11 (93911658186324) box11654_15_gram7 box11654_15_gram16
private theorem box11654_15_gram6_checked : box11654_15_gram6.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box11654_15_gram6_run box11654_15_gram6_left_eq box11654_15_gram6_right_eq box11654_15_gram7_checked box11654_15_gram16_checked

def box11654_15_gram0 : Tree 12 := .split 8 0x908382b993b8b083b263603240313260 0 11 (84530323044557) box11654_15_gram1 box11654_15_gram6
private theorem box11654_15_gram0_checked : box11654_15_gram0.checkToFrom row11654Orientation.signs (fun _ => false) box11654_15_start = true :=
  Tree.checkToFrom_split_eq box11654_15_gram0_run box11654_15_gram0_left_eq box11654_15_gram0_right_eq box11654_15_gram1_checked box11654_15_gram6_checked

def box11654_15 : CoherenceTree 12 := .box box11654_15_gram0

theorem box11654_15_checked : box11654_15.withAngles row11654Pattern row11654Orientation.signs row11654Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11654Pattern) (s := row11654Orientation.signs) (cuts := row11654Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box11654_15_gram0)
    box11654_15_start_eq box11654_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
