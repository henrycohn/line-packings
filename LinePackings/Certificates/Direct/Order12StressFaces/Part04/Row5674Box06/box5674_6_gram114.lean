module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box06.Bounds

/-! # Gram checks for row 5674 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_6_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram66_right.bind (run row5674Orientation.signs 8 0x213032969321213032969321916221308194))).map Grid.toRows)
private def box5674_6_gram114_run0 : Option (Grid 12) := box5674_6_gram114_run0Rows.map Grid.ofRows
private theorem box5674_6_gram114_run0_eq : (box5674_6_gram66_right.bind (run row5674Orientation.signs 8 0x213032969321213032969321916221308194)) = box5674_6_gram114_run0 := by decide +kernel

private def box5674_6_gram114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram114_run0.bind (run row5674Orientation.signs 1 0x2130))).map Grid.toRows)
private def box5674_6_gram114_run8 : Option (Grid 12) := box5674_6_gram114_run8Rows.map Grid.ofRows
private theorem box5674_6_gram114_run8_eq : (box5674_6_gram114_run0.bind (run row5674Orientation.signs 1 0x2130)) = box5674_6_gram114_run8 := by decide +kernel

private theorem box5674_6_gram114_run : box5674_6_gram66_right.bind (run row5674Orientation.signs 9 0x213032969321213032969321916221308194) = box5674_6_gram114_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0x213032969321213032969321916221308194 box5674_6_gram114_run0_eq (box5674_6_gram114_run8_eq)

private def box5674_6_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram114_run8 0 0 7 9 (-66641564686245) false).map Grid.toRows)
private def box5674_6_gram114_left : Option (Grid 12) := box5674_6_gram114_leftRows.map Grid.ofRows
private theorem box5674_6_gram114_left_eq : splitChild? row5674Orientation.signs box5674_6_gram114_run8 0 0 7 9 (-66641564686245) false = box5674_6_gram114_left := by decide +kernel

private def box5674_6_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram114_run8 0 0 7 9 (-66641564686245) true).map Grid.toRows)
private def box5674_6_gram114_right : Option (Grid 12) := box5674_6_gram114_rightRows.map Grid.ofRows
private theorem box5674_6_gram114_right_eq : splitChild? row5674Orientation.signs box5674_6_gram114_run8 0 0 7 9 (-66641564686245) true = box5674_6_gram114_right := by decide +kernel

private def box5674_6_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram114_left.bind (run row5674Orientation.signs 8 0x329671b3b16291629321213032103296b2939362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210))).map Grid.toRows)
private def box5674_6_gram115_run0 : Option (Grid 12) := box5674_6_gram115_run0Rows.map Grid.ofRows
private theorem box5674_6_gram115_run0_eq : (box5674_6_gram114_left.bind (run row5674Orientation.signs 8 0x329671b3b16291629321213032103296b2939362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210)) = box5674_6_gram115_run0 := by decide +kernel

private def box5674_6_gram115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram115_run0.bind (run row5674Orientation.signs 8 0x329671b3b16291629321213032103296b29393629162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162))).map Grid.toRows)
private def box5674_6_gram115_run8 : Option (Grid 12) := box5674_6_gram115_run8Rows.map Grid.ofRows
private theorem box5674_6_gram115_run8_eq : (box5674_6_gram115_run0.bind (run row5674Orientation.signs 8 0x329671b3b16291629321213032103296b29393629162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162)) = box5674_6_gram115_run8 := by decide +kernel

private def box5674_6_gram115_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram115_run8.bind (run row5674Orientation.signs 8 0x329671b3b16291629321213032103296b293936291629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130))).map Grid.toRows)
private def box5674_6_gram115_run16 : Option (Grid 12) := box5674_6_gram115_run16Rows.map Grid.ofRows
private theorem box5674_6_gram115_run16_eq : (box5674_6_gram115_run8.bind (run row5674Orientation.signs 8 0x329671b3b16291629321213032103296b293936291629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130)) = box5674_6_gram115_run16 := by decide +kernel

private def box5674_6_gram115_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram115_run16.bind (run row5674Orientation.signs 8 0x329671b3b16291629321213032103296b2939362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296))).map Grid.toRows)
private def box5674_6_gram115_run24 : Option (Grid 12) := box5674_6_gram115_run24Rows.map Grid.ofRows
private theorem box5674_6_gram115_run24_eq : (box5674_6_gram115_run16.bind (run row5674Orientation.signs 8 0x329671b3b16291629321213032103296b2939362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296)) = box5674_6_gram115_run24 := by decide +kernel

private def box5674_6_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram115_run24.bind (run row5674Orientation.signs 8 0x329671b3b16291629321213032103296b29393629162932121303210329691629321213032103296916293212130321032969162932121303210329691629321))).map Grid.toRows)
private def box5674_6_gram115_run32 : Option (Grid 12) := box5674_6_gram115_run32Rows.map Grid.ofRows
private theorem box5674_6_gram115_run32_eq : (box5674_6_gram115_run24.bind (run row5674Orientation.signs 8 0x329671b3b16291629321213032103296b29393629162932121303210329691629321213032103296916293212130321032969162932121303210329691629321)) = box5674_6_gram115_run32 := by decide +kernel

private def box5674_6_gram115_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram115_run32.bind (run row5674Orientation.signs 8 0x329671b3b16291629321213032103296b293936291629321213032103296916293212130321032969162932121303210))).map Grid.toRows)
private def box5674_6_gram115_run40 : Option (Grid 12) := box5674_6_gram115_run40Rows.map Grid.ofRows
private theorem box5674_6_gram115_run40_eq : (box5674_6_gram115_run32.bind (run row5674Orientation.signs 8 0x329671b3b16291629321213032103296b293936291629321213032103296916293212130321032969162932121303210)) = box5674_6_gram115_run40 := by decide +kernel

private def box5674_6_gram115_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram115_run40.bind (run row5674Orientation.signs 8 0x329671b3b16291629321213032103296b2939362916293212130321032969162))).map Grid.toRows)
private def box5674_6_gram115_run48 : Option (Grid 12) := box5674_6_gram115_run48Rows.map Grid.ofRows
private theorem box5674_6_gram115_run48_eq : (box5674_6_gram115_run40.bind (run row5674Orientation.signs 8 0x329671b3b16291629321213032103296b2939362916293212130321032969162)) = box5674_6_gram115_run48 := by decide +kernel

private def box5674_6_gram115_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram115_run48.bind (run row5674Orientation.signs 8 0x329671b3b16291629321213032103296))).map Grid.toRows)
private def box5674_6_gram115_run56 : Option (Grid 12) := box5674_6_gram115_run56Rows.map Grid.ofRows
private theorem box5674_6_gram115_run56_eq : (box5674_6_gram115_run48.bind (run row5674Orientation.signs 8 0x329671b3b16291629321213032103296)) = box5674_6_gram115_run56 := by decide +kernel

private theorem box5674_6_gram115_run : box5674_6_gram114_left.bind (run row5674Orientation.signs 64 0x329671b3b16291629321213032103296b2939362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210) = box5674_6_gram115_run56 :=
  run_from_eq row5674Orientation.signs 8 56 0x329671b3b16291629321213032103296b2939362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210 box5674_6_gram115_run0_eq (run_from_eq row5674Orientation.signs 8 48 0x329671b3b16291629321213032103296b29393629162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162 box5674_6_gram115_run8_eq (run_from_eq row5674Orientation.signs 8 40 0x329671b3b16291629321213032103296b293936291629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130 box5674_6_gram115_run16_eq (run_from_eq row5674Orientation.signs 8 32 0x329671b3b16291629321213032103296b2939362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296 box5674_6_gram115_run24_eq (run_from_eq row5674Orientation.signs 8 24 0x329671b3b16291629321213032103296b29393629162932121303210329691629321213032103296916293212130321032969162932121303210329691629321 box5674_6_gram115_run32_eq (run_from_eq row5674Orientation.signs 8 16 0x329671b3b16291629321213032103296b293936291629321213032103296916293212130321032969162932121303210 box5674_6_gram115_run40_eq (run_from_eq row5674Orientation.signs 8 8 0x329671b3b16291629321213032103296b2939362916293212130321032969162 box5674_6_gram115_run48_eq (box5674_6_gram115_run56_eq)))))))

private def box5674_6_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram115_run56 0 0 3 9 (-98509921707533) false).map Grid.toRows)
private def box5674_6_gram115_left : Option (Grid 12) := box5674_6_gram115_leftRows.map Grid.ofRows
private theorem box5674_6_gram115_left_eq : splitChild? row5674Orientation.signs box5674_6_gram115_run56 0 0 3 9 (-98509921707533) false = box5674_6_gram115_left := by decide +kernel

private def box5674_6_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram115_run56 0 0 3 9 (-98509921707533) true).map Grid.toRows)
private def box5674_6_gram115_right : Option (Grid 12) := box5674_6_gram115_rightRows.map Grid.ofRows
private theorem box5674_6_gram115_right_eq : splitChild? row5674Orientation.signs box5674_6_gram115_run56 0 0 3 9 (-98509921707533) true = box5674_6_gram115_right := by decide +kernel

private def box5674_6_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram115_left.bind (run row5674Orientation.signs 8 0xb194b941b921b43021303210b3963296b194b094b2939173b162b93243914091926190319321b430213032103296b29371939173b0624391409190319321213032103296b29371939173932121303210))).map Grid.toRows)
private def box5674_6_gram116_run0 : Option (Grid 12) := box5674_6_gram116_run0Rows.map Grid.ofRows
private theorem box5674_6_gram116_run0_eq : (box5674_6_gram115_left.bind (run row5674Orientation.signs 8 0xb194b941b921b43021303210b3963296b194b094b2939173b162b93243914091926190319321b430213032103296b29371939173b0624391409190319321213032103296b29371939173932121303210)) = box5674_6_gram116_run0 := by decide +kernel

private def box5674_6_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram116_run0.bind (run row5674Orientation.signs 8 0xb194b941b921b43021303210b3963296b194b094b2939173b162b93243914091926190319321b430213032103296b29371939173b06243914091903193212130))).map Grid.toRows)
private def box5674_6_gram116_run8 : Option (Grid 12) := box5674_6_gram116_run8Rows.map Grid.ofRows
private theorem box5674_6_gram116_run8_eq : (box5674_6_gram116_run0.bind (run row5674Orientation.signs 8 0xb194b941b921b43021303210b3963296b194b094b2939173b162b93243914091926190319321b430213032103296b29371939173b06243914091903193212130)) = box5674_6_gram116_run8 := by decide +kernel

private def box5674_6_gram116_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram116_run8.bind (run row5674Orientation.signs 8 0xb194b941b921b43021303210b3963296b194b094b2939173b162b93243914091926190319321b430213032103296b293))).map Grid.toRows)
private def box5674_6_gram116_run16 : Option (Grid 12) := box5674_6_gram116_run16Rows.map Grid.ofRows
private theorem box5674_6_gram116_run16_eq : (box5674_6_gram116_run8.bind (run row5674Orientation.signs 8 0xb194b941b921b43021303210b3963296b194b094b2939173b162b93243914091926190319321b430213032103296b293)) = box5674_6_gram116_run16 := by decide +kernel

private def box5674_6_gram116_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram116_run16.bind (run row5674Orientation.signs 8 0xb194b941b921b43021303210b3963296b194b094b2939173b162b93243914091))).map Grid.toRows)
private def box5674_6_gram116_run24 : Option (Grid 12) := box5674_6_gram116_run24Rows.map Grid.ofRows
private theorem box5674_6_gram116_run24_eq : (box5674_6_gram116_run16.bind (run row5674Orientation.signs 8 0xb194b941b921b43021303210b3963296b194b094b2939173b162b93243914091)) = box5674_6_gram116_run24 := by decide +kernel

private def box5674_6_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram116_run24.bind (run row5674Orientation.signs 8 0xb194b941b921b43021303210b3963296))).map Grid.toRows)
private def box5674_6_gram116_run32 : Option (Grid 12) := box5674_6_gram116_run32Rows.map Grid.ofRows
private theorem box5674_6_gram116_run32_eq : (box5674_6_gram116_run24.bind (run row5674Orientation.signs 8 0xb194b941b921b43021303210b3963296)) = box5674_6_gram116_run32 := by decide +kernel

private theorem box5674_6_gram116_run : box5674_6_gram115_left.bind (run row5674Orientation.signs 40 0xb194b941b921b43021303210b3963296b194b094b2939173b162b93243914091926190319321b430213032103296b29371939173b0624391409190319321213032103296b29371939173932121303210) = box5674_6_gram116_run32 :=
  run_from_eq row5674Orientation.signs 8 32 0xb194b941b921b43021303210b3963296b194b094b2939173b162b93243914091926190319321b430213032103296b29371939173b0624391409190319321213032103296b29371939173932121303210 box5674_6_gram116_run0_eq (run_from_eq row5674Orientation.signs 8 24 0xb194b941b921b43021303210b3963296b194b094b2939173b162b93243914091926190319321b430213032103296b29371939173b06243914091903193212130 box5674_6_gram116_run8_eq (run_from_eq row5674Orientation.signs 8 16 0xb194b941b921b43021303210b3963296b194b094b2939173b162b93243914091926190319321b430213032103296b293 box5674_6_gram116_run16_eq (run_from_eq row5674Orientation.signs 8 8 0xb194b941b921b43021303210b3963296b194b094b2939173b162b93243914091 box5674_6_gram116_run24_eq (box5674_6_gram116_run32_eq))))

def box5674_6_gram116 : Tree 12 := .close 40 0xb194b941b921b43021303210b3963296b194b094b2939173b162b93243914091926190319321b430213032103296b29371939173b0624391409190319321213032103296b29371939173932121303210
private theorem box5674_6_gram116_checked : box5674_6_gram116.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram115_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram116_run (by decide +kernel)

private def box5674_6_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram115_right.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba32926175902130321095baa29595b3a2b3ba9390625062b9329032603292619021213053a7a3973296b2937293))).map Grid.toRows)
private def box5674_6_gram117_run0 : Option (Grid 12) := box5674_6_gram117_run0Rows.map Grid.ofRows
private theorem box5674_6_gram117_run0_eq : (box5674_6_gram115_right.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba32926175902130321095baa29595b3a2b3ba9390625062b9329032603292619021213053a7a3973296b2937293)) = box5674_6_gram117_run0 := by decide +kernel

private def box5674_6_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram117_run0.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba32926175902130321095baa29595b3a2b3ba9390625062b93290326032))).map Grid.toRows)
private def box5674_6_gram117_run8 : Option (Grid 12) := box5674_6_gram117_run8Rows.map Grid.ofRows
private theorem box5674_6_gram117_run8_eq : (box5674_6_gram117_run0.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba32926175902130321095baa29595b3a2b3ba9390625062b93290326032)) = box5674_6_gram117_run8 := by decide +kernel

private def box5674_6_gram117_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram117_run8.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba32926175902130321095baa295))).map Grid.toRows)
private def box5674_6_gram117_run16 : Option (Grid 12) := box5674_6_gram117_run16Rows.map Grid.ofRows
private theorem box5674_6_gram117_run16_eq : (box5674_6_gram117_run8.bind (run row5674Orientation.signs 8 0x72a5a295a2b3ba32926175902130321095baa295)) = box5674_6_gram117_run16 := by decide +kernel

private def box5674_6_gram117_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram117_run16.bind (run row5674Orientation.signs 2 0x72a5a295))).map Grid.toRows)
private def box5674_6_gram117_run24 : Option (Grid 12) := box5674_6_gram117_run24Rows.map Grid.ofRows
private theorem box5674_6_gram117_run24_eq : (box5674_6_gram117_run16.bind (run row5674Orientation.signs 2 0x72a5a295)) = box5674_6_gram117_run24 := by decide +kernel

private theorem box5674_6_gram117_run : box5674_6_gram115_right.bind (run row5674Orientation.signs 26 0x72a5a295a2b3ba32926175902130321095baa29595b3a2b3ba9390625062b9329032603292619021213053a7a3973296b2937293) = box5674_6_gram117_run24 :=
  run_from_eq row5674Orientation.signs 8 18 0x72a5a295a2b3ba32926175902130321095baa29595b3a2b3ba9390625062b9329032603292619021213053a7a3973296b2937293 box5674_6_gram117_run0_eq (run_from_eq row5674Orientation.signs 8 10 0x72a5a295a2b3ba32926175902130321095baa29595b3a2b3ba9390625062b93290326032 box5674_6_gram117_run8_eq (run_from_eq row5674Orientation.signs 8 2 0x72a5a295a2b3ba32926175902130321095baa295 box5674_6_gram117_run16_eq (box5674_6_gram117_run24_eq)))

def box5674_6_gram117 : Tree 12 := .close 26 0x72a5a295a2b3ba32926175902130321095baa29595b3a2b3ba9390625062b9329032603292619021213053a7a3973296b2937293
private theorem box5674_6_gram117_checked : box5674_6_gram117.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram115_right = true :=
  Tree.checkToFrom_close_eq box5674_6_gram117_run (by decide +kernel)

def box5674_6_gram115 : Tree 12 := .split 64 0x329671b3b16291629321213032103296b2939362916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210 3 9 (-98509921707533) box5674_6_gram116 box5674_6_gram117
private theorem box5674_6_gram115_checked : box5674_6_gram115.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram114_left = true :=
  Tree.checkToFrom_split_eq box5674_6_gram115_run box5674_6_gram115_left_eq box5674_6_gram115_right_eq box5674_6_gram116_checked box5674_6_gram117_checked

private def box5674_6_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram114_right.bind (run row5674Orientation.signs 8 0x329693212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296932121303210329691629321213032103296932121303210))).map Grid.toRows)
private def box5674_6_gram118_run0 : Option (Grid 12) := box5674_6_gram118_run0Rows.map Grid.ofRows
private theorem box5674_6_gram118_run0_eq : (box5674_6_gram114_right.bind (run row5674Orientation.signs 8 0x329693212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296932121303210329691629321213032103296932121303210)) = box5674_6_gram118_run0 := by decide +kernel

private def box5674_6_gram118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram118_run0.bind (run row5674Orientation.signs 8 0x3296932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969321213032103296))).map Grid.toRows)
private def box5674_6_gram118_run8 : Option (Grid 12) := box5674_6_gram118_run8Rows.map Grid.ofRows
private theorem box5674_6_gram118_run8_eq : (box5674_6_gram118_run0.bind (run row5674Orientation.signs 8 0x3296932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969321213032103296)) = box5674_6_gram118_run8 := by decide +kernel

private def box5674_6_gram118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram118_run8.bind (run row5674Orientation.signs 8 0x32969321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162))).map Grid.toRows)
private def box5674_6_gram118_run16 : Option (Grid 12) := box5674_6_gram118_run16Rows.map Grid.ofRows
private theorem box5674_6_gram118_run16_eq : (box5674_6_gram118_run8.bind (run row5674Orientation.signs 8 0x32969321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162)) = box5674_6_gram118_run16 := by decide +kernel

private def box5674_6_gram118_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram118_run16.bind (run row5674Orientation.signs 8 0x329693212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130))).map Grid.toRows)
private def box5674_6_gram118_run24 : Option (Grid 12) := box5674_6_gram118_run24Rows.map Grid.ofRows
private theorem box5674_6_gram118_run24_eq : (box5674_6_gram118_run16.bind (run row5674Orientation.signs 8 0x329693212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130)) = box5674_6_gram118_run24 := by decide +kernel

private def box5674_6_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram118_run24.bind (run row5674Orientation.signs 8 0x3296932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296))).map Grid.toRows)
private def box5674_6_gram118_run32 : Option (Grid 12) := box5674_6_gram118_run32Rows.map Grid.ofRows
private theorem box5674_6_gram118_run32_eq : (box5674_6_gram118_run24.bind (run row5674Orientation.signs 8 0x3296932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296)) = box5674_6_gram118_run32 := by decide +kernel

private def box5674_6_gram118_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram118_run32.bind (run row5674Orientation.signs 8 0x32969321213032103296916293212130321032969162932121303210329691629321))).map Grid.toRows)
private def box5674_6_gram118_run40 : Option (Grid 12) := box5674_6_gram118_run40Rows.map Grid.ofRows
private theorem box5674_6_gram118_run40_eq : (box5674_6_gram118_run32.bind (run row5674Orientation.signs 8 0x32969321213032103296916293212130321032969162932121303210329691629321)) = box5674_6_gram118_run40 := by decide +kernel

private def box5674_6_gram118_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram118_run40.bind (run row5674Orientation.signs 8 0x329693212130321032969162932121303210))).map Grid.toRows)
private def box5674_6_gram118_run48 : Option (Grid 12) := box5674_6_gram118_run48Rows.map Grid.ofRows
private theorem box5674_6_gram118_run48_eq : (box5674_6_gram118_run40.bind (run row5674Orientation.signs 8 0x329693212130321032969162932121303210)) = box5674_6_gram118_run48 := by decide +kernel

private def box5674_6_gram118_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram118_run48.bind (run row5674Orientation.signs 1 0x3296))).map Grid.toRows)
private def box5674_6_gram118_run56 : Option (Grid 12) := box5674_6_gram118_run56Rows.map Grid.ofRows
private theorem box5674_6_gram118_run56_eq : (box5674_6_gram118_run48.bind (run row5674Orientation.signs 1 0x3296)) = box5674_6_gram118_run56 := by decide +kernel

private theorem box5674_6_gram118_run : box5674_6_gram114_right.bind (run row5674Orientation.signs 57 0x329693212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296932121303210329691629321213032103296932121303210) = box5674_6_gram118_run56 :=
  run_from_eq row5674Orientation.signs 8 49 0x329693212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296932121303210329691629321213032103296932121303210 box5674_6_gram118_run0_eq (run_from_eq row5674Orientation.signs 8 41 0x3296932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969321213032103296 box5674_6_gram118_run8_eq (run_from_eq row5674Orientation.signs 8 33 0x32969321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162 box5674_6_gram118_run16_eq (run_from_eq row5674Orientation.signs 8 25 0x329693212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130 box5674_6_gram118_run24_eq (run_from_eq row5674Orientation.signs 8 17 0x3296932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296 box5674_6_gram118_run32_eq (run_from_eq row5674Orientation.signs 8 9 0x32969321213032103296916293212130321032969162932121303210329691629321 box5674_6_gram118_run40_eq (run_from_eq row5674Orientation.signs 8 1 0x329693212130321032969162932121303210 box5674_6_gram118_run48_eq (box5674_6_gram118_run56_eq)))))))

private def box5674_6_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram118_run56 0 0 3 9 (-98509921707533) false).map Grid.toRows)
private def box5674_6_gram118_left : Option (Grid 12) := box5674_6_gram118_leftRows.map Grid.ofRows
private theorem box5674_6_gram118_left_eq : splitChild? row5674Orientation.signs box5674_6_gram118_run56 0 0 3 9 (-98509921707533) false = box5674_6_gram118_left := by decide +kernel

private def box5674_6_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram118_run56 0 0 3 9 (-98509921707533) true).map Grid.toRows)
private def box5674_6_gram118_right : Option (Grid 12) := box5674_6_gram118_rightRows.map Grid.ofRows
private theorem box5674_6_gram118_right_eq : splitChild? row5674Orientation.signs box5674_6_gram118_run56 0 0 3 9 (-98509921707533) true = box5674_6_gram118_right := by decide +kernel

private def box5674_6_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram118_left.bind (run row5674Orientation.signs 8 0x321021b63296b18481747193749074b8b796b49676936492b932429140919031932142902130421032103296b293917340919031932121309173))).map Grid.toRows)
private def box5674_6_gram119_run0 : Option (Grid 12) := box5674_6_gram119_run0Rows.map Grid.ofRows
private theorem box5674_6_gram119_run0_eq : (box5674_6_gram118_left.bind (run row5674Orientation.signs 8 0x321021b63296b18481747193749074b8b796b49676936492b932429140919031932142902130421032103296b293917340919031932121309173)) = box5674_6_gram119_run0 := by decide +kernel

private def box5674_6_gram119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram119_run0.bind (run row5674Orientation.signs 8 0x321021b63296b18481747193749074b8b796b49676936492b93242914091903193214290213042103210))).map Grid.toRows)
private def box5674_6_gram119_run8 : Option (Grid 12) := box5674_6_gram119_run8Rows.map Grid.ofRows
private theorem box5674_6_gram119_run8_eq : (box5674_6_gram119_run0.bind (run row5674Orientation.signs 8 0x321021b63296b18481747193749074b8b796b49676936492b93242914091903193214290213042103210)) = box5674_6_gram119_run8 := by decide +kernel

private def box5674_6_gram119_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram119_run8.bind (run row5674Orientation.signs 8 0x321021b63296b18481747193749074b8b796b49676936492b932))).map Grid.toRows)
private def box5674_6_gram119_run16 : Option (Grid 12) := box5674_6_gram119_run16Rows.map Grid.ofRows
private theorem box5674_6_gram119_run16_eq : (box5674_6_gram119_run8.bind (run row5674Orientation.signs 8 0x321021b63296b18481747193749074b8b796b49676936492b932)) = box5674_6_gram119_run16 := by decide +kernel

private def box5674_6_gram119_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram119_run16.bind (run row5674Orientation.signs 5 0x321021b63296b1848174))).map Grid.toRows)
private def box5674_6_gram119_run24 : Option (Grid 12) := box5674_6_gram119_run24Rows.map Grid.ofRows
private theorem box5674_6_gram119_run24_eq : (box5674_6_gram119_run16.bind (run row5674Orientation.signs 5 0x321021b63296b1848174)) = box5674_6_gram119_run24 := by decide +kernel

private theorem box5674_6_gram119_run : box5674_6_gram118_left.bind (run row5674Orientation.signs 29 0x321021b63296b18481747193749074b8b796b49676936492b932429140919031932142902130421032103296b293917340919031932121309173) = box5674_6_gram119_run24 :=
  run_from_eq row5674Orientation.signs 8 21 0x321021b63296b18481747193749074b8b796b49676936492b932429140919031932142902130421032103296b293917340919031932121309173 box5674_6_gram119_run0_eq (run_from_eq row5674Orientation.signs 8 13 0x321021b63296b18481747193749074b8b796b49676936492b93242914091903193214290213042103210 box5674_6_gram119_run8_eq (run_from_eq row5674Orientation.signs 8 5 0x321021b63296b18481747193749074b8b796b49676936492b932 box5674_6_gram119_run16_eq (box5674_6_gram119_run24_eq)))

def box5674_6_gram119 : Tree 12 := .close 29 0x321021b63296b18481747193749074b8b796b49676936492b932429140919031932142902130421032103296b293917340919031932121309173
private theorem box5674_6_gram119_checked : box5674_6_gram119.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram118_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram119_run (by decide +kernel)

private def box5674_6_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram118_right.bind (run row5674Orientation.signs 8 0x65b06520509795b650b67593906353929362b062b93260329261652153b021306520532051203210509795b6b29392639063619293629162b0625062b93260329261213032103296b2939173926371929362b93221303210))).map Grid.toRows)
private def box5674_6_gram120_run0 : Option (Grid 12) := box5674_6_gram120_run0Rows.map Grid.ofRows
private theorem box5674_6_gram120_run0_eq : (box5674_6_gram118_right.bind (run row5674Orientation.signs 8 0x65b06520509795b650b67593906353929362b062b93260329261652153b021306520532051203210509795b6b29392639063619293629162b0625062b93260329261213032103296b2939173926371929362b93221303210)) = box5674_6_gram120_run0 := by decide +kernel

private def box5674_6_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram120_run0.bind (run row5674Orientation.signs 8 0x65b06520509795b650b67593906353929362b062b93260329261652153b021306520532051203210509795b6b29392639063619293629162b0625062b93260329261213032103296))).map Grid.toRows)
private def box5674_6_gram120_run8 : Option (Grid 12) := box5674_6_gram120_run8Rows.map Grid.ofRows
private theorem box5674_6_gram120_run8_eq : (box5674_6_gram120_run0.bind (run row5674Orientation.signs 8 0x65b06520509795b650b67593906353929362b062b93260329261652153b021306520532051203210509795b6b29392639063619293629162b0625062b93260329261213032103296)) = box5674_6_gram120_run8 := by decide +kernel

private def box5674_6_gram120_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram120_run8.bind (run row5674Orientation.signs 8 0x65b06520509795b650b67593906353929362b062b93260329261652153b021306520532051203210509795b6b29392639063619293629162))).map Grid.toRows)
private def box5674_6_gram120_run16 : Option (Grid 12) := box5674_6_gram120_run16Rows.map Grid.ofRows
private theorem box5674_6_gram120_run16_eq : (box5674_6_gram120_run8.bind (run row5674Orientation.signs 8 0x65b06520509795b650b67593906353929362b062b93260329261652153b021306520532051203210509795b6b29392639063619293629162)) = box5674_6_gram120_run16 := by decide +kernel

private def box5674_6_gram120_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram120_run16.bind (run row5674Orientation.signs 8 0x65b06520509795b650b67593906353929362b062b93260329261652153b021306520532051203210))).map Grid.toRows)
private def box5674_6_gram120_run24 : Option (Grid 12) := box5674_6_gram120_run24Rows.map Grid.ofRows
private theorem box5674_6_gram120_run24_eq : (box5674_6_gram120_run16.bind (run row5674Orientation.signs 8 0x65b06520509795b650b67593906353929362b062b93260329261652153b021306520532051203210)) = box5674_6_gram120_run24 := by decide +kernel

private def box5674_6_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram120_run24.bind (run row5674Orientation.signs 8 0x65b06520509795b650b67593906353929362b062b9326032))).map Grid.toRows)
private def box5674_6_gram120_run32 : Option (Grid 12) := box5674_6_gram120_run32Rows.map Grid.ofRows
private theorem box5674_6_gram120_run32_eq : (box5674_6_gram120_run24.bind (run row5674Orientation.signs 8 0x65b06520509795b650b67593906353929362b062b9326032)) = box5674_6_gram120_run32 := by decide +kernel

private def box5674_6_gram120_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram120_run32.bind (run row5674Orientation.signs 4 0x65b06520509795b6))).map Grid.toRows)
private def box5674_6_gram120_run40 : Option (Grid 12) := box5674_6_gram120_run40Rows.map Grid.ofRows
private theorem box5674_6_gram120_run40_eq : (box5674_6_gram120_run32.bind (run row5674Orientation.signs 4 0x65b06520509795b6)) = box5674_6_gram120_run40 := by decide +kernel

private theorem box5674_6_gram120_run : box5674_6_gram118_right.bind (run row5674Orientation.signs 44 0x65b06520509795b650b67593906353929362b062b93260329261652153b021306520532051203210509795b6b29392639063619293629162b0625062b93260329261213032103296b2939173926371929362b93221303210) = box5674_6_gram120_run40 :=
  run_from_eq row5674Orientation.signs 8 36 0x65b06520509795b650b67593906353929362b062b93260329261652153b021306520532051203210509795b6b29392639063619293629162b0625062b93260329261213032103296b2939173926371929362b93221303210 box5674_6_gram120_run0_eq (run_from_eq row5674Orientation.signs 8 28 0x65b06520509795b650b67593906353929362b062b93260329261652153b021306520532051203210509795b6b29392639063619293629162b0625062b93260329261213032103296 box5674_6_gram120_run8_eq (run_from_eq row5674Orientation.signs 8 20 0x65b06520509795b650b67593906353929362b062b93260329261652153b021306520532051203210509795b6b29392639063619293629162 box5674_6_gram120_run16_eq (run_from_eq row5674Orientation.signs 8 12 0x65b06520509795b650b67593906353929362b062b93260329261652153b021306520532051203210 box5674_6_gram120_run24_eq (run_from_eq row5674Orientation.signs 8 4 0x65b06520509795b650b67593906353929362b062b9326032 box5674_6_gram120_run32_eq (box5674_6_gram120_run40_eq)))))

def box5674_6_gram120 : Tree 12 := .close 44 0x65b06520509795b650b67593906353929362b062b93260329261652153b021306520532051203210509795b6b29392639063619293629162b0625062b93260329261213032103296b2939173926371929362b93221303210
private theorem box5674_6_gram120_checked : box5674_6_gram120.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram118_right = true :=
  Tree.checkToFrom_close_eq box5674_6_gram120_run (by decide +kernel)

def box5674_6_gram118 : Tree 12 := .split 57 0x329693212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296932121303210329691629321213032103296932121303210 3 9 (-98509921707533) box5674_6_gram119 box5674_6_gram120
private theorem box5674_6_gram118_checked : box5674_6_gram118.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram114_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram118_run box5674_6_gram118_left_eq box5674_6_gram118_right_eq box5674_6_gram119_checked box5674_6_gram120_checked

def box5674_6_gram114 : Tree 12 := .split 9 0x213032969321213032969321916221308194 7 9 (-66641564686245) box5674_6_gram115 box5674_6_gram118
theorem box5674_6_gram114_checked : box5674_6_gram114.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram66_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram114_run box5674_6_gram114_left_eq box5674_6_gram114_right_eq box5674_6_gram115_checked box5674_6_gram118_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
