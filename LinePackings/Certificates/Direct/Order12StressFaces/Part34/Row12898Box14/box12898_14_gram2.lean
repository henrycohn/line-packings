module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box14.Bounds

/-! # Gram checks for row 12898 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12898_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram1_left.bind (run row12898Orientation.signs 3 0x97b870838173))).map Grid.toRows)
private def box12898_14_gram2_run0 : Option (Grid 12) := box12898_14_gram2_run0Rows.map Grid.ofRows
private theorem box12898_14_gram2_run0_eq : (box12898_14_gram1_left.bind (run row12898Orientation.signs 3 0x97b870838173)) = box12898_14_gram2_run0 := by decide +kernel

private theorem box12898_14_gram2_run : box12898_14_gram1_left.bind (run row12898Orientation.signs 3 0x97b870838173) = box12898_14_gram2_run0 :=
  box12898_14_gram2_run0_eq

private def box12898_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram2_run0 0 0 6 7 (73916127129659) false).map Grid.toRows)
private def box12898_14_gram2_left : Option (Grid 12) := box12898_14_gram2_leftRows.map Grid.ofRows
private theorem box12898_14_gram2_left_eq : splitChild? row12898Orientation.signs box12898_14_gram2_run0 0 0 6 7 (73916127129659) false = box12898_14_gram2_left := by decide +kernel

private def box12898_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram2_run0 0 0 6 7 (73916127129659) true).map Grid.toRows)
private def box12898_14_gram2_right : Option (Grid 12) := box12898_14_gram2_rightRows.map Grid.ofRows
private theorem box12898_14_gram2_right_eq : splitChild? row12898Orientation.signs box12898_14_gram2_run0 0 0 6 7 (73916127129659) true = box12898_14_gram2_right := by decide +kernel

private theorem box12898_14_gram3_run : box12898_14_gram2_left.bind (run row12898Orientation.signs 0 0x0) = box12898_14_gram2_left :=
  run_from_zero row12898Orientation.signs 0 box12898_14_gram2_left

private def box12898_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram2_left 0 0 7 8 (74983650737726) false).map Grid.toRows)
private def box12898_14_gram3_left : Option (Grid 12) := box12898_14_gram3_leftRows.map Grid.ofRows
private theorem box12898_14_gram3_left_eq : splitChild? row12898Orientation.signs box12898_14_gram2_left 0 0 7 8 (74983650737726) false = box12898_14_gram3_left := by decide +kernel

private def box12898_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram2_left 0 0 7 8 (74983650737726) true).map Grid.toRows)
private def box12898_14_gram3_right : Option (Grid 12) := box12898_14_gram3_rightRows.map Grid.ofRows
private theorem box12898_14_gram3_right_eq : splitChild? row12898Orientation.signs box12898_14_gram2_left 0 0 7 8 (74983650737726) true = box12898_14_gram3_right := by decide +kernel

private def box12898_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram3_left.bind (run row12898Orientation.signs 7 0xa18787a1a87171a881a7a1878173))).map Grid.toRows)
private def box12898_14_gram4_run0 : Option (Grid 12) := box12898_14_gram4_run0Rows.map Grid.ofRows
private theorem box12898_14_gram4_run0_eq : (box12898_14_gram3_left.bind (run row12898Orientation.signs 7 0xa18787a1a87171a881a7a1878173)) = box12898_14_gram4_run0 := by decide +kernel

private theorem box12898_14_gram4_run : box12898_14_gram3_left.bind (run row12898Orientation.signs 7 0xa18787a1a87171a881a7a1878173) = box12898_14_gram4_run0 :=
  box12898_14_gram4_run0_eq

def box12898_14_gram4 : Tree 12 := .close 7 0xa18787a1a87171a881a7a1878173
private theorem box12898_14_gram4_checked : box12898_14_gram4.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box12898_14_gram4_run (by decide +kernel)

private theorem box12898_14_gram5_run : box12898_14_gram3_right.bind (run row12898Orientation.signs 0 0x0) = box12898_14_gram3_right :=
  run_from_zero row12898Orientation.signs 0 box12898_14_gram3_right

private def box12898_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram3_right 0 0 6 7 (51347244694184) false).map Grid.toRows)
private def box12898_14_gram5_left : Option (Grid 12) := box12898_14_gram5_leftRows.map Grid.ofRows
private theorem box12898_14_gram5_left_eq : splitChild? row12898Orientation.signs box12898_14_gram3_right 0 0 6 7 (51347244694184) false = box12898_14_gram5_left := by decide +kernel

private def box12898_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram3_right 0 0 6 7 (51347244694184) true).map Grid.toRows)
private def box12898_14_gram5_right : Option (Grid 12) := box12898_14_gram5_rightRows.map Grid.ofRows
private theorem box12898_14_gram5_right_eq : splitChild? row12898Orientation.signs box12898_14_gram3_right 0 0 6 7 (51347244694184) true = box12898_14_gram5_right := by decide +kernel

private theorem box12898_14_gram6_run : box12898_14_gram5_left.bind (run row12898Orientation.signs 0 0x0) = box12898_14_gram5_left :=
  run_from_zero row12898Orientation.signs 0 box12898_14_gram5_left

private def box12898_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram5_left 0 0 7 8 (96116716691252) false).map Grid.toRows)
private def box12898_14_gram6_left : Option (Grid 12) := box12898_14_gram6_leftRows.map Grid.ofRows
private theorem box12898_14_gram6_left_eq : splitChild? row12898Orientation.signs box12898_14_gram5_left 0 0 7 8 (96116716691252) false = box12898_14_gram6_left := by decide +kernel

private def box12898_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram5_left 0 0 7 8 (96116716691252) true).map Grid.toRows)
private def box12898_14_gram6_right : Option (Grid 12) := box12898_14_gram6_rightRows.map Grid.ofRows
private theorem box12898_14_gram6_right_eq : splitChild? row12898Orientation.signs box12898_14_gram5_left 0 0 7 8 (96116716691252) true = box12898_14_gram6_right := by decide +kernel

private def box12898_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram6_left.bind (run row12898Orientation.signs 2 0xb673b387))).map Grid.toRows)
private def box12898_14_gram7_run0 : Option (Grid 12) := box12898_14_gram7_run0Rows.map Grid.ofRows
private theorem box12898_14_gram7_run0_eq : (box12898_14_gram6_left.bind (run row12898Orientation.signs 2 0xb673b387)) = box12898_14_gram7_run0 := by decide +kernel

private theorem box12898_14_gram7_run : box12898_14_gram6_left.bind (run row12898Orientation.signs 2 0xb673b387) = box12898_14_gram7_run0 :=
  box12898_14_gram7_run0_eq

private def box12898_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram7_run0 0 0 6 7 (40062803476447) false).map Grid.toRows)
private def box12898_14_gram7_left : Option (Grid 12) := box12898_14_gram7_leftRows.map Grid.ofRows
private theorem box12898_14_gram7_left_eq : splitChild? row12898Orientation.signs box12898_14_gram7_run0 0 0 6 7 (40062803476447) false = box12898_14_gram7_left := by decide +kernel

private def box12898_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram7_run0 0 0 6 7 (40062803476447) true).map Grid.toRows)
private def box12898_14_gram7_right : Option (Grid 12) := box12898_14_gram7_rightRows.map Grid.ofRows
private theorem box12898_14_gram7_right_eq : splitChild? row12898Orientation.signs box12898_14_gram7_run0 0 0 6 7 (40062803476447) true = box12898_14_gram7_right := by decide +kernel

private def box12898_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram7_left.bind (run row12898Orientation.signs 18 0x6394936464a3649343ba64a9a3b8ba87b387a8968796ba76a976937663b8b68797a69786))).map Grid.toRows)
private def box12898_14_gram8_run0 : Option (Grid 12) := box12898_14_gram8_run0Rows.map Grid.ofRows
private theorem box12898_14_gram8_run0_eq : (box12898_14_gram7_left.bind (run row12898Orientation.signs 18 0x6394936464a3649343ba64a9a3b8ba87b387a8968796ba76a976937663b8b68797a69786)) = box12898_14_gram8_run0 := by decide +kernel

private theorem box12898_14_gram8_run : box12898_14_gram7_left.bind (run row12898Orientation.signs 18 0x6394936464a3649343ba64a9a3b8ba87b387a8968796ba76a976937663b8b68797a69786) = box12898_14_gram8_run0 :=
  box12898_14_gram8_run0_eq

def box12898_14_gram8 : Tree 12 := .close 18 0x6394936464a3649343ba64a9a3b8ba87b387a8968796ba76a976937663b8b68797a69786
private theorem box12898_14_gram8_checked : box12898_14_gram8.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box12898_14_gram8_run (by decide +kernel)

private def box12898_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram7_right.bind (run row12898Orientation.signs 2 0x97a69786))).map Grid.toRows)
private def box12898_14_gram9_run0 : Option (Grid 12) := box12898_14_gram9_run0Rows.map Grid.ofRows
private theorem box12898_14_gram9_run0_eq : (box12898_14_gram7_right.bind (run row12898Orientation.signs 2 0x97a69786)) = box12898_14_gram9_run0 := by decide +kernel

private theorem box12898_14_gram9_run : box12898_14_gram7_right.bind (run row12898Orientation.signs 2 0x97a69786) = box12898_14_gram9_run0 :=
  box12898_14_gram9_run0_eq

def box12898_14_gram9 : Tree 12 := .close 2 0x97a69786
private theorem box12898_14_gram9_checked : box12898_14_gram9.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box12898_14_gram9_run (by decide +kernel)

def box12898_14_gram7 : Tree 12 := .split 2 0xb673b387 6 7 (40062803476447) box12898_14_gram8 box12898_14_gram9
private theorem box12898_14_gram7_checked : box12898_14_gram7.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box12898_14_gram7_run box12898_14_gram7_left_eq box12898_14_gram7_right_eq box12898_14_gram8_checked box12898_14_gram9_checked

private def box12898_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram6_right.bind (run row12898Orientation.signs 8 0xa942a263a37663b8b687b673b3876387))).map Grid.toRows)
private def box12898_14_gram10_run0 : Option (Grid 12) := box12898_14_gram10_run0Rows.map Grid.ofRows
private theorem box12898_14_gram10_run0_eq : (box12898_14_gram6_right.bind (run row12898Orientation.signs 8 0xa942a263a37663b8b687b673b3876387)) = box12898_14_gram10_run0 := by decide +kernel

private theorem box12898_14_gram10_run : box12898_14_gram6_right.bind (run row12898Orientation.signs 8 0xa942a263a37663b8b687b673b3876387) = box12898_14_gram10_run0 :=
  box12898_14_gram10_run0_eq

private def box12898_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram10_run0 0 0 6 7 (40062803476447) false).map Grid.toRows)
private def box12898_14_gram10_left : Option (Grid 12) := box12898_14_gram10_leftRows.map Grid.ofRows
private theorem box12898_14_gram10_left_eq : splitChild? row12898Orientation.signs box12898_14_gram10_run0 0 0 6 7 (40062803476447) false = box12898_14_gram10_left := by decide +kernel

private def box12898_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram10_run0 0 0 6 7 (40062803476447) true).map Grid.toRows)
private def box12898_14_gram10_right : Option (Grid 12) := box12898_14_gram10_rightRows.map Grid.ofRows
private theorem box12898_14_gram10_right_eq : splitChild? row12898Orientation.signs box12898_14_gram10_run0 0 0 6 7 (40062803476447) true = box12898_14_gram10_right := by decide +kernel

private def box12898_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram10_left.bind (run row12898Orientation.signs 23 0x987697a47694748384967496a96464a3649363b8649843b784967496a376937664a3b67363b8b68797a69786a376))).map Grid.toRows)
private def box12898_14_gram11_run0 : Option (Grid 12) := box12898_14_gram11_run0Rows.map Grid.ofRows
private theorem box12898_14_gram11_run0_eq : (box12898_14_gram10_left.bind (run row12898Orientation.signs 23 0x987697a47694748384967496a96464a3649363b8649843b784967496a376937664a3b67363b8b68797a69786a376)) = box12898_14_gram11_run0 := by decide +kernel

private theorem box12898_14_gram11_run : box12898_14_gram10_left.bind (run row12898Orientation.signs 23 0x987697a47694748384967496a96464a3649363b8649843b784967496a376937664a3b67363b8b68797a69786a376) = box12898_14_gram11_run0 :=
  box12898_14_gram11_run0_eq

def box12898_14_gram11 : Tree 12 := .close 23 0x987697a47694748384967496a96464a3649363b8649843b784967496a376937664a3b67363b8b68797a69786a376
private theorem box12898_14_gram11_checked : box12898_14_gram11.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box12898_14_gram11_run (by decide +kernel)

private def box12898_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram10_right.bind (run row12898Orientation.signs 32 0xb0959075b07375637063506353627062506265326032903160316130321075b953b972b963b853b7659761972197b987b687b387608787969376927691769076b29572956194726370639172603232606130213075b963b864a7b987b687b387608797a687967496a97664a37263706390626032326063b8608797a69786a376b673))).map Grid.toRows)
private def box12898_14_gram12_run0 : Option (Grid 12) := box12898_14_gram12_run0Rows.map Grid.ofRows
private theorem box12898_14_gram12_run0_eq : (box12898_14_gram10_right.bind (run row12898Orientation.signs 32 0xb0959075b07375637063506353627062506265326032903160316130321075b953b972b963b853b7659761972197b987b687b387608787969376927691769076b29572956194726370639172603232606130213075b963b864a7b987b687b387608797a687967496a97664a37263706390626032326063b8608797a69786a376b673)) = box12898_14_gram12_run0 := by decide +kernel

private def box12898_14_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram12_run0.bind (run row12898Orientation.signs 32 0xb0959075b07375637063506353627062506265326032903160316130321075b953b972b963b853b7659761972197b987b687b387608787969376927691769076b295))).map Grid.toRows)
private def box12898_14_gram12_run32 : Option (Grid 12) := box12898_14_gram12_run32Rows.map Grid.ofRows
private theorem box12898_14_gram12_run32_eq : (box12898_14_gram12_run0.bind (run row12898Orientation.signs 32 0xb0959075b07375637063506353627062506265326032903160316130321075b953b972b963b853b7659761972197b987b687b387608787969376927691769076b295)) = box12898_14_gram12_run32 := by decide +kernel

private def box12898_14_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram12_run32.bind (run row12898Orientation.signs 1 0xb095))).map Grid.toRows)
private def box12898_14_gram12_run64 : Option (Grid 12) := box12898_14_gram12_run64Rows.map Grid.ofRows
private theorem box12898_14_gram12_run64_eq : (box12898_14_gram12_run32.bind (run row12898Orientation.signs 1 0xb095)) = box12898_14_gram12_run64 := by decide +kernel

private theorem box12898_14_gram12_run : box12898_14_gram10_right.bind (run row12898Orientation.signs 65 0xb0959075b07375637063506353627062506265326032903160316130321075b953b972b963b853b7659761972197b987b687b387608787969376927691769076b29572956194726370639172603232606130213075b963b864a7b987b687b387608797a687967496a97664a37263706390626032326063b8608797a69786a376b673) = box12898_14_gram12_run64 :=
  run_from_eq row12898Orientation.signs 32 33 0xb0959075b07375637063506353627062506265326032903160316130321075b953b972b963b853b7659761972197b987b687b387608787969376927691769076b29572956194726370639172603232606130213075b963b864a7b987b687b387608797a687967496a97664a37263706390626032326063b8608797a69786a376b673 box12898_14_gram12_run0_eq (run_from_eq row12898Orientation.signs 32 1 0xb0959075b07375637063506353627062506265326032903160316130321075b953b972b963b853b7659761972197b987b687b387608787969376927691769076b295 box12898_14_gram12_run32_eq (box12898_14_gram12_run64_eq))

def box12898_14_gram12 : Tree 12 := .close 65 0xb0959075b07375637063506353627062506265326032903160316130321075b953b972b963b853b7659761972197b987b687b387608787969376927691769076b29572956194726370639172603232606130213075b963b864a7b987b687b387608797a687967496a97664a37263706390626032326063b8608797a69786a376b673
private theorem box12898_14_gram12_checked : box12898_14_gram12.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box12898_14_gram12_run (by decide +kernel)

def box12898_14_gram10 : Tree 12 := .split 8 0xa942a263a37663b8b687b673b3876387 6 7 (40062803476447) box12898_14_gram11 box12898_14_gram12
private theorem box12898_14_gram10_checked : box12898_14_gram10.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box12898_14_gram10_run box12898_14_gram10_left_eq box12898_14_gram10_right_eq box12898_14_gram11_checked box12898_14_gram12_checked

def box12898_14_gram6 : Tree 12 := .split 0 0x0 7 8 (96116716691252) box12898_14_gram7 box12898_14_gram10
private theorem box12898_14_gram6_checked : box12898_14_gram6.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box12898_14_gram6_run box12898_14_gram6_left_eq box12898_14_gram6_right_eq box12898_14_gram7_checked box12898_14_gram10_checked

private theorem box12898_14_gram13_run : box12898_14_gram5_right.bind (run row12898Orientation.signs 0 0x0) = box12898_14_gram5_right :=
  run_from_zero row12898Orientation.signs 0 box12898_14_gram5_right

private def box12898_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram5_right 0 0 7 8 (96116716691252) false).map Grid.toRows)
private def box12898_14_gram13_left : Option (Grid 12) := box12898_14_gram13_leftRows.map Grid.ofRows
private theorem box12898_14_gram13_left_eq : splitChild? row12898Orientation.signs box12898_14_gram5_right 0 0 7 8 (96116716691252) false = box12898_14_gram13_left := by decide +kernel

private def box12898_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram5_right 0 0 7 8 (96116716691252) true).map Grid.toRows)
private def box12898_14_gram13_right : Option (Grid 12) := box12898_14_gram13_rightRows.map Grid.ofRows
private theorem box12898_14_gram13_right_eq : splitChild? row12898Orientation.signs box12898_14_gram5_right 0 0 7 8 (96116716691252) true = box12898_14_gram13_right := by decide +kernel

private def box12898_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram13_left.bind (run row12898Orientation.signs 8 0xa1878173a87171a881a7a187a8768173))).map Grid.toRows)
private def box12898_14_gram14_run0 : Option (Grid 12) := box12898_14_gram14_run0Rows.map Grid.ofRows
private theorem box12898_14_gram14_run0_eq : (box12898_14_gram13_left.bind (run row12898Orientation.signs 8 0xa1878173a87171a881a7a187a8768173)) = box12898_14_gram14_run0 := by decide +kernel

private theorem box12898_14_gram14_run : box12898_14_gram13_left.bind (run row12898Orientation.signs 8 0xa1878173a87171a881a7a187a8768173) = box12898_14_gram14_run0 :=
  box12898_14_gram14_run0_eq

def box12898_14_gram14 : Tree 12 := .close 8 0xa1878173a87171a881a7a187a8768173
private theorem box12898_14_gram14_checked : box12898_14_gram14.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box12898_14_gram14_run (by decide +kernel)

private def box12898_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram13_right.bind (run row12898Orientation.signs 1 0xb387))).map Grid.toRows)
private def box12898_14_gram15_run0 : Option (Grid 12) := box12898_14_gram15_run0Rows.map Grid.ofRows
private theorem box12898_14_gram15_run0_eq : (box12898_14_gram13_right.bind (run row12898Orientation.signs 1 0xb387)) = box12898_14_gram15_run0 := by decide +kernel

private theorem box12898_14_gram15_run : box12898_14_gram13_right.bind (run row12898Orientation.signs 1 0xb387) = box12898_14_gram15_run0 :=
  box12898_14_gram15_run0_eq

private def box12898_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram15_run0 0 0 6 7 (62631685911921) false).map Grid.toRows)
private def box12898_14_gram15_left : Option (Grid 12) := box12898_14_gram15_leftRows.map Grid.ofRows
private theorem box12898_14_gram15_left_eq : splitChild? row12898Orientation.signs box12898_14_gram15_run0 0 0 6 7 (62631685911921) false = box12898_14_gram15_left := by decide +kernel

private def box12898_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram15_run0 0 0 6 7 (62631685911921) true).map Grid.toRows)
private def box12898_14_gram15_right : Option (Grid 12) := box12898_14_gram15_rightRows.map Grid.ofRows
private theorem box12898_14_gram15_right_eq : splitChild? row12898Orientation.signs box12898_14_gram15_run0 0 0 6 7 (62631685911921) true = box12898_14_gram15_right := by decide +kernel

private def box12898_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram15_left.bind (run row12898Orientation.signs 6 0x93b79783b67393b7638797a6))).map Grid.toRows)
private def box12898_14_gram16_run0 : Option (Grid 12) := box12898_14_gram16_run0Rows.map Grid.ofRows
private theorem box12898_14_gram16_run0_eq : (box12898_14_gram15_left.bind (run row12898Orientation.signs 6 0x93b79783b67393b7638797a6)) = box12898_14_gram16_run0 := by decide +kernel

private theorem box12898_14_gram16_run : box12898_14_gram15_left.bind (run row12898Orientation.signs 6 0x93b79783b67393b7638797a6) = box12898_14_gram16_run0 :=
  box12898_14_gram16_run0_eq

private def box12898_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram16_run0 0 0 7 8 (106683249668015) false).map Grid.toRows)
private def box12898_14_gram16_left : Option (Grid 12) := box12898_14_gram16_leftRows.map Grid.ofRows
private theorem box12898_14_gram16_left_eq : splitChild? row12898Orientation.signs box12898_14_gram16_run0 0 0 7 8 (106683249668015) false = box12898_14_gram16_left := by decide +kernel

private def box12898_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram16_run0 0 0 7 8 (106683249668015) true).map Grid.toRows)
private def box12898_14_gram16_right : Option (Grid 12) := box12898_14_gram16_rightRows.map Grid.ofRows
private theorem box12898_14_gram16_right_eq : splitChild? row12898Orientation.signs box12898_14_gram16_run0 0 0 7 8 (106683249668015) true = box12898_14_gram16_right := by decide +kernel

private def box12898_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram16_left.bind (run row12898Orientation.signs 4 0x97a6a9869786a876))).map Grid.toRows)
private def box12898_14_gram17_run0 : Option (Grid 12) := box12898_14_gram17_run0Rows.map Grid.ofRows
private theorem box12898_14_gram17_run0_eq : (box12898_14_gram16_left.bind (run row12898Orientation.signs 4 0x97a6a9869786a876)) = box12898_14_gram17_run0 := by decide +kernel

private theorem box12898_14_gram17_run : box12898_14_gram16_left.bind (run row12898Orientation.signs 4 0x97a6a9869786a876) = box12898_14_gram17_run0 :=
  box12898_14_gram17_run0_eq

def box12898_14_gram17 : Tree 12 := .close 4 0x97a6a9869786a876
private theorem box12898_14_gram17_checked : box12898_14_gram17.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box12898_14_gram17_run (by decide +kernel)

private def box12898_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram16_right.bind (run row12898Orientation.signs 19 0x321021979276327672957263321075b92197b98797a6a9769276726363b8b687b38797869783))).map Grid.toRows)
private def box12898_14_gram18_run0 : Option (Grid 12) := box12898_14_gram18_run0Rows.map Grid.ofRows
private theorem box12898_14_gram18_run0_eq : (box12898_14_gram16_right.bind (run row12898Orientation.signs 19 0x321021979276327672957263321075b92197b98797a6a9769276726363b8b687b38797869783)) = box12898_14_gram18_run0 := by decide +kernel

private theorem box12898_14_gram18_run : box12898_14_gram16_right.bind (run row12898Orientation.signs 19 0x321021979276327672957263321075b92197b98797a6a9769276726363b8b687b38797869783) = box12898_14_gram18_run0 :=
  box12898_14_gram18_run0_eq

def box12898_14_gram18 : Tree 12 := .close 19 0x321021979276327672957263321075b92197b98797a6a9769276726363b8b687b38797869783
private theorem box12898_14_gram18_checked : box12898_14_gram18.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box12898_14_gram18_run (by decide +kernel)

def box12898_14_gram16 : Tree 12 := .split 6 0x93b79783b67393b7638797a6 7 8 (106683249668015) box12898_14_gram17 box12898_14_gram18
private theorem box12898_14_gram16_checked : box12898_14_gram16.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box12898_14_gram16_run box12898_14_gram16_left_eq box12898_14_gram16_right_eq box12898_14_gram17_checked box12898_14_gram18_checked

private def box12898_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram15_right.bind (run row12898Orientation.signs 3 0x93b797a6a376))).map Grid.toRows)
private def box12898_14_gram19_run0 : Option (Grid 12) := box12898_14_gram19_run0Rows.map Grid.ofRows
private theorem box12898_14_gram19_run0_eq : (box12898_14_gram15_right.bind (run row12898Orientation.signs 3 0x93b797a6a376)) = box12898_14_gram19_run0 := by decide +kernel

private theorem box12898_14_gram19_run : box12898_14_gram15_right.bind (run row12898Orientation.signs 3 0x93b797a6a376) = box12898_14_gram19_run0 :=
  box12898_14_gram19_run0_eq

private def box12898_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram19_run0 0 0 7 8 (106683249668015) false).map Grid.toRows)
private def box12898_14_gram19_left : Option (Grid 12) := box12898_14_gram19_leftRows.map Grid.ofRows
private theorem box12898_14_gram19_left_eq : splitChild? row12898Orientation.signs box12898_14_gram19_run0 0 0 7 8 (106683249668015) false = box12898_14_gram19_left := by decide +kernel

private def box12898_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram19_run0 0 0 7 8 (106683249668015) true).map Grid.toRows)
private def box12898_14_gram19_right : Option (Grid 12) := box12898_14_gram19_rightRows.map Grid.ofRows
private theorem box12898_14_gram19_right_eq : splitChild? row12898Orientation.signs box12898_14_gram19_run0 0 0 7 8 (106683249668015) true = box12898_14_gram19_right := by decide +kernel

private def box12898_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram19_left.bind (run row12898Orientation.signs 5 0x97a6a9869786a8769783))).map Grid.toRows)
private def box12898_14_gram20_run0 : Option (Grid 12) := box12898_14_gram20_run0Rows.map Grid.ofRows
private theorem box12898_14_gram20_run0_eq : (box12898_14_gram19_left.bind (run row12898Orientation.signs 5 0x97a6a9869786a8769783)) = box12898_14_gram20_run0 := by decide +kernel

private theorem box12898_14_gram20_run : box12898_14_gram19_left.bind (run row12898Orientation.signs 5 0x97a6a9869786a8769783) = box12898_14_gram20_run0 :=
  box12898_14_gram20_run0_eq

def box12898_14_gram20 : Tree 12 := .close 5 0x97a6a9869786a8769783
private theorem box12898_14_gram20_checked : box12898_14_gram20.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box12898_14_gram20_run (by decide +kernel)

private def box12898_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram19_right.bind (run row12898Orientation.signs 32 0x92319321213032102197938797a692767295a98372632130321075b921b9b987938797a69176b29561a3a983b183619893b7b9869786a3769376917681a397836183613063b8b68793b69386a37681a3b673b687b387a3876387))).map Grid.toRows)
private def box12898_14_gram21_run0 : Option (Grid 12) := box12898_14_gram21_run0Rows.map Grid.ofRows
private theorem box12898_14_gram21_run0_eq : (box12898_14_gram19_right.bind (run row12898Orientation.signs 32 0x92319321213032102197938797a692767295a98372632130321075b921b9b987938797a69176b29561a3a983b183619893b7b9869786a3769376917681a397836183613063b8b68793b69386a37681a3b673b687b387a3876387)) = box12898_14_gram21_run0 := by decide +kernel

private def box12898_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram21_run0.bind (run row12898Orientation.signs 13 0x92319321213032102197938797a692767295a983726321303210))).map Grid.toRows)
private def box12898_14_gram21_run32 : Option (Grid 12) := box12898_14_gram21_run32Rows.map Grid.ofRows
private theorem box12898_14_gram21_run32_eq : (box12898_14_gram21_run0.bind (run row12898Orientation.signs 13 0x92319321213032102197938797a692767295a983726321303210)) = box12898_14_gram21_run32 := by decide +kernel

private theorem box12898_14_gram21_run : box12898_14_gram19_right.bind (run row12898Orientation.signs 45 0x92319321213032102197938797a692767295a98372632130321075b921b9b987938797a69176b29561a3a983b183619893b7b9869786a3769376917681a397836183613063b8b68793b69386a37681a3b673b687b387a3876387) = box12898_14_gram21_run32 :=
  run_from_eq row12898Orientation.signs 32 13 0x92319321213032102197938797a692767295a98372632130321075b921b9b987938797a69176b29561a3a983b183619893b7b9869786a3769376917681a397836183613063b8b68793b69386a37681a3b673b687b387a3876387 box12898_14_gram21_run0_eq (box12898_14_gram21_run32_eq)

def box12898_14_gram21 : Tree 12 := .close 45 0x92319321213032102197938797a692767295a98372632130321075b921b9b987938797a69176b29561a3a983b183619893b7b9869786a3769376917681a397836183613063b8b68793b69386a37681a3b673b687b387a3876387
private theorem box12898_14_gram21_checked : box12898_14_gram21.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box12898_14_gram21_run (by decide +kernel)

def box12898_14_gram19 : Tree 12 := .split 3 0x93b797a6a376 7 8 (106683249668015) box12898_14_gram20 box12898_14_gram21
private theorem box12898_14_gram19_checked : box12898_14_gram19.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box12898_14_gram19_run box12898_14_gram19_left_eq box12898_14_gram19_right_eq box12898_14_gram20_checked box12898_14_gram21_checked

def box12898_14_gram15 : Tree 12 := .split 1 0xb387 6 7 (62631685911921) box12898_14_gram16 box12898_14_gram19
private theorem box12898_14_gram15_checked : box12898_14_gram15.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box12898_14_gram15_run box12898_14_gram15_left_eq box12898_14_gram15_right_eq box12898_14_gram16_checked box12898_14_gram19_checked

def box12898_14_gram13 : Tree 12 := .split 0 0x0 7 8 (96116716691252) box12898_14_gram14 box12898_14_gram15
private theorem box12898_14_gram13_checked : box12898_14_gram13.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box12898_14_gram13_run box12898_14_gram13_left_eq box12898_14_gram13_right_eq box12898_14_gram14_checked box12898_14_gram15_checked

def box12898_14_gram5 : Tree 12 := .split 0 0x0 6 7 (51347244694184) box12898_14_gram6 box12898_14_gram13
private theorem box12898_14_gram5_checked : box12898_14_gram5.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box12898_14_gram5_run box12898_14_gram5_left_eq box12898_14_gram5_right_eq box12898_14_gram6_checked box12898_14_gram13_checked

def box12898_14_gram3 : Tree 12 := .split 0 0x0 7 8 (74983650737726) box12898_14_gram4 box12898_14_gram5
private theorem box12898_14_gram3_checked : box12898_14_gram3.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box12898_14_gram3_run box12898_14_gram3_left_eq box12898_14_gram3_right_eq box12898_14_gram4_checked box12898_14_gram5_checked

private def box12898_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram2_right.bind (run row12898Orientation.signs 1 0x6173))).map Grid.toRows)
private def box12898_14_gram22_run0 : Option (Grid 12) := box12898_14_gram22_run0Rows.map Grid.ofRows
private theorem box12898_14_gram22_run0_eq : (box12898_14_gram2_right.bind (run row12898Orientation.signs 1 0x6173)) = box12898_14_gram22_run0 := by decide +kernel

private theorem box12898_14_gram22_run : box12898_14_gram2_right.bind (run row12898Orientation.signs 1 0x6173) = box12898_14_gram22_run0 :=
  box12898_14_gram22_run0_eq

private def box12898_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram22_run0 0 0 7 8 (74983650737726) false).map Grid.toRows)
private def box12898_14_gram22_left : Option (Grid 12) := box12898_14_gram22_leftRows.map Grid.ofRows
private theorem box12898_14_gram22_left_eq : splitChild? row12898Orientation.signs box12898_14_gram22_run0 0 0 7 8 (74983650737726) false = box12898_14_gram22_left := by decide +kernel

private def box12898_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram22_run0 0 0 7 8 (74983650737726) true).map Grid.toRows)
private def box12898_14_gram22_right : Option (Grid 12) := box12898_14_gram22_rightRows.map Grid.ofRows
private theorem box12898_14_gram22_right_eq : splitChild? row12898Orientation.signs box12898_14_gram22_run0 0 0 7 8 (74983650737726) true = box12898_14_gram22_right := by decide +kernel

private def box12898_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram22_left.bind (run row12898Orientation.signs 7 0xa18787a1a87171a881a7a1878173))).map Grid.toRows)
private def box12898_14_gram23_run0 : Option (Grid 12) := box12898_14_gram23_run0Rows.map Grid.ofRows
private theorem box12898_14_gram23_run0_eq : (box12898_14_gram22_left.bind (run row12898Orientation.signs 7 0xa18787a1a87171a881a7a1878173)) = box12898_14_gram23_run0 := by decide +kernel

private theorem box12898_14_gram23_run : box12898_14_gram22_left.bind (run row12898Orientation.signs 7 0xa18787a1a87171a881a7a1878173) = box12898_14_gram23_run0 :=
  box12898_14_gram23_run0_eq

def box12898_14_gram23 : Tree 12 := .close 7 0xa18787a1a87171a881a7a1878173
private theorem box12898_14_gram23_checked : box12898_14_gram23.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box12898_14_gram23_run (by decide +kernel)

private theorem box12898_14_gram24_run : box12898_14_gram22_right.bind (run row12898Orientation.signs 0 0x0) = box12898_14_gram22_right :=
  run_from_zero row12898Orientation.signs 0 box12898_14_gram22_right

private def box12898_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram22_right 0 0 6 7 (96485009565133) false).map Grid.toRows)
private def box12898_14_gram24_left : Option (Grid 12) := box12898_14_gram24_leftRows.map Grid.ofRows
private theorem box12898_14_gram24_left_eq : splitChild? row12898Orientation.signs box12898_14_gram22_right 0 0 6 7 (96485009565133) false = box12898_14_gram24_left := by decide +kernel

private def box12898_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram22_right 0 0 6 7 (96485009565133) true).map Grid.toRows)
private def box12898_14_gram24_right : Option (Grid 12) := box12898_14_gram24_rightRows.map Grid.ofRows
private theorem box12898_14_gram24_right_eq : splitChild? row12898Orientation.signs box12898_14_gram22_right 0 0 6 7 (96485009565133) true = box12898_14_gram24_right := by decide +kernel

private def box12898_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram24_left.bind (run row12898Orientation.signs 1 0xa376))).map Grid.toRows)
private def box12898_14_gram25_run0 : Option (Grid 12) := box12898_14_gram25_run0Rows.map Grid.ofRows
private theorem box12898_14_gram25_run0_eq : (box12898_14_gram24_left.bind (run row12898Orientation.signs 1 0xa376)) = box12898_14_gram25_run0 := by decide +kernel

private theorem box12898_14_gram25_run : box12898_14_gram24_left.bind (run row12898Orientation.signs 1 0xa376) = box12898_14_gram25_run0 :=
  box12898_14_gram25_run0_eq

private def box12898_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram25_run0 0 0 7 8 (96116716691252) false).map Grid.toRows)
private def box12898_14_gram25_left : Option (Grid 12) := box12898_14_gram25_leftRows.map Grid.ofRows
private theorem box12898_14_gram25_left_eq : splitChild? row12898Orientation.signs box12898_14_gram25_run0 0 0 7 8 (96116716691252) false = box12898_14_gram25_left := by decide +kernel

private def box12898_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram25_run0 0 0 7 8 (96116716691252) true).map Grid.toRows)
private def box12898_14_gram25_right : Option (Grid 12) := box12898_14_gram25_rightRows.map Grid.ofRows
private theorem box12898_14_gram25_right_eq : splitChild? row12898Orientation.signs box12898_14_gram25_run0 0 0 7 8 (96116716691252) true = box12898_14_gram25_right := by decide +kernel

private def box12898_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram25_left.bind (run row12898Orientation.signs 8 0xa871873171a881a7a18781a3a3878173))).map Grid.toRows)
private def box12898_14_gram26_run0 : Option (Grid 12) := box12898_14_gram26_run0Rows.map Grid.ofRows
private theorem box12898_14_gram26_run0_eq : (box12898_14_gram25_left.bind (run row12898Orientation.signs 8 0xa871873171a881a7a18781a3a3878173)) = box12898_14_gram26_run0 := by decide +kernel

private theorem box12898_14_gram26_run : box12898_14_gram25_left.bind (run row12898Orientation.signs 8 0xa871873171a881a7a18781a3a3878173) = box12898_14_gram26_run0 :=
  box12898_14_gram26_run0_eq

def box12898_14_gram26 : Tree 12 := .close 8 0xa871873171a881a7a18781a3a3878173
private theorem box12898_14_gram26_checked : box12898_14_gram26.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram25_left = true :=
  Tree.checkToFrom_close_eq box12898_14_gram26_run (by decide +kernel)

private theorem box12898_14_gram27_run : box12898_14_gram25_right.bind (run row12898Orientation.signs 0 0x0) = box12898_14_gram25_right :=
  run_from_zero row12898Orientation.signs 0 box12898_14_gram25_right

private def box12898_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram25_right 0 0 6 7 (85200568347396) false).map Grid.toRows)
private def box12898_14_gram27_left : Option (Grid 12) := box12898_14_gram27_leftRows.map Grid.ofRows
private theorem box12898_14_gram27_left_eq : splitChild? row12898Orientation.signs box12898_14_gram25_right 0 0 6 7 (85200568347396) false = box12898_14_gram27_left := by decide +kernel

private def box12898_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram25_right 0 0 6 7 (85200568347396) true).map Grid.toRows)
private def box12898_14_gram27_right : Option (Grid 12) := box12898_14_gram27_rightRows.map Grid.ofRows
private theorem box12898_14_gram27_right_eq : splitChild? row12898Orientation.signs box12898_14_gram25_right 0 0 6 7 (85200568347396) true = box12898_14_gram27_right := by decide +kernel

private def box12898_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram27_left.bind (run row12898Orientation.signs 2 0x81a3a376))).map Grid.toRows)
private def box12898_14_gram28_run0 : Option (Grid 12) := box12898_14_gram28_run0Rows.map Grid.ofRows
private theorem box12898_14_gram28_run0_eq : (box12898_14_gram27_left.bind (run row12898Orientation.signs 2 0x81a3a376)) = box12898_14_gram28_run0 := by decide +kernel

private theorem box12898_14_gram28_run : box12898_14_gram27_left.bind (run row12898Orientation.signs 2 0x81a3a376) = box12898_14_gram28_run0 :=
  box12898_14_gram28_run0_eq

private def box12898_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram28_run0 0 0 7 8 (106683249668015) false).map Grid.toRows)
private def box12898_14_gram28_left : Option (Grid 12) := box12898_14_gram28_leftRows.map Grid.ofRows
private theorem box12898_14_gram28_left_eq : splitChild? row12898Orientation.signs box12898_14_gram28_run0 0 0 7 8 (106683249668015) false = box12898_14_gram28_left := by decide +kernel

private def box12898_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram28_run0 0 0 7 8 (106683249668015) true).map Grid.toRows)
private def box12898_14_gram28_right : Option (Grid 12) := box12898_14_gram28_rightRows.map Grid.ofRows
private theorem box12898_14_gram28_right_eq : splitChild? row12898Orientation.signs box12898_14_gram28_run0 0 0 7 8 (106683249668015) true = box12898_14_gram28_right := by decide +kernel

private def box12898_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram28_left.bind (run row12898Orientation.signs 32 0x3120219797a6927672957263321075b9a9b7b98797a697862176a98397837263a9b1ba712130321021b961a7b18793b69386a37681a3ba83b183b67371a86198b687b387a38763878173))).map Grid.toRows)
private def box12898_14_gram29_run0 : Option (Grid 12) := box12898_14_gram29_run0Rows.map Grid.ofRows
private theorem box12898_14_gram29_run0_eq : (box12898_14_gram28_left.bind (run row12898Orientation.signs 32 0x3120219797a6927672957263321075b9a9b7b98797a697862176a98397837263a9b1ba712130321021b961a7b18793b69386a37681a3ba83b183b67371a86198b687b387a38763878173)) = box12898_14_gram29_run0 := by decide +kernel

private def box12898_14_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram29_run0.bind (run row12898Orientation.signs 5 0x3120219797a692767295))).map Grid.toRows)
private def box12898_14_gram29_run32 : Option (Grid 12) := box12898_14_gram29_run32Rows.map Grid.ofRows
private theorem box12898_14_gram29_run32_eq : (box12898_14_gram29_run0.bind (run row12898Orientation.signs 5 0x3120219797a692767295)) = box12898_14_gram29_run32 := by decide +kernel

private theorem box12898_14_gram29_run : box12898_14_gram28_left.bind (run row12898Orientation.signs 37 0x3120219797a6927672957263321075b9a9b7b98797a697862176a98397837263a9b1ba712130321021b961a7b18793b69386a37681a3ba83b183b67371a86198b687b387a38763878173) = box12898_14_gram29_run32 :=
  run_from_eq row12898Orientation.signs 32 5 0x3120219797a6927672957263321075b9a9b7b98797a697862176a98397837263a9b1ba712130321021b961a7b18793b69386a37681a3ba83b183b67371a86198b687b387a38763878173 box12898_14_gram29_run0_eq (box12898_14_gram29_run32_eq)

def box12898_14_gram29 : Tree 12 := .close 37 0x3120219797a6927672957263321075b9a9b7b98797a697862176a98397837263a9b1ba712130321021b961a7b18793b69386a37681a3ba83b183b67371a86198b687b387a38763878173
private theorem box12898_14_gram29_checked : box12898_14_gram29.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box12898_14_gram29_run (by decide +kernel)

private def box12898_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram28_right.bind (run row12898Orientation.signs 21 0x3260603161a761989176619891766198917672b9619897a6a98397839183718393b681a3b687b387a387))).map Grid.toRows)
private def box12898_14_gram30_run0 : Option (Grid 12) := box12898_14_gram30_run0Rows.map Grid.ofRows
private theorem box12898_14_gram30_run0_eq : (box12898_14_gram28_right.bind (run row12898Orientation.signs 21 0x3260603161a761989176619891766198917672b9619897a6a98397839183718393b681a3b687b387a387)) = box12898_14_gram30_run0 := by decide +kernel

private theorem box12898_14_gram30_run : box12898_14_gram28_right.bind (run row12898Orientation.signs 21 0x3260603161a761989176619891766198917672b9619897a6a98397839183718393b681a3b687b387a387) = box12898_14_gram30_run0 :=
  box12898_14_gram30_run0_eq

private def box12898_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram30_run0 0 0 6 7 (79558347738527) false).map Grid.toRows)
private def box12898_14_gram30_left : Option (Grid 12) := box12898_14_gram30_leftRows.map Grid.ofRows
private theorem box12898_14_gram30_left_eq : splitChild? row12898Orientation.signs box12898_14_gram30_run0 0 0 6 7 (79558347738527) false = box12898_14_gram30_left := by decide +kernel

private def box12898_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram30_run0 0 0 6 7 (79558347738527) true).map Grid.toRows)
private def box12898_14_gram30_right : Option (Grid 12) := box12898_14_gram30_rightRows.map Grid.ofRows
private theorem box12898_14_gram30_right_eq : splitChild? row12898Orientation.signs box12898_14_gram30_run0 0 0 6 7 (79558347738527) true = box12898_14_gram30_right := by decide +kernel

private def box12898_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram30_left.bind (run row12898Orientation.signs 32 0x6321213061203210639861a7938797a6a97621767295a983718372632130321075b993b7b987938797a69786217681a3a98397837263603193b7638797a6a3762130))).map Grid.toRows)
private def box12898_14_gram31_run0 : Option (Grid 12) := box12898_14_gram31_run0Rows.map Grid.ofRows
private theorem box12898_14_gram31_run0_eq : (box12898_14_gram30_left.bind (run row12898Orientation.signs 32 0x6321213061203210639861a7938797a6a97621767295a983718372632130321075b993b7b987938797a69786217681a3a98397837263603193b7638797a6a3762130)) = box12898_14_gram31_run0 := by decide +kernel

private def box12898_14_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram31_run0.bind (run row12898Orientation.signs 1 0x6321))).map Grid.toRows)
private def box12898_14_gram31_run32 : Option (Grid 12) := box12898_14_gram31_run32Rows.map Grid.ofRows
private theorem box12898_14_gram31_run32_eq : (box12898_14_gram31_run0.bind (run row12898Orientation.signs 1 0x6321)) = box12898_14_gram31_run32 := by decide +kernel

private theorem box12898_14_gram31_run : box12898_14_gram30_left.bind (run row12898Orientation.signs 33 0x6321213061203210639861a7938797a6a97621767295a983718372632130321075b993b7b987938797a69786217681a3a98397837263603193b7638797a6a3762130) = box12898_14_gram31_run32 :=
  run_from_eq row12898Orientation.signs 32 1 0x6321213061203210639861a7938797a6a97621767295a983718372632130321075b993b7b987938797a69786217681a3a98397837263603193b7638797a6a3762130 box12898_14_gram31_run0_eq (box12898_14_gram31_run32_eq)

def box12898_14_gram31 : Tree 12 := .close 33 0x6321213061203210639861a7938797a6a97621767295a983718372632130321075b993b7b987938797a69786217681a3a98397837263603193b7638797a6a3762130
private theorem box12898_14_gram31_checked : box12898_14_gram31.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram30_left = true :=
  Tree.checkToFrom_close_eq box12898_14_gram31_run (by decide +kernel)

private def box12898_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram30_right.bind (run row12898Orientation.signs 20 0x3261213061203210217672636032213032102176729560312130321061a797a62176617372632130))).map Grid.toRows)
private def box12898_14_gram32_run0 : Option (Grid 12) := box12898_14_gram32_run0Rows.map Grid.ofRows
private theorem box12898_14_gram32_run0_eq : (box12898_14_gram30_right.bind (run row12898Orientation.signs 20 0x3261213061203210217672636032213032102176729560312130321061a797a62176617372632130)) = box12898_14_gram32_run0 := by decide +kernel

private theorem box12898_14_gram32_run : box12898_14_gram30_right.bind (run row12898Orientation.signs 20 0x3261213061203210217672636032213032102176729560312130321061a797a62176617372632130) = box12898_14_gram32_run0 :=
  box12898_14_gram32_run0_eq

def box12898_14_gram32 : Tree 12 := .close 20 0x3261213061203210217672636032213032102176729560312130321061a797a62176617372632130
private theorem box12898_14_gram32_checked : box12898_14_gram32.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram30_right = true :=
  Tree.checkToFrom_close_eq box12898_14_gram32_run (by decide +kernel)

def box12898_14_gram30 : Tree 12 := .split 21 0x3260603161a761989176619891766198917672b9619897a6a98397839183718393b681a3b687b387a387 6 7 (79558347738527) box12898_14_gram31 box12898_14_gram32
private theorem box12898_14_gram30_checked : box12898_14_gram30.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram28_right = true :=
  Tree.checkToFrom_split_eq box12898_14_gram30_run box12898_14_gram30_left_eq box12898_14_gram30_right_eq box12898_14_gram31_checked box12898_14_gram32_checked

def box12898_14_gram28 : Tree 12 := .split 2 0x81a3a376 7 8 (106683249668015) box12898_14_gram29 box12898_14_gram30
private theorem box12898_14_gram28_checked : box12898_14_gram28.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram27_left = true :=
  Tree.checkToFrom_split_eq box12898_14_gram28_run box12898_14_gram28_left_eq box12898_14_gram28_right_eq box12898_14_gram29_checked box12898_14_gram30_checked

private def box12898_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram27_right.bind (run row12898Orientation.signs 4 0x81a397a6a3767263))).map Grid.toRows)
private def box12898_14_gram33_run0 : Option (Grid 12) := box12898_14_gram33_run0Rows.map Grid.ofRows
private theorem box12898_14_gram33_run0_eq : (box12898_14_gram27_right.bind (run row12898Orientation.signs 4 0x81a397a6a3767263)) = box12898_14_gram33_run0 := by decide +kernel

private theorem box12898_14_gram33_run : box12898_14_gram27_right.bind (run row12898Orientation.signs 4 0x81a397a6a3767263) = box12898_14_gram33_run0 :=
  box12898_14_gram33_run0_eq

private def box12898_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram33_run0 0 0 7 8 (106683249668015) false).map Grid.toRows)
private def box12898_14_gram33_left : Option (Grid 12) := box12898_14_gram33_leftRows.map Grid.ofRows
private theorem box12898_14_gram33_left_eq : splitChild? row12898Orientation.signs box12898_14_gram33_run0 0 0 7 8 (106683249668015) false = box12898_14_gram33_left := by decide +kernel

private def box12898_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram33_run0 0 0 7 8 (106683249668015) true).map Grid.toRows)
private def box12898_14_gram33_right : Option (Grid 12) := box12898_14_gram33_rightRows.map Grid.ofRows
private theorem box12898_14_gram33_right_eq : splitChild? row12898Orientation.signs box12898_14_gram33_run0 0 0 7 8 (106683249668015) true = box12898_14_gram33_right := by decide +kernel

private def box12898_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram33_left.bind (run row12898Orientation.signs 29 0x63212130612032102176603272b1b26160312130321061a72176b18371832130321021b961a791b681a3b18372b971a86198b687b387a3878173))).map Grid.toRows)
private def box12898_14_gram34_run0 : Option (Grid 12) := box12898_14_gram34_run0Rows.map Grid.ofRows
private theorem box12898_14_gram34_run0_eq : (box12898_14_gram33_left.bind (run row12898Orientation.signs 29 0x63212130612032102176603272b1b26160312130321061a72176b18371832130321021b961a791b681a3b18372b971a86198b687b387a3878173)) = box12898_14_gram34_run0 := by decide +kernel

private theorem box12898_14_gram34_run : box12898_14_gram33_left.bind (run row12898Orientation.signs 29 0x63212130612032102176603272b1b26160312130321061a72176b18371832130321021b961a791b681a3b18372b971a86198b687b387a3878173) = box12898_14_gram34_run0 :=
  box12898_14_gram34_run0_eq

def box12898_14_gram34 : Tree 12 := .close 29 0x63212130612032102176603272b1b26160312130321061a72176b18371832130321021b961a791b681a3b18372b971a86198b687b387a3878173
private theorem box12898_14_gram34_checked : box12898_14_gram34.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram33_left = true :=
  Tree.checkToFrom_close_eq box12898_14_gram34_run (by decide +kernel)

private def box12898_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram33_right.bind (run row12898Orientation.signs 17 0x632121306120321021767263603121303210217661a761987295918393b7b3879786))).map Grid.toRows)
private def box12898_14_gram35_run0 : Option (Grid 12) := box12898_14_gram35_run0Rows.map Grid.ofRows
private theorem box12898_14_gram35_run0_eq : (box12898_14_gram33_right.bind (run row12898Orientation.signs 17 0x632121306120321021767263603121303210217661a761987295918393b7b3879786)) = box12898_14_gram35_run0 := by decide +kernel

private theorem box12898_14_gram35_run : box12898_14_gram33_right.bind (run row12898Orientation.signs 17 0x632121306120321021767263603121303210217661a761987295918393b7b3879786) = box12898_14_gram35_run0 :=
  box12898_14_gram35_run0_eq

def box12898_14_gram35 : Tree 12 := .close 17 0x632121306120321021767263603121303210217661a761987295918393b7b3879786
private theorem box12898_14_gram35_checked : box12898_14_gram35.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box12898_14_gram35_run (by decide +kernel)

def box12898_14_gram33 : Tree 12 := .split 4 0x81a397a6a3767263 7 8 (106683249668015) box12898_14_gram34 box12898_14_gram35
private theorem box12898_14_gram33_checked : box12898_14_gram33.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram27_right = true :=
  Tree.checkToFrom_split_eq box12898_14_gram33_run box12898_14_gram33_left_eq box12898_14_gram33_right_eq box12898_14_gram34_checked box12898_14_gram35_checked

def box12898_14_gram27 : Tree 12 := .split 0 0x0 6 7 (85200568347396) box12898_14_gram28 box12898_14_gram33
private theorem box12898_14_gram27_checked : box12898_14_gram27.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram25_right = true :=
  Tree.checkToFrom_split_eq box12898_14_gram27_run box12898_14_gram27_left_eq box12898_14_gram27_right_eq box12898_14_gram28_checked box12898_14_gram33_checked

def box12898_14_gram25 : Tree 12 := .split 1 0xa376 7 8 (96116716691252) box12898_14_gram26 box12898_14_gram27
private theorem box12898_14_gram25_checked : box12898_14_gram25.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box12898_14_gram25_run box12898_14_gram25_left_eq box12898_14_gram25_right_eq box12898_14_gram26_checked box12898_14_gram27_checked

private def box12898_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram24_right.bind (run row12898Orientation.signs 4 0xa37663a761737263))).map Grid.toRows)
private def box12898_14_gram36_run0 : Option (Grid 12) := box12898_14_gram36_run0Rows.map Grid.ofRows
private theorem box12898_14_gram36_run0_eq : (box12898_14_gram24_right.bind (run row12898Orientation.signs 4 0xa37663a761737263)) = box12898_14_gram36_run0 := by decide +kernel

private theorem box12898_14_gram36_run : box12898_14_gram24_right.bind (run row12898Orientation.signs 4 0xa37663a761737263) = box12898_14_gram36_run0 :=
  box12898_14_gram36_run0_eq

private def box12898_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram36_run0 0 0 7 8 (96116716691252) false).map Grid.toRows)
private def box12898_14_gram36_left : Option (Grid 12) := box12898_14_gram36_leftRows.map Grid.ofRows
private theorem box12898_14_gram36_left_eq : splitChild? row12898Orientation.signs box12898_14_gram36_run0 0 0 7 8 (96116716691252) false = box12898_14_gram36_left := by decide +kernel

private def box12898_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram36_run0 0 0 7 8 (96116716691252) true).map Grid.toRows)
private def box12898_14_gram36_right : Option (Grid 12) := box12898_14_gram36_rightRows.map Grid.ofRows
private theorem box12898_14_gram36_right_eq : splitChild? row12898Orientation.signs box12898_14_gram36_run0 0 0 7 8 (96116716691252) true = box12898_14_gram36_right := by decide +kernel

private def box12898_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram36_left.bind (run row12898Orientation.signs 8 0xa871873171a881a7a18781a3a3878173))).map Grid.toRows)
private def box12898_14_gram37_run0 : Option (Grid 12) := box12898_14_gram37_run0Rows.map Grid.ofRows
private theorem box12898_14_gram37_run0_eq : (box12898_14_gram36_left.bind (run row12898Orientation.signs 8 0xa871873171a881a7a18781a3a3878173)) = box12898_14_gram37_run0 := by decide +kernel

private theorem box12898_14_gram37_run : box12898_14_gram36_left.bind (run row12898Orientation.signs 8 0xa871873171a881a7a18781a3a3878173) = box12898_14_gram37_run0 :=
  box12898_14_gram37_run0_eq

def box12898_14_gram37 : Tree 12 := .close 8 0xa871873171a881a7a18781a3a3878173
private theorem box12898_14_gram37_checked : box12898_14_gram37.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box12898_14_gram37_run (by decide +kernel)

private theorem box12898_14_gram38_run : box12898_14_gram36_right.bind (run row12898Orientation.signs 0 0x0) = box12898_14_gram36_right :=
  run_from_zero row12898Orientation.signs 0 box12898_14_gram36_right

private def box12898_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram36_right 0 0 6 7 (107769450782870) false).map Grid.toRows)
private def box12898_14_gram38_left : Option (Grid 12) := box12898_14_gram38_leftRows.map Grid.ofRows
private theorem box12898_14_gram38_left_eq : splitChild? row12898Orientation.signs box12898_14_gram36_right 0 0 6 7 (107769450782870) false = box12898_14_gram38_left := by decide +kernel

private def box12898_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram36_right 0 0 6 7 (107769450782870) true).map Grid.toRows)
private def box12898_14_gram38_right : Option (Grid 12) := box12898_14_gram38_rightRows.map Grid.ofRows
private theorem box12898_14_gram38_right_eq : splitChild? row12898Orientation.signs box12898_14_gram36_right 0 0 6 7 (107769450782870) true = box12898_14_gram38_right := by decide +kernel

private def box12898_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram38_left.bind (run row12898Orientation.signs 14 0x6021216021306120321061a721767163603161a77183619881a3a376))).map Grid.toRows)
private def box12898_14_gram39_run0 : Option (Grid 12) := box12898_14_gram39_run0Rows.map Grid.ofRows
private theorem box12898_14_gram39_run0_eq : (box12898_14_gram38_left.bind (run row12898Orientation.signs 14 0x6021216021306120321061a721767163603161a77183619881a3a376)) = box12898_14_gram39_run0 := by decide +kernel

private theorem box12898_14_gram39_run : box12898_14_gram38_left.bind (run row12898Orientation.signs 14 0x6021216021306120321061a721767163603161a77183619881a3a376) = box12898_14_gram39_run0 :=
  box12898_14_gram39_run0_eq

def box12898_14_gram39 : Tree 12 := .close 14 0x6021216021306120321061a721767163603161a77183619881a3a376
private theorem box12898_14_gram39_checked : box12898_14_gram39.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram38_left = true :=
  Tree.checkToFrom_close_eq box12898_14_gram39_run (by decide +kernel)

private def box12898_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram38_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_14_gram40_run0 : Option (Grid 12) := box12898_14_gram40_run0Rows.map Grid.ofRows
private theorem box12898_14_gram40_run0_eq : (box12898_14_gram38_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_14_gram40_run0 := by decide +kernel

private theorem box12898_14_gram40_run : box12898_14_gram38_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_14_gram40_run0 :=
  box12898_14_gram40_run0_eq

def box12898_14_gram40 : Tree 12 := .close 1 0x8076
private theorem box12898_14_gram40_checked : box12898_14_gram40.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box12898_14_gram40_run (by decide +kernel)

def box12898_14_gram38 : Tree 12 := .split 0 0x0 6 7 (107769450782870) box12898_14_gram39 box12898_14_gram40
private theorem box12898_14_gram38_checked : box12898_14_gram38.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram36_right = true :=
  Tree.checkToFrom_split_eq box12898_14_gram38_run box12898_14_gram38_left_eq box12898_14_gram38_right_eq box12898_14_gram39_checked box12898_14_gram40_checked

def box12898_14_gram36 : Tree 12 := .split 4 0xa37663a761737263 7 8 (96116716691252) box12898_14_gram37 box12898_14_gram38
private theorem box12898_14_gram36_checked : box12898_14_gram36.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box12898_14_gram36_run box12898_14_gram36_left_eq box12898_14_gram36_right_eq box12898_14_gram37_checked box12898_14_gram38_checked

def box12898_14_gram24 : Tree 12 := .split 0 0x0 6 7 (96485009565133) box12898_14_gram25 box12898_14_gram36
private theorem box12898_14_gram24_checked : box12898_14_gram24.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box12898_14_gram24_run box12898_14_gram24_left_eq box12898_14_gram24_right_eq box12898_14_gram25_checked box12898_14_gram36_checked

def box12898_14_gram22 : Tree 12 := .split 1 0x6173 7 8 (74983650737726) box12898_14_gram23 box12898_14_gram24
private theorem box12898_14_gram22_checked : box12898_14_gram22.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box12898_14_gram22_run box12898_14_gram22_left_eq box12898_14_gram22_right_eq box12898_14_gram23_checked box12898_14_gram24_checked

def box12898_14_gram2 : Tree 12 := .split 3 0x97b870838173 6 7 (73916127129659) box12898_14_gram3 box12898_14_gram22
theorem box12898_14_gram2_checked : box12898_14_gram2.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box12898_14_gram2_run box12898_14_gram2_left_eq box12898_14_gram2_right_eq box12898_14_gram3_checked box12898_14_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
