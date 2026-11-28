module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30378 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30378_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30378Pattern row30378Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box30378_2_start : Option (Grid 12) := box30378_2_startRows.map Grid.ofRows
private theorem box30378_2_start_eq : (some (angleStart row30378Pattern row30378Cuts (204526754952379, 204896190859312))) = box30378_2_start := by decide +kernel

private def box30378_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_2_start.bind (run row30378Orientation.signs 6 0x326075b9b796b286b3956082))).map Grid.toRows)
private def box30378_2_gram0_run0 : Option (Grid 12) := box30378_2_gram0_run0Rows.map Grid.ofRows
private theorem box30378_2_gram0_run0_eq : (box30378_2_start.bind (run row30378Orientation.signs 6 0x326075b9b796b286b3956082)) = box30378_2_gram0_run0 := by decide +kernel

private theorem box30378_2_gram0_run : box30378_2_start.bind (run row30378Orientation.signs 6 0x326075b9b796b286b3956082) = box30378_2_gram0_run0 :=
  box30378_2_gram0_run0_eq

private def box30378_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_2_gram0_run0 0 0 7 8 (116785098073494) false).map Grid.toRows)
private def box30378_2_gram0_left : Option (Grid 12) := box30378_2_gram0_leftRows.map Grid.ofRows
private theorem box30378_2_gram0_left_eq : splitChild? row30378Orientation.signs box30378_2_gram0_run0 0 0 7 8 (116785098073494) false = box30378_2_gram0_left := by decide +kernel

private def box30378_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_2_gram0_run0 0 0 7 8 (116785098073494) true).map Grid.toRows)
private def box30378_2_gram0_right : Option (Grid 12) := box30378_2_gram0_rightRows.map Grid.ofRows
private theorem box30378_2_gram0_right_eq : splitChild? row30378Orientation.signs box30378_2_gram0_run0 0 0 7 8 (116785098073494) true = box30378_2_gram0_right := by decide +kernel

private def box30378_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_2_gram0_left.bind (run row30378Orientation.signs 10 0x7286b7a9b2868276a98372807260a38770869873))).map Grid.toRows)
private def box30378_2_gram1_run0 : Option (Grid 12) := box30378_2_gram1_run0Rows.map Grid.ofRows
private theorem box30378_2_gram1_run0_eq : (box30378_2_gram0_left.bind (run row30378Orientation.signs 10 0x7286b7a9b2868276a98372807260a38770869873)) = box30378_2_gram1_run0 := by decide +kernel

private theorem box30378_2_gram1_run : box30378_2_gram0_left.bind (run row30378Orientation.signs 10 0x7286b7a9b2868276a98372807260a38770869873) = box30378_2_gram1_run0 :=
  box30378_2_gram1_run0_eq

private def box30378_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_2_gram1_run0 0 0 7 11 (65001265662015) false).map Grid.toRows)
private def box30378_2_gram1_left : Option (Grid 12) := box30378_2_gram1_leftRows.map Grid.ofRows
private theorem box30378_2_gram1_left_eq : splitChild? row30378Orientation.signs box30378_2_gram1_run0 0 0 7 11 (65001265662015) false = box30378_2_gram1_left := by decide +kernel

private def box30378_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_2_gram1_run0 0 0 7 11 (65001265662015) true).map Grid.toRows)
private def box30378_2_gram1_right : Option (Grid 12) := box30378_2_gram1_rightRows.map Grid.ofRows
private theorem box30378_2_gram1_right_eq : splitChild? row30378Orientation.signs box30378_2_gram1_run0 0 0 7 11 (65001265662015) true = box30378_2_gram1_right := by decide +kernel

private def box30378_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_2_gram1_left.bind (run row30378Orientation.signs 5 0x628782b5b2858762b276))).map Grid.toRows)
private def box30378_2_gram2_run0 : Option (Grid 12) := box30378_2_gram2_run0Rows.map Grid.ofRows
private theorem box30378_2_gram2_run0_eq : (box30378_2_gram1_left.bind (run row30378Orientation.signs 5 0x628782b5b2858762b276)) = box30378_2_gram2_run0 := by decide +kernel

private theorem box30378_2_gram2_run : box30378_2_gram1_left.bind (run row30378Orientation.signs 5 0x628782b5b2858762b276) = box30378_2_gram2_run0 :=
  box30378_2_gram2_run0_eq

def box30378_2_gram2 : Tree 12 := .close 5 0x628782b5b2858762b276
private theorem box30378_2_gram2_checked : box30378_2_gram2.checkToFrom row30378Orientation.signs (fun _ => false) box30378_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box30378_2_gram2_run (by decide +kernel)

private def box30378_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_2_gram1_right.bind (run row30378Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30378_2_gram3_run0 : Option (Grid 12) := box30378_2_gram3_run0Rows.map Grid.ofRows
private theorem box30378_2_gram3_run0_eq : (box30378_2_gram1_right.bind (run row30378Orientation.signs 1 0xb276)) = box30378_2_gram3_run0 := by decide +kernel

private theorem box30378_2_gram3_run : box30378_2_gram1_right.bind (run row30378Orientation.signs 1 0xb276) = box30378_2_gram3_run0 :=
  box30378_2_gram3_run0_eq

def box30378_2_gram3 : Tree 12 := .close 1 0xb276
private theorem box30378_2_gram3_checked : box30378_2_gram3.checkToFrom row30378Orientation.signs (fun _ => false) box30378_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box30378_2_gram3_run (by decide +kernel)

def box30378_2_gram1 : Tree 12 := .split 10 0x7286b7a9b2868276a98372807260a38770869873 7 11 (65001265662015) box30378_2_gram2 box30378_2_gram3
private theorem box30378_2_gram1_checked : box30378_2_gram1.checkToFrom row30378Orientation.signs (fun _ => false) box30378_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box30378_2_gram1_run box30378_2_gram1_left_eq box30378_2_gram1_right_eq box30378_2_gram2_checked box30378_2_gram3_checked

private def box30378_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_2_gram0_right.bind (run row30378Orientation.signs 4 0xb7a9a9b7b7a9a9b7))).map Grid.toRows)
private def box30378_2_gram4_run0 : Option (Grid 12) := box30378_2_gram4_run0Rows.map Grid.ofRows
private theorem box30378_2_gram4_run0_eq : (box30378_2_gram0_right.bind (run row30378Orientation.signs 4 0xb7a9a9b7b7a9a9b7)) = box30378_2_gram4_run0 := by decide +kernel

private theorem box30378_2_gram4_run : box30378_2_gram0_right.bind (run row30378Orientation.signs 4 0xb7a9a9b7b7a9a9b7) = box30378_2_gram4_run0 :=
  box30378_2_gram4_run0_eq

private def box30378_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_2_gram4_run0 0 0 7 11 (70961749335137) false).map Grid.toRows)
private def box30378_2_gram4_left : Option (Grid 12) := box30378_2_gram4_leftRows.map Grid.ofRows
private theorem box30378_2_gram4_left_eq : splitChild? row30378Orientation.signs box30378_2_gram4_run0 0 0 7 11 (70961749335137) false = box30378_2_gram4_left := by decide +kernel

private def box30378_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_2_gram4_run0 0 0 7 11 (70961749335137) true).map Grid.toRows)
private def box30378_2_gram4_right : Option (Grid 12) := box30378_2_gram4_rightRows.map Grid.ofRows
private theorem box30378_2_gram4_right_eq : splitChild? row30378Orientation.signs box30378_2_gram4_run0 0 0 7 11 (70961749335137) true = box30378_2_gram4_right := by decide +kernel

private theorem box30378_2_gram5_run : box30378_2_gram4_left.bind (run row30378Orientation.signs 0 0x0) = box30378_2_gram4_left :=
  run_from_zero row30378Orientation.signs 0 box30378_2_gram4_left

private def box30378_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_2_gram4_left 0 0 7 8 (160840644466403) false).map Grid.toRows)
private def box30378_2_gram5_left : Option (Grid 12) := box30378_2_gram5_leftRows.map Grid.ofRows
private theorem box30378_2_gram5_left_eq : splitChild? row30378Orientation.signs box30378_2_gram4_left 0 0 7 8 (160840644466403) false = box30378_2_gram5_left := by decide +kernel

private def box30378_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_2_gram4_left 0 0 7 8 (160840644466403) true).map Grid.toRows)
private def box30378_2_gram5_right : Option (Grid 12) := box30378_2_gram5_rightRows.map Grid.ofRows
private theorem box30378_2_gram5_right_eq : splitChild? row30378Orientation.signs box30378_2_gram4_left 0 0 7 8 (160840644466403) true = box30378_2_gram5_right := by decide +kernel

private def box30378_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_2_gram5_left.bind (run row30378Orientation.signs 2 0xa3877083))).map Grid.toRows)
private def box30378_2_gram6_run0 : Option (Grid 12) := box30378_2_gram6_run0Rows.map Grid.ofRows
private theorem box30378_2_gram6_run0_eq : (box30378_2_gram5_left.bind (run row30378Orientation.signs 2 0xa3877083)) = box30378_2_gram6_run0 := by decide +kernel

private theorem box30378_2_gram6_run : box30378_2_gram5_left.bind (run row30378Orientation.signs 2 0xa3877083) = box30378_2_gram6_run0 :=
  box30378_2_gram6_run0_eq

private def box30378_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_2_gram6_run0 0 0 7 11 (43357639629511) false).map Grid.toRows)
private def box30378_2_gram6_left : Option (Grid 12) := box30378_2_gram6_leftRows.map Grid.ofRows
private theorem box30378_2_gram6_left_eq : splitChild? row30378Orientation.signs box30378_2_gram6_run0 0 0 7 11 (43357639629511) false = box30378_2_gram6_left := by decide +kernel

private def box30378_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_2_gram6_run0 0 0 7 11 (43357639629511) true).map Grid.toRows)
private def box30378_2_gram6_right : Option (Grid 12) := box30378_2_gram6_rightRows.map Grid.ofRows
private theorem box30378_2_gram6_right_eq : splitChild? row30378Orientation.signs box30378_2_gram6_run0 0 0 7 11 (43357639629511) true = box30378_2_gram6_right := by decide +kernel

private def box30378_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_2_gram6_left.bind (run row30378Orientation.signs 1 0x96b7))).map Grid.toRows)
private def box30378_2_gram7_run0 : Option (Grid 12) := box30378_2_gram7_run0Rows.map Grid.ofRows
private theorem box30378_2_gram7_run0_eq : (box30378_2_gram6_left.bind (run row30378Orientation.signs 1 0x96b7)) = box30378_2_gram7_run0 := by decide +kernel

private theorem box30378_2_gram7_run : box30378_2_gram6_left.bind (run row30378Orientation.signs 1 0x96b7) = box30378_2_gram7_run0 :=
  box30378_2_gram7_run0_eq

private def box30378_2_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_2_gram7_run0 0 0 7 8 (138812871269948) false).map Grid.toRows)
private def box30378_2_gram7_left : Option (Grid 12) := box30378_2_gram7_leftRows.map Grid.ofRows
private theorem box30378_2_gram7_left_eq : splitChild? row30378Orientation.signs box30378_2_gram7_run0 0 0 7 8 (138812871269948) false = box30378_2_gram7_left := by decide +kernel

private def box30378_2_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_2_gram7_run0 0 0 7 8 (138812871269948) true).map Grid.toRows)
private def box30378_2_gram7_right : Option (Grid 12) := box30378_2_gram7_rightRows.map Grid.ofRows
private theorem box30378_2_gram7_right_eq : splitChild? row30378Orientation.signs box30378_2_gram7_run0 0 0 7 8 (138812871269948) true = box30378_2_gram7_right := by decide +kernel

private def box30378_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_2_gram7_left.bind (run row30378Orientation.signs 19 0x9680b28092309286b0935093b38792b69086968075b853b87598659898b7b3a7a387b0767083))).map Grid.toRows)
private def box30378_2_gram8_run0 : Option (Grid 12) := box30378_2_gram8_run0Rows.map Grid.ofRows
private theorem box30378_2_gram8_run0_eq : (box30378_2_gram7_left.bind (run row30378Orientation.signs 19 0x9680b28092309286b0935093b38792b69086968075b853b87598659898b7b3a7a387b0767083)) = box30378_2_gram8_run0 := by decide +kernel

private theorem box30378_2_gram8_run : box30378_2_gram7_left.bind (run row30378Orientation.signs 19 0x9680b28092309286b0935093b38792b69086968075b853b87598659898b7b3a7a387b0767083) = box30378_2_gram8_run0 :=
  box30378_2_gram8_run0_eq

private def box30378_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_2_gram8_run0 0 0 7 11 (29555584776698) false).map Grid.toRows)
private def box30378_2_gram8_left : Option (Grid 12) := box30378_2_gram8_leftRows.map Grid.ofRows
private theorem box30378_2_gram8_left_eq : splitChild? row30378Orientation.signs box30378_2_gram8_run0 0 0 7 11 (29555584776698) false = box30378_2_gram8_left := by decide +kernel

private def box30378_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_2_gram8_run0 0 0 7 11 (29555584776698) true).map Grid.toRows)
private def box30378_2_gram8_right : Option (Grid 12) := box30378_2_gram8_rightRows.map Grid.ofRows
private theorem box30378_2_gram8_right_eq : splitChild? row30378Orientation.signs box30378_2_gram8_run0 0 0 7 11 (29555584776698) true = box30378_2_gram8_right := by decide +kernel

private def box30378_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_2_gram8_left.bind (run row30378Orientation.signs 22 0x97529280986098b796b795b7908697838073975375926052928075b853b8709898b795b765b7b38775b672b5))).map Grid.toRows)
private def box30378_2_gram9_run0 : Option (Grid 12) := box30378_2_gram9_run0Rows.map Grid.ofRows
private theorem box30378_2_gram9_run0_eq : (box30378_2_gram8_left.bind (run row30378Orientation.signs 22 0x97529280986098b796b795b7908697838073975375926052928075b853b8709898b795b765b7b38775b672b5)) = box30378_2_gram9_run0 := by decide +kernel

private theorem box30378_2_gram9_run : box30378_2_gram8_left.bind (run row30378Orientation.signs 22 0x97529280986098b796b795b7908697838073975375926052928075b853b8709898b795b765b7b38775b672b5) = box30378_2_gram9_run0 :=
  box30378_2_gram9_run0_eq

def box30378_2_gram9 : Tree 12 := .close 22 0x97529280986098b796b795b7908697838073975375926052928075b853b8709898b795b765b7b38775b672b5
private theorem box30378_2_gram9_checked : box30378_2_gram9.checkToFrom row30378Orientation.signs (fun _ => false) box30378_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box30378_2_gram9_run (by decide +kernel)

private def box30378_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_2_gram8_right.bind (run row30378Orientation.signs 18 0x97659783659292809860923065b975b832b8609898b796b795b792b797b675b6b27672b5))).map Grid.toRows)
private def box30378_2_gram10_run0 : Option (Grid 12) := box30378_2_gram10_run0Rows.map Grid.ofRows
private theorem box30378_2_gram10_run0_eq : (box30378_2_gram8_right.bind (run row30378Orientation.signs 18 0x97659783659292809860923065b975b832b8609898b796b795b792b797b675b6b27672b5)) = box30378_2_gram10_run0 := by decide +kernel

private theorem box30378_2_gram10_run : box30378_2_gram8_right.bind (run row30378Orientation.signs 18 0x97659783659292809860923065b975b832b8609898b796b795b792b797b675b6b27672b5) = box30378_2_gram10_run0 :=
  box30378_2_gram10_run0_eq

def box30378_2_gram10 : Tree 12 := .close 18 0x97659783659292809860923065b975b832b8609898b796b795b792b797b675b6b27672b5
private theorem box30378_2_gram10_checked : box30378_2_gram10.checkToFrom row30378Orientation.signs (fun _ => false) box30378_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box30378_2_gram10_run (by decide +kernel)

def box30378_2_gram8 : Tree 12 := .split 19 0x9680b28092309286b0935093b38792b69086968075b853b87598659898b7b3a7a387b0767083 7 11 (29555584776698) box30378_2_gram9 box30378_2_gram10
private theorem box30378_2_gram8_checked : box30378_2_gram8.checkToFrom row30378Orientation.signs (fun _ => false) box30378_2_gram7_left = true :=
  Tree.checkToFrom_split_eq box30378_2_gram8_run box30378_2_gram8_left_eq box30378_2_gram8_right_eq box30378_2_gram9_checked box30378_2_gram10_checked

private def box30378_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_2_gram7_right.bind (run row30378Orientation.signs 6 0x98a790869783a07398b7a387))).map Grid.toRows)
private def box30378_2_gram11_run0 : Option (Grid 12) := box30378_2_gram11_run0Rows.map Grid.ofRows
private theorem box30378_2_gram11_run0_eq : (box30378_2_gram7_right.bind (run row30378Orientation.signs 6 0x98a790869783a07398b7a387)) = box30378_2_gram11_run0 := by decide +kernel

private theorem box30378_2_gram11_run : box30378_2_gram7_right.bind (run row30378Orientation.signs 6 0x98a790869783a07398b7a387) = box30378_2_gram11_run0 :=
  box30378_2_gram11_run0_eq

private def box30378_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_2_gram11_run0 0 0 7 11 (29555584776698) false).map Grid.toRows)
private def box30378_2_gram11_left : Option (Grid 12) := box30378_2_gram11_leftRows.map Grid.ofRows
private theorem box30378_2_gram11_left_eq : splitChild? row30378Orientation.signs box30378_2_gram11_run0 0 0 7 11 (29555584776698) false = box30378_2_gram11_left := by decide +kernel

private def box30378_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_2_gram11_run0 0 0 7 11 (29555584776698) true).map Grid.toRows)
private def box30378_2_gram11_right : Option (Grid 12) := box30378_2_gram11_rightRows.map Grid.ofRows
private theorem box30378_2_gram11_right_eq : splitChild? row30378Orientation.signs box30378_2_gram11_run0 0 0 7 11 (29555584776698) true = box30378_2_gram11_right := by decide +kernel

private def box30378_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_2_gram11_left.bind (run row30378Orientation.signs 32 0x31a771953195917591a4a19497837592a1b071b0ba8092809860312071baa9b798b796b795b7a1b721979286a0869086b07672953295b175917591a497838073a0b17051a1b071b09680928098607130312071ba95b7a1b782b53295a094a063706371537592b08260824051968092807130312021baa2b7b29792869086b276a27672953295b09380935093706396809280923053b895b7b387928690869276b07672b575b875987098a9b798b7a6b796b763b7b3a7))).map Grid.toRows)
private def box30378_2_gram12_run0 : Option (Grid 12) := box30378_2_gram12_run0Rows.map Grid.ofRows
private theorem box30378_2_gram12_run0_eq : (box30378_2_gram11_left.bind (run row30378Orientation.signs 32 0x31a771953195917591a4a19497837592a1b071b0ba8092809860312071baa9b798b796b795b7a1b721979286a0869086b07672953295b175917591a497838073a0b17051a1b071b09680928098607130312071ba95b7a1b782b53295a094a063706371537592b08260824051968092807130312021baa2b7b29792869086b276a27672953295b09380935093706396809280923053b895b7b387928690869276b07672b575b875987098a9b798b7a6b796b763b7b3a7)) = box30378_2_gram12_run0 := by decide +kernel

private def box30378_2_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_2_gram12_run0.bind (run row30378Orientation.signs 32 0x31a771953195917591a4a19497837592a1b071b0ba8092809860312071baa9b798b796b795b7a1b721979286a0869086b07672953295b175917591a497838073a0b17051a1b071b09680928098607130312071ba95b7a1b782b53295a094a063706371537592b08260824051968092807130312021ba))).map Grid.toRows)
private def box30378_2_gram12_run32 : Option (Grid 12) := box30378_2_gram12_run32Rows.map Grid.ofRows
private theorem box30378_2_gram12_run32_eq : (box30378_2_gram12_run0.bind (run row30378Orientation.signs 32 0x31a771953195917591a4a19497837592a1b071b0ba8092809860312071baa9b798b796b795b7a1b721979286a0869086b07672953295b175917591a497838073a0b17051a1b071b09680928098607130312071ba95b7a1b782b53295a094a063706371537592b08260824051968092807130312021ba)) = box30378_2_gram12_run32 := by decide +kernel

private def box30378_2_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_2_gram12_run32.bind (run row30378Orientation.signs 27 0x31a771953195917591a4a19497837592a1b071b0ba8092809860312071baa9b798b796b795b7a1b721979286a0869086b07672953295))).map Grid.toRows)
private def box30378_2_gram12_run64 : Option (Grid 12) := box30378_2_gram12_run64Rows.map Grid.ofRows
private theorem box30378_2_gram12_run64_eq : (box30378_2_gram12_run32.bind (run row30378Orientation.signs 27 0x31a771953195917591a4a19497837592a1b071b0ba8092809860312071baa9b798b796b795b7a1b721979286a0869086b07672953295)) = box30378_2_gram12_run64 := by decide +kernel

private theorem box30378_2_gram12_run : box30378_2_gram11_left.bind (run row30378Orientation.signs 91 0x31a771953195917591a4a19497837592a1b071b0ba8092809860312071baa9b798b796b795b7a1b721979286a0869086b07672953295b175917591a497838073a0b17051a1b071b09680928098607130312071ba95b7a1b782b53295a094a063706371537592b08260824051968092807130312021baa2b7b29792869086b276a27672953295b09380935093706396809280923053b895b7b387928690869276b07672b575b875987098a9b798b7a6b796b763b7b3a7) = box30378_2_gram12_run64 :=
  run_from_eq row30378Orientation.signs 32 59 0x31a771953195917591a4a19497837592a1b071b0ba8092809860312071baa9b798b796b795b7a1b721979286a0869086b07672953295b175917591a497838073a0b17051a1b071b09680928098607130312071ba95b7a1b782b53295a094a063706371537592b08260824051968092807130312021baa2b7b29792869086b276a27672953295b09380935093706396809280923053b895b7b387928690869276b07672b575b875987098a9b798b7a6b796b763b7b3a7 box30378_2_gram12_run0_eq (run_from_eq row30378Orientation.signs 32 27 0x31a771953195917591a4a19497837592a1b071b0ba8092809860312071baa9b798b796b795b7a1b721979286a0869086b07672953295b175917591a497838073a0b17051a1b071b09680928098607130312071ba95b7a1b782b53295a094a063706371537592b08260824051968092807130312021ba box30378_2_gram12_run32_eq (box30378_2_gram12_run64_eq))

def box30378_2_gram12 : Tree 12 := .close 91 0x31a771953195917591a4a19497837592a1b071b0ba8092809860312071baa9b798b796b795b7a1b721979286a0869086b07672953295b175917591a497838073a0b17051a1b071b09680928098607130312071ba95b7a1b782b53295a094a063706371537592b08260824051968092807130312021baa2b7b29792869086b276a27672953295b09380935093706396809280923053b895b7b387928690869276b07672b575b875987098a9b798b7a6b796b763b7b3a7
private theorem box30378_2_gram12_checked : box30378_2_gram12.checkToFrom row30378Orientation.signs (fun _ => false) box30378_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box30378_2_gram12_run (by decide +kernel)

private def box30378_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_2_gram11_right.bind (run row30378Orientation.signs 32 0xba10a1b7a19671b061b061307120312070bab09770a6a0969086b076a094978370832153608272809860326096b798a763a770a6a096a0869086b09380939783a9b798b7a6b796b7))).map Grid.toRows)
private def box30378_2_gram13_run0 : Option (Grid 12) := box30378_2_gram13_run0Rows.map Grid.ofRows
private theorem box30378_2_gram13_run0_eq : (box30378_2_gram11_right.bind (run row30378Orientation.signs 32 0xba10a1b7a19671b061b061307120312070bab09770a6a0969086b076a094978370832153608272809860326096b798a763a770a6a096a0869086b09380939783a9b798b7a6b796b7)) = box30378_2_gram13_run0 := by decide +kernel

private def box30378_2_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_2_gram13_run0.bind (run row30378Orientation.signs 4 0xba10a1b7a19671b0))).map Grid.toRows)
private def box30378_2_gram13_run32 : Option (Grid 12) := box30378_2_gram13_run32Rows.map Grid.ofRows
private theorem box30378_2_gram13_run32_eq : (box30378_2_gram13_run0.bind (run row30378Orientation.signs 4 0xba10a1b7a19671b0)) = box30378_2_gram13_run32 := by decide +kernel

private theorem box30378_2_gram13_run : box30378_2_gram11_right.bind (run row30378Orientation.signs 36 0xba10a1b7a19671b061b061307120312070bab09770a6a0969086b076a094978370832153608272809860326096b798a763a770a6a096a0869086b09380939783a9b798b7a6b796b7) = box30378_2_gram13_run32 :=
  run_from_eq row30378Orientation.signs 32 4 0xba10a1b7a19671b061b061307120312070bab09770a6a0969086b076a094978370832153608272809860326096b798a763a770a6a096a0869086b09380939783a9b798b7a6b796b7 box30378_2_gram13_run0_eq (box30378_2_gram13_run32_eq)

def box30378_2_gram13 : Tree 12 := .close 36 0xba10a1b7a19671b061b061307120312070bab09770a6a0969086b076a094978370832153608272809860326096b798a763a770a6a096a0869086b09380939783a9b798b7a6b796b7
private theorem box30378_2_gram13_checked : box30378_2_gram13.checkToFrom row30378Orientation.signs (fun _ => false) box30378_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box30378_2_gram13_run (by decide +kernel)

def box30378_2_gram11 : Tree 12 := .split 6 0x98a790869783a07398b7a387 7 11 (29555584776698) box30378_2_gram12 box30378_2_gram13
private theorem box30378_2_gram11_checked : box30378_2_gram11.checkToFrom row30378Orientation.signs (fun _ => false) box30378_2_gram7_right = true :=
  Tree.checkToFrom_split_eq box30378_2_gram11_run box30378_2_gram11_left_eq box30378_2_gram11_right_eq box30378_2_gram12_checked box30378_2_gram13_checked

def box30378_2_gram7 : Tree 12 := .split 1 0x96b7 7 8 (138812871269948) box30378_2_gram8 box30378_2_gram11
private theorem box30378_2_gram7_checked : box30378_2_gram7.checkToFrom row30378Orientation.signs (fun _ => false) box30378_2_gram6_left = true :=
  Tree.checkToFrom_split_eq box30378_2_gram7_run box30378_2_gram7_left_eq box30378_2_gram7_right_eq box30378_2_gram8_checked box30378_2_gram11_checked

private def box30378_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_2_gram6_right.bind (run row30378Orientation.signs 25 0x976070b990b8b097b0769076b0939783986070ba96b798a7a096a0869086b0769783a07370629860a9b7a6b796b7b3a772b6))).map Grid.toRows)
private def box30378_2_gram14_run0 : Option (Grid 12) := box30378_2_gram14_run0Rows.map Grid.ofRows
private theorem box30378_2_gram14_run0_eq : (box30378_2_gram6_right.bind (run row30378Orientation.signs 25 0x976070b990b8b097b0769076b0939783986070ba96b798a7a096a0869086b0769783a07370629860a9b7a6b796b7b3a772b6)) = box30378_2_gram14_run0 := by decide +kernel

private theorem box30378_2_gram14_run : box30378_2_gram6_right.bind (run row30378Orientation.signs 25 0x976070b990b8b097b0769076b0939783986070ba96b798a7a096a0869086b0769783a07370629860a9b7a6b796b7b3a772b6) = box30378_2_gram14_run0 :=
  box30378_2_gram14_run0_eq

def box30378_2_gram14 : Tree 12 := .close 25 0x976070b990b8b097b0769076b0939783986070ba96b798a7a096a0869086b0769783a07370629860a9b7a6b796b7b3a772b6
private theorem box30378_2_gram14_checked : box30378_2_gram14.checkToFrom row30378Orientation.signs (fun _ => false) box30378_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box30378_2_gram14_run (by decide +kernel)

def box30378_2_gram6 : Tree 12 := .split 2 0xa3877083 7 11 (43357639629511) box30378_2_gram7 box30378_2_gram14
private theorem box30378_2_gram6_checked : box30378_2_gram6.checkToFrom row30378Orientation.signs (fun _ => false) box30378_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box30378_2_gram6_run box30378_2_gram6_left_eq box30378_2_gram6_right_eq box30378_2_gram7_checked box30378_2_gram14_checked

private def box30378_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_2_gram5_right.bind (run row30378Orientation.signs 1 0x98b7))).map Grid.toRows)
private def box30378_2_gram15_run0 : Option (Grid 12) := box30378_2_gram15_run0Rows.map Grid.ofRows
private theorem box30378_2_gram15_run0_eq : (box30378_2_gram5_right.bind (run row30378Orientation.signs 1 0x98b7)) = box30378_2_gram15_run0 := by decide +kernel

private theorem box30378_2_gram15_run : box30378_2_gram5_right.bind (run row30378Orientation.signs 1 0x98b7) = box30378_2_gram15_run0 :=
  box30378_2_gram15_run0_eq

private def box30378_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_2_gram15_run0 0 0 7 11 (43357639629511) false).map Grid.toRows)
private def box30378_2_gram15_left : Option (Grid 12) := box30378_2_gram15_leftRows.map Grid.ofRows
private theorem box30378_2_gram15_left_eq : splitChild? row30378Orientation.signs box30378_2_gram15_run0 0 0 7 11 (43357639629511) false = box30378_2_gram15_left := by decide +kernel

private def box30378_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_2_gram15_run0 0 0 7 11 (43357639629511) true).map Grid.toRows)
private def box30378_2_gram15_right : Option (Grid 12) := box30378_2_gram15_rightRows.map Grid.ofRows
private theorem box30378_2_gram15_right_eq : splitChild? row30378Orientation.signs box30378_2_gram15_run0 0 0 7 11 (43357639629511) true = box30378_2_gram15_right := by decide +kernel

private def box30378_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_2_gram15_left.bind (run row30378Orientation.signs 2 0xa9b7a6b7))).map Grid.toRows)
private def box30378_2_gram16_run0 : Option (Grid 12) := box30378_2_gram16_run0Rows.map Grid.ofRows
private theorem box30378_2_gram16_run0_eq : (box30378_2_gram15_left.bind (run row30378Orientation.signs 2 0xa9b7a6b7)) = box30378_2_gram16_run0 := by decide +kernel

private theorem box30378_2_gram16_run : box30378_2_gram15_left.bind (run row30378Orientation.signs 2 0xa9b7a6b7) = box30378_2_gram16_run0 :=
  box30378_2_gram16_run0_eq

private def box30378_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_2_gram16_run0 0 0 7 8 (182868417662857) false).map Grid.toRows)
private def box30378_2_gram16_left : Option (Grid 12) := box30378_2_gram16_leftRows.map Grid.ofRows
private theorem box30378_2_gram16_left_eq : splitChild? row30378Orientation.signs box30378_2_gram16_run0 0 0 7 8 (182868417662857) false = box30378_2_gram16_left := by decide +kernel

private def box30378_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_2_gram16_run0 0 0 7 8 (182868417662857) true).map Grid.toRows)
private def box30378_2_gram16_right : Option (Grid 12) := box30378_2_gram16_rightRows.map Grid.ofRows
private theorem box30378_2_gram16_right_eq : splitChild? row30378Orientation.signs box30378_2_gram16_run0 0 0 7 8 (182868417662857) true = box30378_2_gram16_right := by decide +kernel

private def box30378_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_2_gram16_left.bind (run row30378Orientation.signs 10 0x75a8a5979086a08375b8b3a896b763a7a3879783))).map Grid.toRows)
private def box30378_2_gram17_run0 : Option (Grid 12) := box30378_2_gram17_run0Rows.map Grid.ofRows
private theorem box30378_2_gram17_run0_eq : (box30378_2_gram16_left.bind (run row30378Orientation.signs 10 0x75a8a5979086a08375b8b3a896b763a7a3879783)) = box30378_2_gram17_run0 := by decide +kernel

private theorem box30378_2_gram17_run : box30378_2_gram16_left.bind (run row30378Orientation.signs 10 0x75a8a5979086a08375b8b3a896b763a7a3879783) = box30378_2_gram17_run0 :=
  box30378_2_gram17_run0_eq

private def box30378_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_2_gram17_run0 0 0 7 11 (29555584776698) false).map Grid.toRows)
private def box30378_2_gram17_left : Option (Grid 12) := box30378_2_gram17_leftRows.map Grid.ofRows
private theorem box30378_2_gram17_left_eq : splitChild? row30378Orientation.signs box30378_2_gram17_run0 0 0 7 11 (29555584776698) false = box30378_2_gram17_left := by decide +kernel

private def box30378_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_2_gram17_run0 0 0 7 11 (29555584776698) true).map Grid.toRows)
private def box30378_2_gram17_right : Option (Grid 12) := box30378_2_gram17_rightRows.map Grid.ofRows
private theorem box30378_2_gram17_right_eq : splitChild? row30378Orientation.signs box30378_2_gram17_run0 0 0 7 11 (29555584776698) true = box30378_2_gram17_right := by decide +kernel

private def box30378_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_2_gram17_left.bind (run row30378Orientation.signs 5 0xa5b795b775a8a6b7a5b7))).map Grid.toRows)
private def box30378_2_gram18_run0 : Option (Grid 12) := box30378_2_gram18_run0Rows.map Grid.ofRows
private theorem box30378_2_gram18_run0_eq : (box30378_2_gram17_left.bind (run row30378Orientation.signs 5 0xa5b795b775a8a6b7a5b7)) = box30378_2_gram18_run0 := by decide +kernel

private theorem box30378_2_gram18_run : box30378_2_gram17_left.bind (run row30378Orientation.signs 5 0xa5b795b775a8a6b7a5b7) = box30378_2_gram18_run0 :=
  box30378_2_gram18_run0_eq

private def box30378_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_2_gram18_run0 0 0 7 8 (171854531064630) false).map Grid.toRows)
private def box30378_2_gram18_left : Option (Grid 12) := box30378_2_gram18_leftRows.map Grid.ofRows
private theorem box30378_2_gram18_left_eq : splitChild? row30378Orientation.signs box30378_2_gram18_run0 0 0 7 8 (171854531064630) false = box30378_2_gram18_left := by decide +kernel

private def box30378_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_2_gram18_run0 0 0 7 8 (171854531064630) true).map Grid.toRows)
private def box30378_2_gram18_right : Option (Grid 12) := box30378_2_gram18_rightRows.map Grid.ofRows
private theorem box30378_2_gram18_right_eq : splitChild? row30378Orientation.signs box30378_2_gram18_run0 0 0 7 8 (171854531064630) true = box30378_2_gram18_right := by decide +kernel

private def box30378_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_2_gram18_left.bind (run row30378Orientation.signs 32 0x63206310321031ba61a9a1b791b761b7b197219771b6928698b57295917591a4a19460a36082a0b1a1b092306130312071ba31baa9b796b795b7a1b791b7928671869086b07698b5a1947194809397837083a06321536082a05181b0328032609230613031ba74a9a9b796b795b7a1b791b77186b07698b5a1947194809350939783708360826130312074a9a9b795b791b77186908698b5809397837153215332606130312095b798b5978321536082a5b795b763b798a7b09380939783326075b853b875a8b3a8a9b786b798a7b3a763a7a3879783))).map Grid.toRows)
private def box30378_2_gram19_run0 : Option (Grid 12) := box30378_2_gram19_run0Rows.map Grid.ofRows
private theorem box30378_2_gram19_run0_eq : (box30378_2_gram18_left.bind (run row30378Orientation.signs 32 0x63206310321031ba61a9a1b791b761b7b197219771b6928698b57295917591a4a19460a36082a0b1a1b092306130312071ba31baa9b796b795b7a1b791b7928671869086b07698b5a1947194809397837083a06321536082a05181b0328032609230613031ba74a9a9b796b795b7a1b791b77186b07698b5a1947194809350939783708360826130312074a9a9b795b791b77186908698b5809397837153215332606130312095b798b5978321536082a5b795b763b798a7b09380939783326075b853b875a8b3a8a9b786b798a7b3a763a7a3879783)) = box30378_2_gram19_run0 := by decide +kernel

private def box30378_2_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_2_gram19_run0.bind (run row30378Orientation.signs 32 0x63206310321031ba61a9a1b791b761b7b197219771b6928698b57295917591a4a19460a36082a0b1a1b092306130312071ba31baa9b796b795b7a1b791b7928671869086b07698b5a1947194809397837083a06321536082a05181b0328032609230613031ba74a9a9b796b795b7a1b791b77186b07698b5a1947194809350939783708360826130312074a9a9b795b791b771869086))).map Grid.toRows)
private def box30378_2_gram19_run32 : Option (Grid 12) := box30378_2_gram19_run32Rows.map Grid.ofRows
private theorem box30378_2_gram19_run32_eq : (box30378_2_gram19_run0.bind (run row30378Orientation.signs 32 0x63206310321031ba61a9a1b791b761b7b197219771b6928698b57295917591a4a19460a36082a0b1a1b092306130312071ba31baa9b796b795b7a1b791b7928671869086b07698b5a1947194809397837083a06321536082a05181b0328032609230613031ba74a9a9b796b795b7a1b791b77186b07698b5a1947194809350939783708360826130312074a9a9b795b791b771869086)) = box30378_2_gram19_run32 := by decide +kernel

private def box30378_2_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_2_gram19_run32.bind (run row30378Orientation.signs 32 0x63206310321031ba61a9a1b791b761b7b197219771b6928698b57295917591a4a19460a36082a0b1a1b092306130312071ba31baa9b796b795b7a1b791b7928671869086b07698b5a1947194809397837083a0632153))).map Grid.toRows)
private def box30378_2_gram19_run64 : Option (Grid 12) := box30378_2_gram19_run64Rows.map Grid.ofRows
private theorem box30378_2_gram19_run64_eq : (box30378_2_gram19_run32.bind (run row30378Orientation.signs 32 0x63206310321031ba61a9a1b791b761b7b197219771b6928698b57295917591a4a19460a36082a0b1a1b092306130312071ba31baa9b796b795b7a1b791b7928671869086b07698b5a1947194809397837083a0632153)) = box30378_2_gram19_run64 := by decide +kernel

private def box30378_2_gram19_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_2_gram19_run64.bind (run row30378Orientation.signs 11 0x63206310321031ba61a9a1b791b761b7b197219771b6))).map Grid.toRows)
private def box30378_2_gram19_run96 : Option (Grid 12) := box30378_2_gram19_run96Rows.map Grid.ofRows
private theorem box30378_2_gram19_run96_eq : (box30378_2_gram19_run64.bind (run row30378Orientation.signs 11 0x63206310321031ba61a9a1b791b761b7b197219771b6)) = box30378_2_gram19_run96 := by decide +kernel

private theorem box30378_2_gram19_run : box30378_2_gram18_left.bind (run row30378Orientation.signs 107 0x63206310321031ba61a9a1b791b761b7b197219771b6928698b57295917591a4a19460a36082a0b1a1b092306130312071ba31baa9b796b795b7a1b791b7928671869086b07698b5a1947194809397837083a06321536082a05181b0328032609230613031ba74a9a9b796b795b7a1b791b77186b07698b5a1947194809350939783708360826130312074a9a9b795b791b77186908698b5809397837153215332606130312095b798b5978321536082a5b795b763b798a7b09380939783326075b853b875a8b3a8a9b786b798a7b3a763a7a3879783) = box30378_2_gram19_run96 :=
  run_from_eq row30378Orientation.signs 32 75 0x63206310321031ba61a9a1b791b761b7b197219771b6928698b57295917591a4a19460a36082a0b1a1b092306130312071ba31baa9b796b795b7a1b791b7928671869086b07698b5a1947194809397837083a06321536082a05181b0328032609230613031ba74a9a9b796b795b7a1b791b77186b07698b5a1947194809350939783708360826130312074a9a9b795b791b77186908698b5809397837153215332606130312095b798b5978321536082a5b795b763b798a7b09380939783326075b853b875a8b3a8a9b786b798a7b3a763a7a3879783 box30378_2_gram19_run0_eq (run_from_eq row30378Orientation.signs 32 43 0x63206310321031ba61a9a1b791b761b7b197219771b6928698b57295917591a4a19460a36082a0b1a1b092306130312071ba31baa9b796b795b7a1b791b7928671869086b07698b5a1947194809397837083a06321536082a05181b0328032609230613031ba74a9a9b796b795b7a1b791b77186b07698b5a1947194809350939783708360826130312074a9a9b795b791b771869086 box30378_2_gram19_run32_eq (run_from_eq row30378Orientation.signs 32 11 0x63206310321031ba61a9a1b791b761b7b197219771b6928698b57295917591a4a19460a36082a0b1a1b092306130312071ba31baa9b796b795b7a1b791b7928671869086b07698b5a1947194809397837083a0632153 box30378_2_gram19_run64_eq (box30378_2_gram19_run96_eq)))

def box30378_2_gram19 : Tree 12 := .close 107 0x63206310321031ba61a9a1b791b761b7b197219771b6928698b57295917591a4a19460a36082a0b1a1b092306130312071ba31baa9b796b795b7a1b791b7928671869086b07698b5a1947194809397837083a06321536082a05181b0328032609230613031ba74a9a9b796b795b7a1b791b77186b07698b5a1947194809350939783708360826130312074a9a9b795b791b77186908698b5809397837153215332606130312095b798b5978321536082a5b795b763b798a7b09380939783326075b853b875a8b3a8a9b786b798a7b3a763a7a3879783
private theorem box30378_2_gram19_checked : box30378_2_gram19.checkToFrom row30378Orientation.signs (fun _ => false) box30378_2_gram18_left = true :=
  Tree.checkToFrom_close_eq box30378_2_gram19_run (by decide +kernel)

private def box30378_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_2_gram18_right.bind (run row30378Orientation.signs 32 0x208660a380736082a0b1a0517051a1b071b071baa5b763b7a1b77186a0867086b076b0938093709350939873975371536082613031ba75b853b875a8b3a8a6b786b763a7ba87b387a387))).map Grid.toRows)
private def box30378_2_gram20_run0 : Option (Grid 12) := box30378_2_gram20_run0Rows.map Grid.ofRows
private theorem box30378_2_gram20_run0_eq : (box30378_2_gram18_right.bind (run row30378Orientation.signs 32 0x208660a380736082a0b1a0517051a1b071b071baa5b763b7a1b77186a0867086b076b0938093709350939873975371536082613031ba75b853b875a8b3a8a6b786b763a7ba87b387a387)) = box30378_2_gram20_run0 := by decide +kernel

private def box30378_2_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_2_gram20_run0.bind (run row30378Orientation.signs 5 0x208660a380736082a0b1))).map Grid.toRows)
private def box30378_2_gram20_run32 : Option (Grid 12) := box30378_2_gram20_run32Rows.map Grid.ofRows
private theorem box30378_2_gram20_run32_eq : (box30378_2_gram20_run0.bind (run row30378Orientation.signs 5 0x208660a380736082a0b1)) = box30378_2_gram20_run32 := by decide +kernel

private theorem box30378_2_gram20_run : box30378_2_gram18_right.bind (run row30378Orientation.signs 37 0x208660a380736082a0b1a0517051a1b071b071baa5b763b7a1b77186a0867086b076b0938093709350939873975371536082613031ba75b853b875a8b3a8a6b786b763a7ba87b387a387) = box30378_2_gram20_run32 :=
  run_from_eq row30378Orientation.signs 32 5 0x208660a380736082a0b1a0517051a1b071b071baa5b763b7a1b77186a0867086b076b0938093709350939873975371536082613031ba75b853b875a8b3a8a6b786b763a7ba87b387a387 box30378_2_gram20_run0_eq (box30378_2_gram20_run32_eq)

def box30378_2_gram20 : Tree 12 := .close 37 0x208660a380736082a0b1a0517051a1b071b071baa5b763b7a1b77186a0867086b076b0938093709350939873975371536082613031ba75b853b875a8b3a8a6b786b763a7ba87b387a387
private theorem box30378_2_gram20_checked : box30378_2_gram20.checkToFrom row30378Orientation.signs (fun _ => false) box30378_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box30378_2_gram20_run (by decide +kernel)

def box30378_2_gram18 : Tree 12 := .split 5 0xa5b795b775a8a6b7a5b7 7 8 (171854531064630) box30378_2_gram19 box30378_2_gram20
private theorem box30378_2_gram18_checked : box30378_2_gram18.checkToFrom row30378Orientation.signs (fun _ => false) box30378_2_gram17_left = true :=
  Tree.checkToFrom_split_eq box30378_2_gram18_run box30378_2_gram18_left_eq box30378_2_gram18_right_eq box30378_2_gram19_checked box30378_2_gram20_checked

private def box30378_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_2_gram17_right.bind (run row30378Orientation.signs 32 0xba10a1b7b097a19671b071306130312070bab09770a6a096b076a09471536153215360524051326050b896b763a7659770a6a096a0869086b076b093509370639753608275b853b875a8a9b7a6b796b786b7a5b763b7b3a7))).map Grid.toRows)
private def box30378_2_gram21_run0 : Option (Grid 12) := box30378_2_gram21_run0Rows.map Grid.ofRows
private theorem box30378_2_gram21_run0_eq : (box30378_2_gram17_right.bind (run row30378Orientation.signs 32 0xba10a1b7b097a19671b071306130312070bab09770a6a096b076a09471536153215360524051326050b896b763a7659770a6a096a0869086b076b093509370639753608275b853b875a8a9b7a6b796b786b7a5b763b7b3a7)) = box30378_2_gram21_run0 := by decide +kernel

private def box30378_2_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_2_gram21_run0.bind (run row30378Orientation.signs 12 0xba10a1b7b097a19671b071306130312070bab09770a6a096))).map Grid.toRows)
private def box30378_2_gram21_run32 : Option (Grid 12) := box30378_2_gram21_run32Rows.map Grid.ofRows
private theorem box30378_2_gram21_run32_eq : (box30378_2_gram21_run0.bind (run row30378Orientation.signs 12 0xba10a1b7b097a19671b071306130312070bab09770a6a096)) = box30378_2_gram21_run32 := by decide +kernel

private theorem box30378_2_gram21_run : box30378_2_gram17_right.bind (run row30378Orientation.signs 44 0xba10a1b7b097a19671b071306130312070bab09770a6a096b076a09471536153215360524051326050b896b763a7659770a6a096a0869086b076b093509370639753608275b853b875a8a9b7a6b796b786b7a5b763b7b3a7) = box30378_2_gram21_run32 :=
  run_from_eq row30378Orientation.signs 32 12 0xba10a1b7b097a19671b071306130312070bab09770a6a096b076a09471536153215360524051326050b896b763a7659770a6a096a0869086b076b093509370639753608275b853b875a8a9b7a6b796b786b7a5b763b7b3a7 box30378_2_gram21_run0_eq (box30378_2_gram21_run32_eq)

def box30378_2_gram21 : Tree 12 := .close 44 0xba10a1b7b097a19671b071306130312070bab09770a6a096b076a09471536153215360524051326050b896b763a7659770a6a096a0869086b076b093509370639753608275b853b875a8a9b7a6b796b786b7a5b763b7b3a7
private theorem box30378_2_gram21_checked : box30378_2_gram21.checkToFrom row30378Orientation.signs (fun _ => false) box30378_2_gram17_right = true :=
  Tree.checkToFrom_close_eq box30378_2_gram21_run (by decide +kernel)

def box30378_2_gram17 : Tree 12 := .split 10 0x75a8a5979086a08375b8b3a896b763a7a3879783 7 11 (29555584776698) box30378_2_gram18 box30378_2_gram21
private theorem box30378_2_gram17_checked : box30378_2_gram17.checkToFrom row30378Orientation.signs (fun _ => false) box30378_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box30378_2_gram17_run box30378_2_gram17_left_eq box30378_2_gram17_right_eq box30378_2_gram18_checked box30378_2_gram21_checked

private def box30378_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_2_gram16_right.bind (run row30378Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30378_2_gram22_run0 : Option (Grid 12) := box30378_2_gram22_run0Rows.map Grid.ofRows
private theorem box30378_2_gram22_run0_eq : (box30378_2_gram16_right.bind (run row30378Orientation.signs 1 0x8076)) = box30378_2_gram22_run0 := by decide +kernel

private theorem box30378_2_gram22_run : box30378_2_gram16_right.bind (run row30378Orientation.signs 1 0x8076) = box30378_2_gram22_run0 :=
  box30378_2_gram22_run0_eq

def box30378_2_gram22 : Tree 12 := .close 1 0x8076
private theorem box30378_2_gram22_checked : box30378_2_gram22.checkToFrom row30378Orientation.signs (fun _ => false) box30378_2_gram16_right = true :=
  Tree.checkToFrom_close_eq box30378_2_gram22_run (by decide +kernel)

def box30378_2_gram16 : Tree 12 := .split 2 0xa9b7a6b7 7 8 (182868417662857) box30378_2_gram17 box30378_2_gram22
private theorem box30378_2_gram16_checked : box30378_2_gram16.checkToFrom row30378Orientation.signs (fun _ => false) box30378_2_gram15_left = true :=
  Tree.checkToFrom_split_eq box30378_2_gram16_run box30378_2_gram16_left_eq box30378_2_gram16_right_eq box30378_2_gram17_checked box30378_2_gram22_checked

private def box30378_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_2_gram15_right.bind (run row30378Orientation.signs 1 0xb087))).map Grid.toRows)
private def box30378_2_gram23_run0 : Option (Grid 12) := box30378_2_gram23_run0Rows.map Grid.ofRows
private theorem box30378_2_gram23_run0_eq : (box30378_2_gram15_right.bind (run row30378Orientation.signs 1 0xb087)) = box30378_2_gram23_run0 := by decide +kernel

private theorem box30378_2_gram23_run : box30378_2_gram15_right.bind (run row30378Orientation.signs 1 0xb087) = box30378_2_gram23_run0 :=
  box30378_2_gram23_run0_eq

def box30378_2_gram23 : Tree 12 := .close 1 0xb087
private theorem box30378_2_gram23_checked : box30378_2_gram23.checkToFrom row30378Orientation.signs (fun _ => false) box30378_2_gram15_right = true :=
  Tree.checkToFrom_close_eq box30378_2_gram23_run (by decide +kernel)

def box30378_2_gram15 : Tree 12 := .split 1 0x98b7 7 11 (43357639629511) box30378_2_gram16 box30378_2_gram23
private theorem box30378_2_gram15_checked : box30378_2_gram15.checkToFrom row30378Orientation.signs (fun _ => false) box30378_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box30378_2_gram15_run box30378_2_gram15_left_eq box30378_2_gram15_right_eq box30378_2_gram16_checked box30378_2_gram23_checked

def box30378_2_gram5 : Tree 12 := .split 0 0x0 7 8 (160840644466403) box30378_2_gram6 box30378_2_gram15
private theorem box30378_2_gram5_checked : box30378_2_gram5.checkToFrom row30378Orientation.signs (fun _ => false) box30378_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box30378_2_gram5_run box30378_2_gram5_left_eq box30378_2_gram5_right_eq box30378_2_gram6_checked box30378_2_gram15_checked

private def box30378_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_2_gram4_right.bind (run row30378Orientation.signs 28 0x976090ba70baa0b970b960a990b8a6b796b7a0b7a086b076b09397837083a0739073706297ba87bab7a9b398a9b798b7a6b7a3b7ba9772b6))).map Grid.toRows)
private def box30378_2_gram24_run0 : Option (Grid 12) := box30378_2_gram24_run0Rows.map Grid.ofRows
private theorem box30378_2_gram24_run0_eq : (box30378_2_gram4_right.bind (run row30378Orientation.signs 28 0x976090ba70baa0b970b960a990b8a6b796b7a0b7a086b076b09397837083a0739073706297ba87bab7a9b398a9b798b7a6b7a3b7ba9772b6)) = box30378_2_gram24_run0 := by decide +kernel

private theorem box30378_2_gram24_run : box30378_2_gram4_right.bind (run row30378Orientation.signs 28 0x976090ba70baa0b970b960a990b8a6b796b7a0b7a086b076b09397837083a0739073706297ba87bab7a9b398a9b798b7a6b7a3b7ba9772b6) = box30378_2_gram24_run0 :=
  box30378_2_gram24_run0_eq

def box30378_2_gram24 : Tree 12 := .close 28 0x976090ba70baa0b970b960a990b8a6b796b7a0b7a086b076b09397837083a0739073706297ba87bab7a9b398a9b798b7a6b7a3b7ba9772b6
private theorem box30378_2_gram24_checked : box30378_2_gram24.checkToFrom row30378Orientation.signs (fun _ => false) box30378_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box30378_2_gram24_run (by decide +kernel)

def box30378_2_gram4 : Tree 12 := .split 4 0xb7a9a9b7b7a9a9b7 7 11 (70961749335137) box30378_2_gram5 box30378_2_gram24
private theorem box30378_2_gram4_checked : box30378_2_gram4.checkToFrom row30378Orientation.signs (fun _ => false) box30378_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box30378_2_gram4_run box30378_2_gram4_left_eq box30378_2_gram4_right_eq box30378_2_gram5_checked box30378_2_gram24_checked

def box30378_2_gram0 : Tree 12 := .split 6 0x326075b9b796b286b3956082 7 8 (116785098073494) box30378_2_gram1 box30378_2_gram4
private theorem box30378_2_gram0_checked : box30378_2_gram0.checkToFrom row30378Orientation.signs (fun _ => false) box30378_2_start = true :=
  Tree.checkToFrom_split_eq box30378_2_gram0_run box30378_2_gram0_left_eq box30378_2_gram0_right_eq box30378_2_gram1_checked box30378_2_gram4_checked

def box30378_2 : CoherenceTree 12 := .box box30378_2_gram0

theorem box30378_2_checked : box30378_2.withAngles row30378Pattern row30378Orientation.signs row30378Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30378Pattern) (s := row30378Orientation.signs) (cuts := row30378Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box30378_2_gram0)
    box30378_2_start_eq box30378_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
