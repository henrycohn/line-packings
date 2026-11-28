module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part37.Row13233Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13233 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13233_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13233Pattern row13233Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box13233_7_start : Option (Grid 12) := box13233_7_startRows.map Grid.ofRows
private theorem box13233_7_start_eq : (some (angleStart row13233Pattern row13233Cuts (206373934487043, 206743370393976))) = box13233_7_start := by decide +kernel

private def box13233_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_7_start.bind (run row13233Orientation.signs 11 0x21303210b19721303210b791a9712130321091742130))).map Grid.toRows)
private def box13233_7_gram0_run0 : Option (Grid 12) := box13233_7_gram0_run0Rows.map Grid.ofRows
private theorem box13233_7_gram0_run0_eq : (box13233_7_start.bind (run row13233Orientation.signs 11 0x21303210b19721303210b791a9712130321091742130)) = box13233_7_gram0_run0 := by decide +kernel

private theorem box13233_7_gram0_run : box13233_7_start.bind (run row13233Orientation.signs 11 0x21303210b19721303210b791a9712130321091742130) = box13233_7_gram0_run0 :=
  box13233_7_gram0_run0_eq

private def box13233_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_7_gram0_run0 0 0 4 8 (112877928294564) false).map Grid.toRows)
private def box13233_7_gram0_left : Option (Grid 12) := box13233_7_gram0_leftRows.map Grid.ofRows
private theorem box13233_7_gram0_left_eq : splitChild? row13233Orientation.signs box13233_7_gram0_run0 0 0 4 8 (112877928294564) false = box13233_7_gram0_left := by decide +kernel

private def box13233_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_7_gram0_run0 0 0 4 8 (112877928294564) true).map Grid.toRows)
private def box13233_7_gram0_right : Option (Grid 12) := box13233_7_gram0_rightRows.map Grid.ofRows
private theorem box13233_7_gram0_right_eq : splitChild? row13233Orientation.signs box13233_7_gram0_run0 0 0 4 8 (112877928294564) true = box13233_7_gram0_right := by decide +kernel

private def box13233_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_7_gram0_left.bind (run row13233Orientation.signs 2 0x40314387))).map Grid.toRows)
private def box13233_7_gram1_run0 : Option (Grid 12) := box13233_7_gram1_run0Rows.map Grid.ofRows
private theorem box13233_7_gram1_run0_eq : (box13233_7_gram0_left.bind (run row13233Orientation.signs 2 0x40314387)) = box13233_7_gram1_run0 := by decide +kernel

private theorem box13233_7_gram1_run : box13233_7_gram0_left.bind (run row13233Orientation.signs 2 0x40314387) = box13233_7_gram1_run0 :=
  box13233_7_gram1_run0_eq

private def box13233_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_7_gram1_run0 0 0 8 10 (-98302829984771) false).map Grid.toRows)
private def box13233_7_gram1_left : Option (Grid 12) := box13233_7_gram1_leftRows.map Grid.ofRows
private theorem box13233_7_gram1_left_eq : splitChild? row13233Orientation.signs box13233_7_gram1_run0 0 0 8 10 (-98302829984771) false = box13233_7_gram1_left := by decide +kernel

private def box13233_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_7_gram1_run0 0 0 8 10 (-98302829984771) true).map Grid.toRows)
private def box13233_7_gram1_right : Option (Grid 12) := box13233_7_gram1_rightRows.map Grid.ofRows
private theorem box13233_7_gram1_right_eq : splitChild? row13233Orientation.signs box13233_7_gram1_run0 0 0 8 10 (-98302829984771) true = box13233_7_gram1_right := by decide +kernel

private def box13233_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_7_gram1_left.bind (run row13233Orientation.signs 1 0x83a7))).map Grid.toRows)
private def box13233_7_gram2_run0 : Option (Grid 12) := box13233_7_gram2_run0Rows.map Grid.ofRows
private theorem box13233_7_gram2_run0_eq : (box13233_7_gram1_left.bind (run row13233Orientation.signs 1 0x83a7)) = box13233_7_gram2_run0 := by decide +kernel

private theorem box13233_7_gram2_run : box13233_7_gram1_left.bind (run row13233Orientation.signs 1 0x83a7) = box13233_7_gram2_run0 :=
  box13233_7_gram2_run0_eq

def box13233_7_gram2 : Tree 12 := .close 1 0x83a7
private theorem box13233_7_gram2_checked : box13233_7_gram2.checkToFrom row13233Orientation.signs (fun _ => false) box13233_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box13233_7_gram2_run (by decide +kernel)

private def box13233_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_7_gram1_right.bind (run row13233Orientation.signs 9 0x431040314310403143104031431040314310))).map Grid.toRows)
private def box13233_7_gram3_run0 : Option (Grid 12) := box13233_7_gram3_run0Rows.map Grid.ofRows
private theorem box13233_7_gram3_run0_eq : (box13233_7_gram1_right.bind (run row13233Orientation.signs 9 0x431040314310403143104031431040314310)) = box13233_7_gram3_run0 := by decide +kernel

private theorem box13233_7_gram3_run : box13233_7_gram1_right.bind (run row13233Orientation.signs 9 0x431040314310403143104031431040314310) = box13233_7_gram3_run0 :=
  box13233_7_gram3_run0_eq

private def box13233_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_7_gram3_run0 0 0 4 8 (67012264883672) false).map Grid.toRows)
private def box13233_7_gram3_left : Option (Grid 12) := box13233_7_gram3_leftRows.map Grid.ofRows
private theorem box13233_7_gram3_left_eq : splitChild? row13233Orientation.signs box13233_7_gram3_run0 0 0 4 8 (67012264883672) false = box13233_7_gram3_left := by decide +kernel

private def box13233_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_7_gram3_run0 0 0 4 8 (67012264883672) true).map Grid.toRows)
private def box13233_7_gram3_right : Option (Grid 12) := box13233_7_gram3_rightRows.map Grid.ofRows
private theorem box13233_7_gram3_right_eq : splitChild? row13233Orientation.signs box13233_7_gram3_run0 0 0 4 8 (67012264883672) true = box13233_7_gram3_right := by decide +kernel

private def box13233_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_7_gram3_left.bind (run row13233Orientation.signs 6 0x874374304310708440314387))).map Grid.toRows)
private def box13233_7_gram4_run0 : Option (Grid 12) := box13233_7_gram4_run0Rows.map Grid.ofRows
private theorem box13233_7_gram4_run0_eq : (box13233_7_gram3_left.bind (run row13233Orientation.signs 6 0x874374304310708440314387)) = box13233_7_gram4_run0 := by decide +kernel

private theorem box13233_7_gram4_run : box13233_7_gram3_left.bind (run row13233Orientation.signs 6 0x874374304310708440314387) = box13233_7_gram4_run0 :=
  box13233_7_gram4_run0_eq

def box13233_7_gram4 : Tree 12 := .close 6 0x874374304310708440314387
private theorem box13233_7_gram4_checked : box13233_7_gram4.checkToFrom row13233Orientation.signs (fun _ => false) box13233_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box13233_7_gram4_run (by decide +kernel)

private def box13233_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_7_gram3_right.bind (run row13233Orientation.signs 15 0xb1a743877483b74140314310b1a7b7414031431040314310904140314387))).map Grid.toRows)
private def box13233_7_gram5_run0 : Option (Grid 12) := box13233_7_gram5_run0Rows.map Grid.ofRows
private theorem box13233_7_gram5_run0_eq : (box13233_7_gram3_right.bind (run row13233Orientation.signs 15 0xb1a743877483b74140314310b1a7b7414031431040314310904140314387)) = box13233_7_gram5_run0 := by decide +kernel

private theorem box13233_7_gram5_run : box13233_7_gram3_right.bind (run row13233Orientation.signs 15 0xb1a743877483b74140314310b1a7b7414031431040314310904140314387) = box13233_7_gram5_run0 :=
  box13233_7_gram5_run0_eq

private def box13233_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_7_gram5_run0 0 0 8 10 (-59724715728776) false).map Grid.toRows)
private def box13233_7_gram5_left : Option (Grid 12) := box13233_7_gram5_leftRows.map Grid.ofRows
private theorem box13233_7_gram5_left_eq : splitChild? row13233Orientation.signs box13233_7_gram5_run0 0 0 8 10 (-59724715728776) false = box13233_7_gram5_left := by decide +kernel

private def box13233_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_7_gram5_run0 0 0 8 10 (-59724715728776) true).map Grid.toRows)
private def box13233_7_gram5_right : Option (Grid 12) := box13233_7_gram5_rightRows.map Grid.ofRows
private theorem box13233_7_gram5_right_eq : splitChild? row13233Orientation.signs box13233_7_gram5_run0 0 0 8 10 (-59724715728776) true = box13233_7_gram5_right := by decide +kernel

private def box13233_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_7_gram5_left.bind (run row13233Orientation.signs 20 0xa3b8b3a8b8a7b7a4b3a47483b741431043bab3a7b1a7a387a187b8a474838143b741b34140314310))).map Grid.toRows)
private def box13233_7_gram6_run0 : Option (Grid 12) := box13233_7_gram6_run0Rows.map Grid.ofRows
private theorem box13233_7_gram6_run0_eq : (box13233_7_gram5_left.bind (run row13233Orientation.signs 20 0xa3b8b3a8b8a7b7a4b3a47483b741431043bab3a7b1a7a387a187b8a474838143b741b34140314310)) = box13233_7_gram6_run0 := by decide +kernel

private theorem box13233_7_gram6_run : box13233_7_gram5_left.bind (run row13233Orientation.signs 20 0xa3b8b3a8b8a7b7a4b3a47483b741431043bab3a7b1a7a387a187b8a474838143b741b34140314310) = box13233_7_gram6_run0 :=
  box13233_7_gram6_run0_eq

def box13233_7_gram6 : Tree 12 := .close 20 0xa3b8b3a8b8a7b7a4b3a47483b741431043bab3a7b1a7a387a187b8a474838143b741b34140314310
private theorem box13233_7_gram6_checked : box13233_7_gram6.checkToFrom row13233Orientation.signs (fun _ => false) box13233_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box13233_7_gram6_run (by decide +kernel)

private def box13233_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_7_gram5_right.bind (run row13233Orientation.signs 32 0x438774834031431040314310438774834031431043877483403143104031431043877483403143104387748340314310438781a37483814340314310a38743877483a04140314310))).map Grid.toRows)
private def box13233_7_gram7_run0 : Option (Grid 12) := box13233_7_gram7_run0Rows.map Grid.ofRows
private theorem box13233_7_gram7_run0_eq : (box13233_7_gram5_right.bind (run row13233Orientation.signs 32 0x438774834031431040314310438774834031431043877483403143104031431043877483403143104387748340314310438781a37483814340314310a38743877483a04140314310)) = box13233_7_gram7_run0 := by decide +kernel

private def box13233_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_7_gram7_run0.bind (run row13233Orientation.signs 4 0x4387748340314310))).map Grid.toRows)
private def box13233_7_gram7_run32 : Option (Grid 12) := box13233_7_gram7_run32Rows.map Grid.ofRows
private theorem box13233_7_gram7_run32_eq : (box13233_7_gram7_run0.bind (run row13233Orientation.signs 4 0x4387748340314310)) = box13233_7_gram7_run32 := by decide +kernel

private theorem box13233_7_gram7_run : box13233_7_gram5_right.bind (run row13233Orientation.signs 36 0x438774834031431040314310438774834031431043877483403143104031431043877483403143104387748340314310438781a37483814340314310a38743877483a04140314310) = box13233_7_gram7_run32 :=
  run_from_eq row13233Orientation.signs 32 4 0x438774834031431040314310438774834031431043877483403143104031431043877483403143104387748340314310438781a37483814340314310a38743877483a04140314310 box13233_7_gram7_run0_eq (box13233_7_gram7_run32_eq)

private def box13233_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_7_gram7_run32 0 0 4 8 (89945096589118) false).map Grid.toRows)
private def box13233_7_gram7_left : Option (Grid 12) := box13233_7_gram7_leftRows.map Grid.ofRows
private theorem box13233_7_gram7_left_eq : splitChild? row13233Orientation.signs box13233_7_gram7_run32 0 0 4 8 (89945096589118) false = box13233_7_gram7_left := by decide +kernel

private def box13233_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_7_gram7_run32 0 0 4 8 (89945096589118) true).map Grid.toRows)
private def box13233_7_gram7_right : Option (Grid 12) := box13233_7_gram7_rightRows.map Grid.ofRows
private theorem box13233_7_gram7_right_eq : splitChild? row13233Orientation.signs box13233_7_gram7_run32 0 0 4 8 (89945096589118) true = box13233_7_gram7_right := by decide +kernel

private def box13233_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_7_gram7_left.bind (run row13233Orientation.signs 3 0x304143877483))).map Grid.toRows)
private def box13233_7_gram8_run0 : Option (Grid 12) := box13233_7_gram8_run0Rows.map Grid.ofRows
private theorem box13233_7_gram8_run0_eq : (box13233_7_gram7_left.bind (run row13233Orientation.signs 3 0x304143877483)) = box13233_7_gram8_run0 := by decide +kernel

private theorem box13233_7_gram8_run : box13233_7_gram7_left.bind (run row13233Orientation.signs 3 0x304143877483) = box13233_7_gram8_run0 :=
  box13233_7_gram8_run0_eq

def box13233_7_gram8 : Tree 12 := .close 3 0x304143877483
private theorem box13233_7_gram8_checked : box13233_7_gram8.checkToFrom row13233Orientation.signs (fun _ => false) box13233_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box13233_7_gram8_run (by decide +kernel)

private def box13233_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_7_gram7_right.bind (run row13233Orientation.signs 32 0x807470434031849043104098438790a6a0b4a974a0747483807370434031431060b94387b09690847084748380434031431060b9b0a84387b9a4a984a084908474838043a971b041403143104387b8a49184748340314310))).map Grid.toRows)
private def box13233_7_gram9_run0 : Option (Grid 12) := box13233_7_gram9_run0Rows.map Grid.ofRows
private theorem box13233_7_gram9_run0_eq : (box13233_7_gram7_right.bind (run row13233Orientation.signs 32 0x807470434031849043104098438790a6a0b4a974a0747483807370434031431060b94387b09690847084748380434031431060b9b0a84387b9a4a984a084908474838043a971b041403143104387b8a49184748340314310)) = box13233_7_gram9_run0 := by decide +kernel

private def box13233_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_7_gram9_run0.bind (run row13233Orientation.signs 12 0x807470434031849043104098438790a6a0b4a974a0747483))).map Grid.toRows)
private def box13233_7_gram9_run32 : Option (Grid 12) := box13233_7_gram9_run32Rows.map Grid.ofRows
private theorem box13233_7_gram9_run32_eq : (box13233_7_gram9_run0.bind (run row13233Orientation.signs 12 0x807470434031849043104098438790a6a0b4a974a0747483)) = box13233_7_gram9_run32 := by decide +kernel

private theorem box13233_7_gram9_run : box13233_7_gram7_right.bind (run row13233Orientation.signs 44 0x807470434031849043104098438790a6a0b4a974a0747483807370434031431060b94387b09690847084748380434031431060b9b0a84387b9a4a984a084908474838043a971b041403143104387b8a49184748340314310) = box13233_7_gram9_run32 :=
  run_from_eq row13233Orientation.signs 32 12 0x807470434031849043104098438790a6a0b4a974a0747483807370434031431060b94387b09690847084748380434031431060b9b0a84387b9a4a984a084908474838043a971b041403143104387b8a49184748340314310 box13233_7_gram9_run0_eq (box13233_7_gram9_run32_eq)

def box13233_7_gram9 : Tree 12 := .close 44 0x807470434031849043104098438790a6a0b4a974a0747483807370434031431060b94387b09690847084748380434031431060b9b0a84387b9a4a984a084908474838043a971b041403143104387b8a49184748340314310
private theorem box13233_7_gram9_checked : box13233_7_gram9.checkToFrom row13233Orientation.signs (fun _ => false) box13233_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box13233_7_gram9_run (by decide +kernel)

def box13233_7_gram7 : Tree 12 := .split 36 0x438774834031431040314310438774834031431043877483403143104031431043877483403143104387748340314310438781a37483814340314310a38743877483a04140314310 4 8 (89945096589118) box13233_7_gram8 box13233_7_gram9
private theorem box13233_7_gram7_checked : box13233_7_gram7.checkToFrom row13233Orientation.signs (fun _ => false) box13233_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box13233_7_gram7_run box13233_7_gram7_left_eq box13233_7_gram7_right_eq box13233_7_gram8_checked box13233_7_gram9_checked

def box13233_7_gram5 : Tree 12 := .split 15 0xb1a743877483b74140314310b1a7b7414031431040314310904140314387 8 10 (-59724715728776) box13233_7_gram6 box13233_7_gram7
private theorem box13233_7_gram5_checked : box13233_7_gram5.checkToFrom row13233Orientation.signs (fun _ => false) box13233_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box13233_7_gram5_run box13233_7_gram5_left_eq box13233_7_gram5_right_eq box13233_7_gram6_checked box13233_7_gram7_checked

def box13233_7_gram3 : Tree 12 := .split 9 0x431040314310403143104031431040314310 4 8 (67012264883672) box13233_7_gram4 box13233_7_gram5
private theorem box13233_7_gram3_checked : box13233_7_gram3.checkToFrom row13233Orientation.signs (fun _ => false) box13233_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box13233_7_gram3_run box13233_7_gram3_left_eq box13233_7_gram3_right_eq box13233_7_gram4_checked box13233_7_gram5_checked

def box13233_7_gram1 : Tree 12 := .split 2 0x40314387 8 10 (-98302829984771) box13233_7_gram2 box13233_7_gram3
private theorem box13233_7_gram1_checked : box13233_7_gram1.checkToFrom row13233Orientation.signs (fun _ => false) box13233_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box13233_7_gram1_run box13233_7_gram1_left_eq box13233_7_gram1_right_eq box13233_7_gram2_checked box13233_7_gram3_checked

private def box13233_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_7_gram0_right.bind (run row13233Orientation.signs 14 0xb741b041b1a7b74184ba64a8b1a75487728551b481a4a8947584b741))).map Grid.toRows)
private def box13233_7_gram10_run0 : Option (Grid 12) := box13233_7_gram10_run0Rows.map Grid.ofRows
private theorem box13233_7_gram10_run0_eq : (box13233_7_gram0_right.bind (run row13233Orientation.signs 14 0xb741b041b1a7b74184ba64a8b1a75487728551b481a4a8947584b741)) = box13233_7_gram10_run0 := by decide +kernel

private theorem box13233_7_gram10_run : box13233_7_gram0_right.bind (run row13233Orientation.signs 14 0xb741b041b1a7b74184ba64a8b1a75487728551b481a4a8947584b741) = box13233_7_gram10_run0 :=
  box13233_7_gram10_run0_eq

private def box13233_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_7_gram10_run0 0 0 8 10 (-75489043125191) false).map Grid.toRows)
private def box13233_7_gram10_left : Option (Grid 12) := box13233_7_gram10_leftRows.map Grid.ofRows
private theorem box13233_7_gram10_left_eq : splitChild? row13233Orientation.signs box13233_7_gram10_run0 0 0 8 10 (-75489043125191) false = box13233_7_gram10_left := by decide +kernel

private def box13233_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_7_gram10_run0 0 0 8 10 (-75489043125191) true).map Grid.toRows)
private def box13233_7_gram10_right : Option (Grid 12) := box13233_7_gram10_rightRows.map Grid.ofRows
private theorem box13233_7_gram10_right_eq : splitChild? row13233Orientation.signs box13233_7_gram10_run0 0 0 8 10 (-75489043125191) true = box13233_7_gram10_right := by decide +kernel

private def box13233_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_7_gram10_left.bind (run row13233Orientation.signs 9 0x843184ba43b8b3a8b8a781a7a387b385b8a4))).map Grid.toRows)
private def box13233_7_gram11_run0 : Option (Grid 12) := box13233_7_gram11_run0Rows.map Grid.ofRows
private theorem box13233_7_gram11_run0_eq : (box13233_7_gram10_left.bind (run row13233Orientation.signs 9 0x843184ba43b8b3a8b8a781a7a387b385b8a4)) = box13233_7_gram11_run0 := by decide +kernel

private theorem box13233_7_gram11_run : box13233_7_gram10_left.bind (run row13233Orientation.signs 9 0x843184ba43b8b3a8b8a781a7a387b385b8a4) = box13233_7_gram11_run0 :=
  box13233_7_gram11_run0_eq

def box13233_7_gram11 : Tree 12 := .close 9 0x843184ba43b8b3a8b8a781a7a387b385b8a4
private theorem box13233_7_gram11_checked : box13233_7_gram11.checkToFrom row13233Orientation.signs (fun _ => false) box13233_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box13233_7_gram11_run (by decide +kernel)

private def box13233_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_7_gram10_right.bind (run row13233Orientation.signs 2 0x84baa387))).map Grid.toRows)
private def box13233_7_gram12_run0 : Option (Grid 12) := box13233_7_gram12_run0Rows.map Grid.ofRows
private theorem box13233_7_gram12_run0_eq : (box13233_7_gram10_right.bind (run row13233Orientation.signs 2 0x84baa387)) = box13233_7_gram12_run0 := by decide +kernel

private theorem box13233_7_gram12_run : box13233_7_gram10_right.bind (run row13233Orientation.signs 2 0x84baa387) = box13233_7_gram12_run0 :=
  box13233_7_gram12_run0_eq

private def box13233_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_7_gram12_run0 0 0 4 8 (143042926805554) false).map Grid.toRows)
private def box13233_7_gram12_left : Option (Grid 12) := box13233_7_gram12_leftRows.map Grid.ofRows
private theorem box13233_7_gram12_left_eq : splitChild? row13233Orientation.signs box13233_7_gram12_run0 0 0 4 8 (143042926805554) false = box13233_7_gram12_left := by decide +kernel

private def box13233_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_7_gram12_run0 0 0 4 8 (143042926805554) true).map Grid.toRows)
private def box13233_7_gram12_right : Option (Grid 12) := box13233_7_gram12_rightRows.map Grid.ofRows
private theorem box13233_7_gram12_right_eq : splitChild? row13233Orientation.signs box13233_7_gram12_run0 0 0 4 8 (143042926805554) true = box13233_7_gram12_right := by decide +kernel

private def box13233_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_7_gram12_left.bind (run row13233Orientation.signs 1 0x8694))).map Grid.toRows)
private def box13233_7_gram13_run0 : Option (Grid 12) := box13233_7_gram13_run0Rows.map Grid.ofRows
private theorem box13233_7_gram13_run0_eq : (box13233_7_gram12_left.bind (run row13233Orientation.signs 1 0x8694)) = box13233_7_gram13_run0 := by decide +kernel

private theorem box13233_7_gram13_run : box13233_7_gram12_left.bind (run row13233Orientation.signs 1 0x8694) = box13233_7_gram13_run0 :=
  box13233_7_gram13_run0_eq

private def box13233_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_7_gram13_run0 0 0 8 10 (-48317822298986) false).map Grid.toRows)
private def box13233_7_gram13_left : Option (Grid 12) := box13233_7_gram13_leftRows.map Grid.ofRows
private theorem box13233_7_gram13_left_eq : splitChild? row13233Orientation.signs box13233_7_gram13_run0 0 0 8 10 (-48317822298986) false = box13233_7_gram13_left := by decide +kernel

private def box13233_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_7_gram13_run0 0 0 8 10 (-48317822298986) true).map Grid.toRows)
private def box13233_7_gram13_right : Option (Grid 12) := box13233_7_gram13_rightRows.map Grid.ofRows
private theorem box13233_7_gram13_right_eq : splitChild? row13233Orientation.signs box13233_7_gram13_run0 0 0 8 10 (-48317822298986) true = box13233_7_gram13_right := by decide +kernel

private def box13233_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_7_gram13_left.bind (run row13233Orientation.signs 3 0xa831a38781a4))).map Grid.toRows)
private def box13233_7_gram14_run0 : Option (Grid 12) := box13233_7_gram14_run0Rows.map Grid.ofRows
private theorem box13233_7_gram14_run0_eq : (box13233_7_gram13_left.bind (run row13233Orientation.signs 3 0xa831a38781a4)) = box13233_7_gram14_run0 := by decide +kernel

private theorem box13233_7_gram14_run : box13233_7_gram13_left.bind (run row13233Orientation.signs 3 0xa831a38781a4) = box13233_7_gram14_run0 :=
  box13233_7_gram14_run0_eq

def box13233_7_gram14 : Tree 12 := .close 3 0xa831a38781a4
private theorem box13233_7_gram14_checked : box13233_7_gram14.checkToFrom row13233Orientation.signs (fun _ => false) box13233_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box13233_7_gram14_run (by decide +kernel)

private def box13233_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_7_gram13_right.bind (run row13233Orientation.signs 3 0xa387b385b8a4))).map Grid.toRows)
private def box13233_7_gram15_run0 : Option (Grid 12) := box13233_7_gram15_run0Rows.map Grid.ofRows
private theorem box13233_7_gram15_run0_eq : (box13233_7_gram13_right.bind (run row13233Orientation.signs 3 0xa387b385b8a4)) = box13233_7_gram15_run0 := by decide +kernel

private theorem box13233_7_gram15_run : box13233_7_gram13_right.bind (run row13233Orientation.signs 3 0xa387b385b8a4) = box13233_7_gram15_run0 :=
  box13233_7_gram15_run0_eq

private def box13233_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_7_gram15_run0 0 0 4 8 (127960427550059) false).map Grid.toRows)
private def box13233_7_gram15_left : Option (Grid 12) := box13233_7_gram15_leftRows.map Grid.ofRows
private theorem box13233_7_gram15_left_eq : splitChild? row13233Orientation.signs box13233_7_gram15_run0 0 0 4 8 (127960427550059) false = box13233_7_gram15_left := by decide +kernel

private def box13233_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_7_gram15_run0 0 0 4 8 (127960427550059) true).map Grid.toRows)
private def box13233_7_gram15_right : Option (Grid 12) := box13233_7_gram15_rightRows.map Grid.ofRows
private theorem box13233_7_gram15_right_eq : splitChild? row13233Orientation.signs box13233_7_gram15_run0 0 0 4 8 (127960427550059) true = box13233_7_gram15_right := by decide +kernel

private def box13233_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_7_gram15_left.bind (run row13233Orientation.signs 32 0x42ba42a6a296429692b3b253b34132a0a940431090a6a296a096a086a0b4b19493849084608492a1a0819271403172304310b09691849084708140314310b0a8608481a38143403143a8a3844310403143104031431040314310a084a0414031431064a8a29692869031403186b9b3a8438792a6b9a4b8a4a9849384))).map Grid.toRows)
private def box13233_7_gram16_run0 : Option (Grid 12) := box13233_7_gram16_run0Rows.map Grid.ofRows
private theorem box13233_7_gram16_run0_eq : (box13233_7_gram15_left.bind (run row13233Orientation.signs 32 0x42ba42a6a296429692b3b253b34132a0a940431090a6a296a096a086a0b4b19493849084608492a1a0819271403172304310b09691849084708140314310b0a8608481a38143403143a8a3844310403143104031431040314310a084a0414031431064a8a29692869031403186b9b3a8438792a6b9a4b8a4a9849384)) = box13233_7_gram16_run0 := by decide +kernel

private def box13233_7_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_7_gram16_run0.bind (run row13233Orientation.signs 30 0x42ba42a6a296429692b3b253b34132a0a940431090a6a296a096a086a0b4b19493849084608492a1a0819271403172304310b0969184908470814031))).map Grid.toRows)
private def box13233_7_gram16_run32 : Option (Grid 12) := box13233_7_gram16_run32Rows.map Grid.ofRows
private theorem box13233_7_gram16_run32_eq : (box13233_7_gram16_run0.bind (run row13233Orientation.signs 30 0x42ba42a6a296429692b3b253b34132a0a940431090a6a296a096a086a0b4b19493849084608492a1a0819271403172304310b0969184908470814031)) = box13233_7_gram16_run32 := by decide +kernel

private theorem box13233_7_gram16_run : box13233_7_gram15_left.bind (run row13233Orientation.signs 62 0x42ba42a6a296429692b3b253b34132a0a940431090a6a296a096a086a0b4b19493849084608492a1a0819271403172304310b09691849084708140314310b0a8608481a38143403143a8a3844310403143104031431040314310a084a0414031431064a8a29692869031403186b9b3a8438792a6b9a4b8a4a9849384) = box13233_7_gram16_run32 :=
  run_from_eq row13233Orientation.signs 32 30 0x42ba42a6a296429692b3b253b34132a0a940431090a6a296a096a086a0b4b19493849084608492a1a0819271403172304310b09691849084708140314310b0a8608481a38143403143a8a3844310403143104031431040314310a084a0414031431064a8a29692869031403186b9b3a8438792a6b9a4b8a4a9849384 box13233_7_gram16_run0_eq (box13233_7_gram16_run32_eq)

def box13233_7_gram16 : Tree 12 := .close 62 0x42ba42a6a296429692b3b253b34132a0a940431090a6a296a096a086a0b4b19493849084608492a1a0819271403172304310b09691849084708140314310b0a8608481a38143403143a8a3844310403143104031431040314310a084a0414031431064a8a29692869031403186b9b3a8438792a6b9a4b8a4a9849384
private theorem box13233_7_gram16_checked : box13233_7_gram16.checkToFrom row13233Orientation.signs (fun _ => false) box13233_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box13233_7_gram16_run (by decide +kernel)

private def box13233_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_7_gram15_right.bind (run row13233Orientation.signs 32 0xb296a296a0864385728592b382a321a380a3b1935483b253b352b341a0314031a32132a02130a3104310b1a7b296a296a031403192a032a0a130a31090a6a2969286a0864385938490845483403182a0431060a8a0b4a03140314310a084a04140314310a2969286b086438554834031431086b9b6a840314310438554834031431086b9403143104031431092a64385b9a4a98490414031a9b8b3a8548743874385b8a4))).map Grid.toRows)
private def box13233_7_gram17_run0 : Option (Grid 12) := box13233_7_gram17_run0Rows.map Grid.ofRows
private theorem box13233_7_gram17_run0_eq : (box13233_7_gram15_right.bind (run row13233Orientation.signs 32 0xb296a296a0864385728592b382a321a380a3b1935483b253b352b341a0314031a32132a02130a3104310b1a7b296a296a031403192a032a0a130a31090a6a2969286a0864385938490845483403182a0431060a8a0b4a03140314310a084a04140314310a2969286b086438554834031431086b9b6a840314310438554834031431086b9403143104031431092a64385b9a4a98490414031a9b8b3a8548743874385b8a4)) = box13233_7_gram17_run0 := by decide +kernel

private def box13233_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_7_gram17_run0.bind (run row13233Orientation.signs 32 0xb296a296a0864385728592b382a321a380a3b1935483b253b352b341a0314031a32132a02130a3104310b1a7b296a296a031403192a032a0a130a31090a6a2969286a0864385938490845483403182a0431060a8a0b4a03140314310a084a04140314310))).map Grid.toRows)
private def box13233_7_gram17_run32 : Option (Grid 12) := box13233_7_gram17_run32Rows.map Grid.ofRows
private theorem box13233_7_gram17_run32_eq : (box13233_7_gram17_run0.bind (run row13233Orientation.signs 32 0xb296a296a0864385728592b382a321a380a3b1935483b253b352b341a0314031a32132a02130a3104310b1a7b296a296a031403192a032a0a130a31090a6a2969286a0864385938490845483403182a0431060a8a0b4a03140314310a084a04140314310)) = box13233_7_gram17_run32 := by decide +kernel

private def box13233_7_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_7_gram17_run32.bind (run row13233Orientation.signs 18 0xb296a296a0864385728592b382a321a380a3b1935483b253b352b341a0314031a32132a0))).map Grid.toRows)
private def box13233_7_gram17_run64 : Option (Grid 12) := box13233_7_gram17_run64Rows.map Grid.ofRows
private theorem box13233_7_gram17_run64_eq : (box13233_7_gram17_run32.bind (run row13233Orientation.signs 18 0xb296a296a0864385728592b382a321a380a3b1935483b253b352b341a0314031a32132a0)) = box13233_7_gram17_run64 := by decide +kernel

private theorem box13233_7_gram17_run : box13233_7_gram15_right.bind (run row13233Orientation.signs 82 0xb296a296a0864385728592b382a321a380a3b1935483b253b352b341a0314031a32132a02130a3104310b1a7b296a296a031403192a032a0a130a31090a6a2969286a0864385938490845483403182a0431060a8a0b4a03140314310a084a04140314310a2969286b086438554834031431086b9b6a840314310438554834031431086b9403143104031431092a64385b9a4a98490414031a9b8b3a8548743874385b8a4) = box13233_7_gram17_run64 :=
  run_from_eq row13233Orientation.signs 32 50 0xb296a296a0864385728592b382a321a380a3b1935483b253b352b341a0314031a32132a02130a3104310b1a7b296a296a031403192a032a0a130a31090a6a2969286a0864385938490845483403182a0431060a8a0b4a03140314310a084a04140314310a2969286b086438554834031431086b9b6a840314310438554834031431086b9403143104031431092a64385b9a4a98490414031a9b8b3a8548743874385b8a4 box13233_7_gram17_run0_eq (run_from_eq row13233Orientation.signs 32 18 0xb296a296a0864385728592b382a321a380a3b1935483b253b352b341a0314031a32132a02130a3104310b1a7b296a296a031403192a032a0a130a31090a6a2969286a0864385938490845483403182a0431060a8a0b4a03140314310a084a04140314310 box13233_7_gram17_run32_eq (box13233_7_gram17_run64_eq))

private def box13233_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_7_gram17_run64 0 0 8 10 (-34732211885883) false).map Grid.toRows)
private def box13233_7_gram17_left : Option (Grid 12) := box13233_7_gram17_leftRows.map Grid.ofRows
private theorem box13233_7_gram17_left_eq : splitChild? row13233Orientation.signs box13233_7_gram17_run64 0 0 8 10 (-34732211885883) false = box13233_7_gram17_left := by decide +kernel

private def box13233_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13233Orientation.signs box13233_7_gram17_run64 0 0 8 10 (-34732211885883) true).map Grid.toRows)
private def box13233_7_gram17_right : Option (Grid 12) := box13233_7_gram17_rightRows.map Grid.ofRows
private theorem box13233_7_gram17_right_eq : splitChild? row13233Orientation.signs box13233_7_gram17_run64 0 0 8 10 (-34732211885883) true = box13233_7_gram17_right := by decide +kernel

private def box13233_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_7_gram17_left.bind (run row13233Orientation.signs 13 0x21b3b193b25393b29172b35272a132a1b341a130213043103210))).map Grid.toRows)
private def box13233_7_gram18_run0 : Option (Grid 12) := box13233_7_gram18_run0Rows.map Grid.ofRows
private theorem box13233_7_gram18_run0_eq : (box13233_7_gram17_left.bind (run row13233Orientation.signs 13 0x21b3b193b25393b29172b35272a132a1b341a130213043103210)) = box13233_7_gram18_run0 := by decide +kernel

private theorem box13233_7_gram18_run : box13233_7_gram17_left.bind (run row13233Orientation.signs 13 0x21b3b193b25393b29172b35272a132a1b341a130213043103210) = box13233_7_gram18_run0 :=
  box13233_7_gram18_run0_eq

def box13233_7_gram18 : Tree 12 := .close 13 0x21b3b193b25393b29172b35272a132a1b341a130213043103210
private theorem box13233_7_gram18_checked : box13233_7_gram18.checkToFrom row13233Orientation.signs (fun _ => false) box13233_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box13233_7_gram18_run (by decide +kernel)

private def box13233_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_7_gram17_right.bind (run row13233Orientation.signs 13 0x21b3b193b25393b29172b35272a132a1b341a130213043103210))).map Grid.toRows)
private def box13233_7_gram19_run0 : Option (Grid 12) := box13233_7_gram19_run0Rows.map Grid.ofRows
private theorem box13233_7_gram19_run0_eq : (box13233_7_gram17_right.bind (run row13233Orientation.signs 13 0x21b3b193b25393b29172b35272a132a1b341a130213043103210)) = box13233_7_gram19_run0 := by decide +kernel

private theorem box13233_7_gram19_run : box13233_7_gram17_right.bind (run row13233Orientation.signs 13 0x21b3b193b25393b29172b35272a132a1b341a130213043103210) = box13233_7_gram19_run0 :=
  box13233_7_gram19_run0_eq

def box13233_7_gram19 : Tree 12 := .close 13 0x21b3b193b25393b29172b35272a132a1b341a130213043103210
private theorem box13233_7_gram19_checked : box13233_7_gram19.checkToFrom row13233Orientation.signs (fun _ => false) box13233_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box13233_7_gram19_run (by decide +kernel)

def box13233_7_gram17 : Tree 12 := .split 82 0xb296a296a0864385728592b382a321a380a3b1935483b253b352b341a0314031a32132a02130a3104310b1a7b296a296a031403192a032a0a130a31090a6a2969286a0864385938490845483403182a0431060a8a0b4a03140314310a084a04140314310a2969286b086438554834031431086b9b6a840314310438554834031431086b9403143104031431092a64385b9a4a98490414031a9b8b3a8548743874385b8a4 8 10 (-34732211885883) box13233_7_gram18 box13233_7_gram19
private theorem box13233_7_gram17_checked : box13233_7_gram17.checkToFrom row13233Orientation.signs (fun _ => false) box13233_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box13233_7_gram17_run box13233_7_gram17_left_eq box13233_7_gram17_right_eq box13233_7_gram18_checked box13233_7_gram19_checked

def box13233_7_gram15 : Tree 12 := .split 3 0xa387b385b8a4 4 8 (127960427550059) box13233_7_gram16 box13233_7_gram17
private theorem box13233_7_gram15_checked : box13233_7_gram15.checkToFrom row13233Orientation.signs (fun _ => false) box13233_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box13233_7_gram15_run box13233_7_gram15_left_eq box13233_7_gram15_right_eq box13233_7_gram16_checked box13233_7_gram17_checked

def box13233_7_gram13 : Tree 12 := .split 1 0x8694 8 10 (-48317822298986) box13233_7_gram14 box13233_7_gram15
private theorem box13233_7_gram13_checked : box13233_7_gram13.checkToFrom row13233Orientation.signs (fun _ => false) box13233_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box13233_7_gram13_run box13233_7_gram13_left_eq box13233_7_gram13_right_eq box13233_7_gram14_checked box13233_7_gram15_checked

private def box13233_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_7_gram12_right.bind (run row13233Orientation.signs 32 0x90848043906292714031849021304310321060b9219790a643857285a0b49184908460848254a05481a35483718384538143b04380435043a9714251b3414031431054ba51a751874385a5b4b1a491845483a183718381434031431043859031403186b95487538743874385b8a481a4a58475849384))).map Grid.toRows)
private def box13233_7_gram20_run0 : Option (Grid 12) := box13233_7_gram20_run0Rows.map Grid.ofRows
private theorem box13233_7_gram20_run0_eq : (box13233_7_gram12_right.bind (run row13233Orientation.signs 32 0x90848043906292714031849021304310321060b9219790a643857285a0b49184908460848254a05481a35483718384538143b04380435043a9714251b3414031431054ba51a751874385a5b4b1a491845483a183718381434031431043859031403186b95487538743874385b8a481a4a58475849384)) = box13233_7_gram20_run0 := by decide +kernel

private def box13233_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13233_7_gram20_run0.bind (run row13233Orientation.signs 27 0x90848043906292714031849021304310321060b9219790a643857285a0b49184908460848254a05481a35483718384538143b0438043))).map Grid.toRows)
private def box13233_7_gram20_run32 : Option (Grid 12) := box13233_7_gram20_run32Rows.map Grid.ofRows
private theorem box13233_7_gram20_run32_eq : (box13233_7_gram20_run0.bind (run row13233Orientation.signs 27 0x90848043906292714031849021304310321060b9219790a643857285a0b49184908460848254a05481a35483718384538143b0438043)) = box13233_7_gram20_run32 := by decide +kernel

private theorem box13233_7_gram20_run : box13233_7_gram12_right.bind (run row13233Orientation.signs 59 0x90848043906292714031849021304310321060b9219790a643857285a0b49184908460848254a05481a35483718384538143b04380435043a9714251b3414031431054ba51a751874385a5b4b1a491845483a183718381434031431043859031403186b95487538743874385b8a481a4a58475849384) = box13233_7_gram20_run32 :=
  run_from_eq row13233Orientation.signs 32 27 0x90848043906292714031849021304310321060b9219790a643857285a0b49184908460848254a05481a35483718384538143b04380435043a9714251b3414031431054ba51a751874385a5b4b1a491845483a183718381434031431043859031403186b95487538743874385b8a481a4a58475849384 box13233_7_gram20_run0_eq (box13233_7_gram20_run32_eq)

def box13233_7_gram20 : Tree 12 := .close 59 0x90848043906292714031849021304310321060b9219790a643857285a0b49184908460848254a05481a35483718384538143b04380435043a9714251b3414031431054ba51a751874385a5b4b1a491845483a183718381434031431043859031403186b95487538743874385b8a481a4a58475849384
private theorem box13233_7_gram20_checked : box13233_7_gram20.checkToFrom row13233Orientation.signs (fun _ => false) box13233_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box13233_7_gram20_run (by decide +kernel)

def box13233_7_gram12 : Tree 12 := .split 2 0x84baa387 4 8 (143042926805554) box13233_7_gram13 box13233_7_gram20
private theorem box13233_7_gram12_checked : box13233_7_gram12.checkToFrom row13233Orientation.signs (fun _ => false) box13233_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box13233_7_gram12_run box13233_7_gram12_left_eq box13233_7_gram12_right_eq box13233_7_gram13_checked box13233_7_gram20_checked

def box13233_7_gram10 : Tree 12 := .split 14 0xb741b041b1a7b74184ba64a8b1a75487728551b481a4a8947584b741 8 10 (-75489043125191) box13233_7_gram11 box13233_7_gram12
private theorem box13233_7_gram10_checked : box13233_7_gram10.checkToFrom row13233Orientation.signs (fun _ => false) box13233_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box13233_7_gram10_run box13233_7_gram10_left_eq box13233_7_gram10_right_eq box13233_7_gram11_checked box13233_7_gram12_checked

def box13233_7_gram0 : Tree 12 := .split 11 0x21303210b19721303210b791a9712130321091742130 4 8 (112877928294564) box13233_7_gram1 box13233_7_gram10
private theorem box13233_7_gram0_checked : box13233_7_gram0.checkToFrom row13233Orientation.signs (fun _ => false) box13233_7_start = true :=
  Tree.checkToFrom_split_eq box13233_7_gram0_run box13233_7_gram0_left_eq box13233_7_gram0_right_eq box13233_7_gram1_checked box13233_7_gram10_checked

def box13233_7 : CoherenceTree 12 := .box box13233_7_gram0

theorem box13233_7_checked : box13233_7.withAngles row13233Pattern row13233Orientation.signs row13233Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13233Pattern) (s := row13233Orientation.signs) (cuts := row13233Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box13233_7_gram0)
    box13233_7_start_eq box13233_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
