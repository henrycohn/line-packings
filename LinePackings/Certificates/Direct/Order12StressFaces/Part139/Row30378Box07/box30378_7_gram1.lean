module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30378Box07.Bounds

/-! # Gram checks for row 30378 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30378_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram0_left.bind (run row30378Orientation.signs 7 0x5093908687a998a7758370839873))).map Grid.toRows)
private def box30378_7_gram1_run0 : Option (Grid 12) := box30378_7_gram1_run0Rows.map Grid.ofRows
private theorem box30378_7_gram1_run0_eq : (box30378_7_gram0_left.bind (run row30378Orientation.signs 7 0x5093908687a998a7758370839873)) = box30378_7_gram1_run0 := by decide +kernel

private theorem box30378_7_gram1_run : box30378_7_gram0_left.bind (run row30378Orientation.signs 7 0x5093908687a998a7758370839873) = box30378_7_gram1_run0 :=
  box30378_7_gram1_run0_eq

private def box30378_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram1_run0 0 0 7 8 (85966375196867) false).map Grid.toRows)
private def box30378_7_gram1_left : Option (Grid 12) := box30378_7_gram1_leftRows.map Grid.ofRows
private theorem box30378_7_gram1_left_eq : splitChild? row30378Orientation.signs box30378_7_gram1_run0 0 0 7 8 (85966375196867) false = box30378_7_gram1_left := by decide +kernel

private def box30378_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram1_run0 0 0 7 8 (85966375196867) true).map Grid.toRows)
private def box30378_7_gram1_right : Option (Grid 12) := box30378_7_gram1_rightRows.map Grid.ofRows
private theorem box30378_7_gram1_right_eq : splitChild? row30378Orientation.signs box30378_7_gram1_run0 0 0 7 8 (85966375196867) true = box30378_7_gram1_right := by decide +kernel

private def box30378_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram1_left.bind (run row30378Orientation.signs 20 0xb076b785b093b783607370828762756270527280726063b9b3a975986598b39898a7a38770869873))).map Grid.toRows)
private def box30378_7_gram2_run0 : Option (Grid 12) := box30378_7_gram2_run0Rows.map Grid.ofRows
private theorem box30378_7_gram2_run0_eq : (box30378_7_gram1_left.bind (run row30378Orientation.signs 20 0xb076b785b093b783607370828762756270527280726063b9b3a975986598b39898a7a38770869873)) = box30378_7_gram2_run0 := by decide +kernel

private theorem box30378_7_gram2_run : box30378_7_gram1_left.bind (run row30378Orientation.signs 20 0xb076b785b093b783607370828762756270527280726063b9b3a975986598b39898a7a38770869873) = box30378_7_gram2_run0 :=
  box30378_7_gram2_run0_eq

def box30378_7_gram2 : Tree 12 := .close 20 0xb076b785b093b783607370828762756270527280726063b9b3a975986598b39898a7a38770869873
private theorem box30378_7_gram2_checked : box30378_7_gram2.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box30378_7_gram2_run (by decide +kernel)

private def box30378_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram1_right.bind (run row30378Orientation.signs 3 0x7260a3877086))).map Grid.toRows)
private def box30378_7_gram3_run0 : Option (Grid 12) := box30378_7_gram3_run0Rows.map Grid.ofRows
private theorem box30378_7_gram3_run0_eq : (box30378_7_gram1_right.bind (run row30378Orientation.signs 3 0x7260a3877086)) = box30378_7_gram3_run0 := by decide +kernel

private theorem box30378_7_gram3_run : box30378_7_gram1_right.bind (run row30378Orientation.signs 3 0x7260a3877086) = box30378_7_gram3_run0 :=
  box30378_7_gram3_run0_eq

private def box30378_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram3_run0 0 0 7 11 (57801714983490) false).map Grid.toRows)
private def box30378_7_gram3_left : Option (Grid 12) := box30378_7_gram3_leftRows.map Grid.ofRows
private theorem box30378_7_gram3_left_eq : splitChild? row30378Orientation.signs box30378_7_gram3_run0 0 0 7 11 (57801714983490) false = box30378_7_gram3_left := by decide +kernel

private def box30378_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram3_run0 0 0 7 11 (57801714983490) true).map Grid.toRows)
private def box30378_7_gram3_right : Option (Grid 12) := box30378_7_gram3_rightRows.map Grid.ofRows
private theorem box30378_7_gram3_right_eq : splitChild? row30378Orientation.signs box30378_7_gram3_run0 0 0 7 11 (57801714983490) true = box30378_7_gram3_right := by decide +kernel

private def box30378_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram3_left.bind (run row30378Orientation.signs 5 0x9086759898b796b775b6))).map Grid.toRows)
private def box30378_7_gram4_run0 : Option (Grid 12) := box30378_7_gram4_run0Rows.map Grid.ofRows
private theorem box30378_7_gram4_run0_eq : (box30378_7_gram3_left.bind (run row30378Orientation.signs 5 0x9086759898b796b775b6)) = box30378_7_gram4_run0 := by decide +kernel

private theorem box30378_7_gram4_run : box30378_7_gram3_left.bind (run row30378Orientation.signs 5 0x9086759898b796b775b6) = box30378_7_gram4_run0 :=
  box30378_7_gram4_run0_eq

private def box30378_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram4_run0 0 0 7 8 (104712739575215) false).map Grid.toRows)
private def box30378_7_gram4_left : Option (Grid 12) := box30378_7_gram4_leftRows.map Grid.ofRows
private theorem box30378_7_gram4_left_eq : splitChild? row30378Orientation.signs box30378_7_gram4_run0 0 0 7 8 (104712739575215) false = box30378_7_gram4_left := by decide +kernel

private def box30378_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram4_run0 0 0 7 8 (104712739575215) true).map Grid.toRows)
private def box30378_7_gram4_right : Option (Grid 12) := box30378_7_gram4_rightRows.map Grid.ofRows
private theorem box30378_7_gram4_right_eq : splitChild? row30378Orientation.signs box30378_7_gram4_run0 0 0 7 8 (104712739575215) true = box30378_7_gram4_right := by decide +kernel

private def box30378_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram4_left.bind (run row30378Orientation.signs 5 0x62877286827672b575b8))).map Grid.toRows)
private def box30378_7_gram5_run0 : Option (Grid 12) := box30378_7_gram5_run0Rows.map Grid.ofRows
private theorem box30378_7_gram5_run0_eq : (box30378_7_gram4_left.bind (run row30378Orientation.signs 5 0x62877286827672b575b8)) = box30378_7_gram5_run0 := by decide +kernel

private theorem box30378_7_gram5_run : box30378_7_gram4_left.bind (run row30378Orientation.signs 5 0x62877286827672b575b8) = box30378_7_gram5_run0 :=
  box30378_7_gram5_run0_eq

def box30378_7_gram5 : Tree 12 := .close 5 0x62877286827672b575b8
private theorem box30378_7_gram5_checked : box30378_7_gram5.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box30378_7_gram5_run (by decide +kernel)

private def box30378_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram4_right.bind (run row30378Orientation.signs 5 0x65b7a07375b8b3a7a387))).map Grid.toRows)
private def box30378_7_gram6_run0 : Option (Grid 12) := box30378_7_gram6_run0Rows.map Grid.ofRows
private theorem box30378_7_gram6_run0_eq : (box30378_7_gram4_right.bind (run row30378Orientation.signs 5 0x65b7a07375b8b3a7a387)) = box30378_7_gram6_run0 := by decide +kernel

private theorem box30378_7_gram6_run : box30378_7_gram4_right.bind (run row30378Orientation.signs 5 0x65b7a07375b8b3a7a387) = box30378_7_gram6_run0 :=
  box30378_7_gram6_run0_eq

private def box30378_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram6_run0 0 0 7 11 (39474158228135) false).map Grid.toRows)
private def box30378_7_gram6_left : Option (Grid 12) := box30378_7_gram6_leftRows.map Grid.ofRows
private theorem box30378_7_gram6_left_eq : splitChild? row30378Orientation.signs box30378_7_gram6_run0 0 0 7 11 (39474158228135) false = box30378_7_gram6_left := by decide +kernel

private def box30378_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30378Orientation.signs box30378_7_gram6_run0 0 0 7 11 (39474158228135) true).map Grid.toRows)
private def box30378_7_gram6_right : Option (Grid 12) := box30378_7_gram6_rightRows.map Grid.ofRows
private theorem box30378_7_gram6_right_eq : splitChild? row30378Orientation.signs box30378_7_gram6_run0 0 0 7 11 (39474158228135) true = box30378_7_gram6_right := by decide +kernel

private def box30378_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram6_left.bind (run row30378Orientation.signs 32 0x609898b796b7b78580939873759297526052968092809860923032a895b765b7a2b772869086b276a27672b5927550938073756260529680b28070b850b896b795b765b7b0879286927672b5b0935093978380737063985375b853b8709898b7a6b796b795b763b7b3a7ba87b38775b6b076))).map Grid.toRows)
private def box30378_7_gram7_run0 : Option (Grid 12) := box30378_7_gram7_run0Rows.map Grid.ofRows
private theorem box30378_7_gram7_run0_eq : (box30378_7_gram6_left.bind (run row30378Orientation.signs 32 0x609898b796b7b78580939873759297526052968092809860923032a895b765b7a2b772869086b276a27672b5927550938073756260529680b28070b850b896b795b765b7b0879286927672b5b0935093978380737063985375b853b8709898b7a6b796b795b763b7b3a7ba87b38775b6b076)) = box30378_7_gram7_run0 := by decide +kernel

private def box30378_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram7_run0.bind (run row30378Orientation.signs 25 0x609898b796b7b78580939873759297526052968092809860923032a895b765b7a2b772869086b276a27672b5927550938073))).map Grid.toRows)
private def box30378_7_gram7_run32 : Option (Grid 12) := box30378_7_gram7_run32Rows.map Grid.ofRows
private theorem box30378_7_gram7_run32_eq : (box30378_7_gram7_run0.bind (run row30378Orientation.signs 25 0x609898b796b7b78580939873759297526052968092809860923032a895b765b7a2b772869086b276a27672b5927550938073)) = box30378_7_gram7_run32 := by decide +kernel

private theorem box30378_7_gram7_run : box30378_7_gram6_left.bind (run row30378Orientation.signs 57 0x609898b796b7b78580939873759297526052968092809860923032a895b765b7a2b772869086b276a27672b5927550938073756260529680b28070b850b896b795b765b7b0879286927672b5b0935093978380737063985375b853b8709898b7a6b796b795b763b7b3a7ba87b38775b6b076) = box30378_7_gram7_run32 :=
  run_from_eq row30378Orientation.signs 32 25 0x609898b796b7b78580939873759297526052968092809860923032a895b765b7a2b772869086b276a27672b5927550938073756260529680b28070b850b896b795b765b7b0879286927672b5b0935093978380737063985375b853b8709898b7a6b796b795b763b7b3a7ba87b38775b6b076 box30378_7_gram7_run0_eq (box30378_7_gram7_run32_eq)

def box30378_7_gram7 : Tree 12 := .close 57 0x609898b796b7b78580939873759297526052968092809860923032a895b765b7a2b772869086b276a27672b5927550938073756260529680b28070b850b896b795b765b7b0879286927672b5b0935093978380737063985375b853b8709898b7a6b796b795b763b7b3a7ba87b38775b6b076
private theorem box30378_7_gram7_checked : box30378_7_gram7.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box30378_7_gram7_run (by decide +kernel)

private def box30378_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram6_right.bind (run row30378Orientation.signs 21 0x652060a950a896b765b7a5976597a68775b690a6a096a086975365a853a8a9b7a6b796b7a5b7ba8775b6))).map Grid.toRows)
private def box30378_7_gram8_run0 : Option (Grid 12) := box30378_7_gram8_run0Rows.map Grid.ofRows
private theorem box30378_7_gram8_run0_eq : (box30378_7_gram6_right.bind (run row30378Orientation.signs 21 0x652060a950a896b765b7a5976597a68775b690a6a096a086975365a853a8a9b7a6b796b7a5b7ba8775b6)) = box30378_7_gram8_run0 := by decide +kernel

private theorem box30378_7_gram8_run : box30378_7_gram6_right.bind (run row30378Orientation.signs 21 0x652060a950a896b765b7a5976597a68775b690a6a096a086975365a853a8a9b7a6b796b7a5b7ba8775b6) = box30378_7_gram8_run0 :=
  box30378_7_gram8_run0_eq

def box30378_7_gram8 : Tree 12 := .close 21 0x652060a950a896b765b7a5976597a68775b690a6a096a086975365a853a8a9b7a6b796b7a5b7ba8775b6
private theorem box30378_7_gram8_checked : box30378_7_gram8.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box30378_7_gram8_run (by decide +kernel)

def box30378_7_gram6 : Tree 12 := .split 5 0x65b7a07375b8b3a7a387 7 11 (39474158228135) box30378_7_gram7 box30378_7_gram8
private theorem box30378_7_gram6_checked : box30378_7_gram6.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box30378_7_gram6_run box30378_7_gram6_left_eq box30378_7_gram6_right_eq box30378_7_gram7_checked box30378_7_gram8_checked

def box30378_7_gram4 : Tree 12 := .split 5 0x9086759898b796b775b6 7 8 (104712739575215) box30378_7_gram5 box30378_7_gram6
private theorem box30378_7_gram4_checked : box30378_7_gram4.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box30378_7_gram4_run box30378_7_gram4_left_eq box30378_7_gram4_right_eq box30378_7_gram5_checked box30378_7_gram6_checked

private def box30378_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30378_7_gram3_right.bind (run row30378Orientation.signs 18 0x865282608620652065a960a9a5b8a6b796b7ba9790a6a086a07397bab7a9a9b7a6b796b7))).map Grid.toRows)
private def box30378_7_gram9_run0 : Option (Grid 12) := box30378_7_gram9_run0Rows.map Grid.ofRows
private theorem box30378_7_gram9_run0_eq : (box30378_7_gram3_right.bind (run row30378Orientation.signs 18 0x865282608620652065a960a9a5b8a6b796b7ba9790a6a086a07397bab7a9a9b7a6b796b7)) = box30378_7_gram9_run0 := by decide +kernel

private theorem box30378_7_gram9_run : box30378_7_gram3_right.bind (run row30378Orientation.signs 18 0x865282608620652065a960a9a5b8a6b796b7ba9790a6a086a07397bab7a9a9b7a6b796b7) = box30378_7_gram9_run0 :=
  box30378_7_gram9_run0_eq

def box30378_7_gram9 : Tree 12 := .close 18 0x865282608620652065a960a9a5b8a6b796b7ba9790a6a086a07397bab7a9a9b7a6b796b7
private theorem box30378_7_gram9_checked : box30378_7_gram9.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box30378_7_gram9_run (by decide +kernel)

def box30378_7_gram3 : Tree 12 := .split 3 0x7260a3877086 7 11 (57801714983490) box30378_7_gram4 box30378_7_gram9
private theorem box30378_7_gram3_checked : box30378_7_gram3.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box30378_7_gram3_run box30378_7_gram3_left_eq box30378_7_gram3_right_eq box30378_7_gram4_checked box30378_7_gram9_checked

def box30378_7_gram1 : Tree 12 := .split 7 0x5093908687a998a7758370839873 7 8 (85966375196867) box30378_7_gram2 box30378_7_gram3
theorem box30378_7_gram1_checked : box30378_7_gram1.checkToFrom row30378Orientation.signs (fun _ => false) box30378_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box30378_7_gram1_run box30378_7_gram1_left_eq box30378_7_gram1_right_eq box30378_7_gram2_checked box30378_7_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
