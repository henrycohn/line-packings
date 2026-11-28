module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12898 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12898_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12898Pattern row12898Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box12898_8_start : Option (Grid 12) := box12898_8_startRows.map Grid.ofRows
private theorem box12898_8_start_eq : (some (angleStart row12898Pattern row12898Cuts (206743370393976, 207112806300908))) = box12898_8_start := by decide +kernel

private def box12898_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_start.bind (run row12898Orientation.signs 8 0x2130906260323260a94260323260b295))).map Grid.toRows)
private def box12898_8_gram0_run0 : Option (Grid 12) := box12898_8_gram0_run0Rows.map Grid.ofRows
private theorem box12898_8_gram0_run0_eq : (box12898_8_start.bind (run row12898Orientation.signs 8 0x2130906260323260a94260323260b295)) = box12898_8_gram0_run0 := by decide +kernel

private theorem box12898_8_gram0_run : box12898_8_start.bind (run row12898Orientation.signs 8 0x2130906260323260a94260323260b295) = box12898_8_gram0_run0 :=
  box12898_8_gram0_run0_eq

private def box12898_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram0_run0 0 0 6 7 (114671920349500) false).map Grid.toRows)
private def box12898_8_gram0_left : Option (Grid 12) := box12898_8_gram0_leftRows.map Grid.ofRows
private theorem box12898_8_gram0_left_eq : splitChild? row12898Orientation.signs box12898_8_gram0_run0 0 0 6 7 (114671920349500) false = box12898_8_gram0_left := by decide +kernel

private def box12898_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram0_run0 0 0 6 7 (114671920349500) true).map Grid.toRows)
private def box12898_8_gram0_right : Option (Grid 12) := box12898_8_gram0_rightRows.map Grid.ofRows
private theorem box12898_8_gram0_right_eq : splitChild? row12898Orientation.signs box12898_8_gram0_run0 0 0 6 7 (114671920349500) true = box12898_8_gram0_right := by decide +kernel

private theorem box12898_8_gram1_run : box12898_8_gram0_left.bind (run row12898Orientation.signs 0 0x0) = box12898_8_gram0_left :=
  run_from_zero row12898Orientation.signs 0 box12898_8_gram0_left

private def box12898_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram0_left 0 0 7 8 (120345657927845) false).map Grid.toRows)
private def box12898_8_gram1_left : Option (Grid 12) := box12898_8_gram1_leftRows.map Grid.ofRows
private theorem box12898_8_gram1_left_eq : splitChild? row12898Orientation.signs box12898_8_gram0_left 0 0 7 8 (120345657927845) false = box12898_8_gram1_left := by decide +kernel

private def box12898_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram0_left 0 0 7 8 (120345657927845) true).map Grid.toRows)
private def box12898_8_gram1_right : Option (Grid 12) := box12898_8_gram1_rightRows.map Grid.ofRows
private theorem box12898_8_gram1_right_eq : splitChild? row12898Orientation.signs box12898_8_gram0_left 0 0 7 8 (120345657927845) true = box12898_8_gram1_right := by decide +kernel

private def box12898_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram1_left.bind (run row12898Orientation.signs 3 0x97b870838173))).map Grid.toRows)
private def box12898_8_gram2_run0 : Option (Grid 12) := box12898_8_gram2_run0Rows.map Grid.ofRows
private theorem box12898_8_gram2_run0_eq : (box12898_8_gram1_left.bind (run row12898Orientation.signs 3 0x97b870838173)) = box12898_8_gram2_run0 := by decide +kernel

private theorem box12898_8_gram2_run : box12898_8_gram1_left.bind (run row12898Orientation.signs 3 0x97b870838173) = box12898_8_gram2_run0 :=
  box12898_8_gram2_run0_eq

private def box12898_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram2_run0 0 0 6 7 (68451477373796) false).map Grid.toRows)
private def box12898_8_gram2_left : Option (Grid 12) := box12898_8_gram2_leftRows.map Grid.ofRows
private theorem box12898_8_gram2_left_eq : splitChild? row12898Orientation.signs box12898_8_gram2_run0 0 0 6 7 (68451477373796) false = box12898_8_gram2_left := by decide +kernel

private def box12898_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram2_run0 0 0 6 7 (68451477373796) true).map Grid.toRows)
private def box12898_8_gram2_right : Option (Grid 12) := box12898_8_gram2_rightRows.map Grid.ofRows
private theorem box12898_8_gram2_right_eq : splitChild? row12898Orientation.signs box12898_8_gram2_run0 0 0 6 7 (68451477373796) true = box12898_8_gram2_right := by decide +kernel

private theorem box12898_8_gram3_run : box12898_8_gram2_left.bind (run row12898Orientation.signs 0 0x0) = box12898_8_gram2_left :=
  run_from_zero row12898Orientation.signs 0 box12898_8_gram2_left

private def box12898_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram2_left 0 0 7 8 (80712991099824) false).map Grid.toRows)
private def box12898_8_gram3_left : Option (Grid 12) := box12898_8_gram3_leftRows.map Grid.ofRows
private theorem box12898_8_gram3_left_eq : splitChild? row12898Orientation.signs box12898_8_gram2_left 0 0 7 8 (80712991099824) false = box12898_8_gram3_left := by decide +kernel

private def box12898_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram2_left 0 0 7 8 (80712991099824) true).map Grid.toRows)
private def box12898_8_gram3_right : Option (Grid 12) := box12898_8_gram3_rightRows.map Grid.ofRows
private theorem box12898_8_gram3_right_eq : splitChild? row12898Orientation.signs box12898_8_gram2_left 0 0 7 8 (80712991099824) true = box12898_8_gram3_right := by decide +kernel

private def box12898_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram3_left.bind (run row12898Orientation.signs 5 0xa87171a881a7a1878173))).map Grid.toRows)
private def box12898_8_gram4_run0 : Option (Grid 12) := box12898_8_gram4_run0Rows.map Grid.ofRows
private theorem box12898_8_gram4_run0_eq : (box12898_8_gram3_left.bind (run row12898Orientation.signs 5 0xa87171a881a7a1878173)) = box12898_8_gram4_run0 := by decide +kernel

private theorem box12898_8_gram4_run : box12898_8_gram3_left.bind (run row12898Orientation.signs 5 0xa87171a881a7a1878173) = box12898_8_gram4_run0 :=
  box12898_8_gram4_run0_eq

def box12898_8_gram4 : Tree 12 := .close 5 0xa87171a881a7a1878173
private theorem box12898_8_gram4_checked : box12898_8_gram4.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box12898_8_gram4_run (by decide +kernel)

private def box12898_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram3_right.bind (run row12898Orientation.signs 1 0xb387))).map Grid.toRows)
private def box12898_8_gram5_run0 : Option (Grid 12) := box12898_8_gram5_run0Rows.map Grid.ofRows
private theorem box12898_8_gram5_run0_eq : (box12898_8_gram3_right.bind (run row12898Orientation.signs 1 0xb387)) = box12898_8_gram5_run0 := by decide +kernel

private theorem box12898_8_gram5_run : box12898_8_gram3_right.bind (run row12898Orientation.signs 1 0xb387) = box12898_8_gram5_run0 :=
  box12898_8_gram5_run0_eq

private def box12898_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram5_run0 0 0 6 7 (45341255885944) false).map Grid.toRows)
private def box12898_8_gram5_left : Option (Grid 12) := box12898_8_gram5_leftRows.map Grid.ofRows
private theorem box12898_8_gram5_left_eq : splitChild? row12898Orientation.signs box12898_8_gram5_run0 0 0 6 7 (45341255885944) false = box12898_8_gram5_left := by decide +kernel

private def box12898_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram5_run0 0 0 6 7 (45341255885944) true).map Grid.toRows)
private def box12898_8_gram5_right : Option (Grid 12) := box12898_8_gram5_rightRows.map Grid.ofRows
private theorem box12898_8_gram5_right_eq : splitChild? row12898Orientation.signs box12898_8_gram5_run0 0 0 6 7 (45341255885944) true = box12898_8_gram5_right := by decide +kernel

private def box12898_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram5_left.bind (run row12898Orientation.signs 1 0xb673))).map Grid.toRows)
private def box12898_8_gram6_run0 : Option (Grid 12) := box12898_8_gram6_run0Rows.map Grid.ofRows
private theorem box12898_8_gram6_run0_eq : (box12898_8_gram5_left.bind (run row12898Orientation.signs 1 0xb673)) = box12898_8_gram6_run0 := by decide +kernel

private theorem box12898_8_gram6_run : box12898_8_gram5_left.bind (run row12898Orientation.signs 1 0xb673) = box12898_8_gram6_run0 :=
  box12898_8_gram6_run0_eq

private def box12898_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram6_run0 0 0 7 8 (100529324513834) false).map Grid.toRows)
private def box12898_8_gram6_left : Option (Grid 12) := box12898_8_gram6_leftRows.map Grid.ofRows
private theorem box12898_8_gram6_left_eq : splitChild? row12898Orientation.signs box12898_8_gram6_run0 0 0 7 8 (100529324513834) false = box12898_8_gram6_left := by decide +kernel

private def box12898_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram6_run0 0 0 7 8 (100529324513834) true).map Grid.toRows)
private def box12898_8_gram6_right : Option (Grid 12) := box12898_8_gram6_rightRows.map Grid.ofRows
private theorem box12898_8_gram6_right_eq : splitChild? row12898Orientation.signs box12898_8_gram6_run0 0 0 7 8 (100529324513834) true = box12898_8_gram6_right := by decide +kernel

private def box12898_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram6_left.bind (run row12898Orientation.signs 20 0x321032b882762176b2738273726372b12130321021b971a881a76187b18371837263619881a7b387))).map Grid.toRows)
private def box12898_8_gram7_run0 : Option (Grid 12) := box12898_8_gram7_run0Rows.map Grid.ofRows
private theorem box12898_8_gram7_run0_eq : (box12898_8_gram6_left.bind (run row12898Orientation.signs 20 0x321032b882762176b2738273726372b12130321021b971a881a76187b18371837263619881a7b387)) = box12898_8_gram7_run0 := by decide +kernel

private theorem box12898_8_gram7_run : box12898_8_gram6_left.bind (run row12898Orientation.signs 20 0x321032b882762176b2738273726372b12130321021b971a881a76187b18371837263619881a7b387) = box12898_8_gram7_run0 :=
  box12898_8_gram7_run0_eq

def box12898_8_gram7 : Tree 12 := .close 20 0x321032b882762176b2738273726372b12130321021b971a881a76187b18371837263619881a7b387
private theorem box12898_8_gram7_checked : box12898_8_gram7.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box12898_8_gram7_run (by decide +kernel)

private def box12898_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram6_right.bind (run row12898Orientation.signs 32 0xb92121b0b170b13070b821b7b1837183b07372637063b0626032b271326081302130321021b963b872b860b882b68276b1837183b67380737263b1637063b062603291b0817032606130213063b860b89076b183b673b07380736073b1638163706390b2b06260323260613063b860879076b673b07380736073706363b8b687b3879786))).map Grid.toRows)
private def box12898_8_gram8_run0 : Option (Grid 12) := box12898_8_gram8_run0Rows.map Grid.ofRows
private theorem box12898_8_gram8_run0_eq : (box12898_8_gram6_right.bind (run row12898Orientation.signs 32 0xb92121b0b170b13070b821b7b1837183b07372637063b0626032b271326081302130321021b963b872b860b882b68276b1837183b67380737263b1637063b062603291b0817032606130213063b860b89076b183b673b07380736073b1638163706390b2b06260323260613063b860879076b673b07380736073706363b8b687b3879786)) = box12898_8_gram8_run0 := by decide +kernel

private def box12898_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram8_run0.bind (run row12898Orientation.signs 32 0xb92121b0b170b13070b821b7b1837183b07372637063b0626032b271326081302130321021b963b872b860b882b68276b1837183b67380737263b1637063b062603291b0))).map Grid.toRows)
private def box12898_8_gram8_run32 : Option (Grid 12) := box12898_8_gram8_run32Rows.map Grid.ofRows
private theorem box12898_8_gram8_run32_eq : (box12898_8_gram8_run0.bind (run row12898Orientation.signs 32 0xb92121b0b170b13070b821b7b1837183b07372637063b0626032b271326081302130321021b963b872b860b882b68276b1837183b67380737263b1637063b062603291b0)) = box12898_8_gram8_run32 := by decide +kernel

private def box12898_8_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram8_run32.bind (run row12898Orientation.signs 2 0xb92121b0))).map Grid.toRows)
private def box12898_8_gram8_run64 : Option (Grid 12) := box12898_8_gram8_run64Rows.map Grid.ofRows
private theorem box12898_8_gram8_run64_eq : (box12898_8_gram8_run32.bind (run row12898Orientation.signs 2 0xb92121b0)) = box12898_8_gram8_run64 := by decide +kernel

private theorem box12898_8_gram8_run : box12898_8_gram6_right.bind (run row12898Orientation.signs 66 0xb92121b0b170b13070b821b7b1837183b07372637063b0626032b271326081302130321021b963b872b860b882b68276b1837183b67380737263b1637063b062603291b0817032606130213063b860b89076b183b673b07380736073b1638163706390b2b06260323260613063b860879076b673b07380736073706363b8b687b3879786) = box12898_8_gram8_run64 :=
  run_from_eq row12898Orientation.signs 32 34 0xb92121b0b170b13070b821b7b1837183b07372637063b0626032b271326081302130321021b963b872b860b882b68276b1837183b67380737263b1637063b062603291b0817032606130213063b860b89076b183b673b07380736073b1638163706390b2b06260323260613063b860879076b673b07380736073706363b8b687b3879786 box12898_8_gram8_run0_eq (run_from_eq row12898Orientation.signs 32 2 0xb92121b0b170b13070b821b7b1837183b07372637063b0626032b271326081302130321021b963b872b860b882b68276b1837183b67380737263b1637063b062603291b0 box12898_8_gram8_run32_eq (box12898_8_gram8_run64_eq))

def box12898_8_gram8 : Tree 12 := .close 66 0xb92121b0b170b13070b821b7b1837183b07372637063b0626032b271326081302130321021b963b872b860b882b68276b1837183b67380737263b1637063b062603291b0817032606130213063b860b89076b183b673b07380736073b1638163706390b2b06260323260613063b860879076b673b07380736073706363b8b687b3879786
private theorem box12898_8_gram8_checked : box12898_8_gram8.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box12898_8_gram8_run (by decide +kernel)

def box12898_8_gram6 : Tree 12 := .split 1 0xb673 7 8 (100529324513834) box12898_8_gram7 box12898_8_gram8
private theorem box12898_8_gram6_checked : box12898_8_gram6.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box12898_8_gram6_run box12898_8_gram6_left_eq box12898_8_gram6_right_eq box12898_8_gram7_checked box12898_8_gram8_checked

private theorem box12898_8_gram9_run : box12898_8_gram5_right.bind (run row12898Orientation.signs 0 0x0) = box12898_8_gram5_right :=
  run_from_zero row12898Orientation.signs 0 box12898_8_gram5_right

private def box12898_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram5_right 0 0 7 8 (100529324513834) false).map Grid.toRows)
private def box12898_8_gram9_left : Option (Grid 12) := box12898_8_gram9_leftRows.map Grid.ofRows
private theorem box12898_8_gram9_left_eq : splitChild? row12898Orientation.signs box12898_8_gram5_right 0 0 7 8 (100529324513834) false = box12898_8_gram9_left := by decide +kernel

private def box12898_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram5_right 0 0 7 8 (100529324513834) true).map Grid.toRows)
private def box12898_8_gram9_right : Option (Grid 12) := box12898_8_gram9_rightRows.map Grid.ofRows
private theorem box12898_8_gram9_right_eq : splitChild? row12898Orientation.signs box12898_8_gram5_right 0 0 7 8 (100529324513834) true = box12898_8_gram9_right := by decide +kernel

private def box12898_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram9_left.bind (run row12898Orientation.signs 4 0x71a881a7a187a876))).map Grid.toRows)
private def box12898_8_gram10_run0 : Option (Grid 12) := box12898_8_gram10_run0Rows.map Grid.ofRows
private theorem box12898_8_gram10_run0_eq : (box12898_8_gram9_left.bind (run row12898Orientation.signs 4 0x71a881a7a187a876)) = box12898_8_gram10_run0 := by decide +kernel

private theorem box12898_8_gram10_run : box12898_8_gram9_left.bind (run row12898Orientation.signs 4 0x71a881a7a187a876) = box12898_8_gram10_run0 :=
  box12898_8_gram10_run0_eq

def box12898_8_gram10 : Tree 12 := .close 4 0x71a881a7a187a876
private theorem box12898_8_gram10_checked : box12898_8_gram10.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box12898_8_gram10_run (by decide +kernel)

private def box12898_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram9_right.bind (run row12898Orientation.signs 3 0x91b2b183b387))).map Grid.toRows)
private def box12898_8_gram11_run0 : Option (Grid 12) := box12898_8_gram11_run0Rows.map Grid.ofRows
private theorem box12898_8_gram11_run0_eq : (box12898_8_gram9_right.bind (run row12898Orientation.signs 3 0x91b2b183b387)) = box12898_8_gram11_run0 := by decide +kernel

private theorem box12898_8_gram11_run : box12898_8_gram9_right.bind (run row12898Orientation.signs 3 0x91b2b183b387) = box12898_8_gram11_run0 :=
  box12898_8_gram11_run0_eq

private def box12898_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram11_run0 0 0 6 7 (56896366629870) false).map Grid.toRows)
private def box12898_8_gram11_left : Option (Grid 12) := box12898_8_gram11_leftRows.map Grid.ofRows
private theorem box12898_8_gram11_left_eq : splitChild? row12898Orientation.signs box12898_8_gram11_run0 0 0 6 7 (56896366629870) false = box12898_8_gram11_left := by decide +kernel

private def box12898_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram11_run0 0 0 6 7 (56896366629870) true).map Grid.toRows)
private def box12898_8_gram11_right : Option (Grid 12) := box12898_8_gram11_rightRows.map Grid.ofRows
private theorem box12898_8_gram11_right_eq : splitChild? row12898Orientation.signs box12898_8_gram11_run0 0 0 6 7 (56896366629870) true = box12898_8_gram11_right := by decide +kernel

private def box12898_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram11_left.bind (run row12898Orientation.signs 5 0xa83181a7a387a876a376))).map Grid.toRows)
private def box12898_8_gram12_run0 : Option (Grid 12) := box12898_8_gram12_run0Rows.map Grid.ofRows
private theorem box12898_8_gram12_run0_eq : (box12898_8_gram11_left.bind (run row12898Orientation.signs 5 0xa83181a7a387a876a376)) = box12898_8_gram12_run0 := by decide +kernel

private theorem box12898_8_gram12_run : box12898_8_gram11_left.bind (run row12898Orientation.signs 5 0xa83181a7a387a876a376) = box12898_8_gram12_run0 :=
  box12898_8_gram12_run0_eq

def box12898_8_gram12 : Tree 12 := .close 5 0xa83181a7a387a876a376
private theorem box12898_8_gram12_checked : box12898_8_gram12.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box12898_8_gram12_run (by decide +kernel)

private def box12898_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram11_right.bind (run row12898Orientation.signs 26 0x312021767263321072b961a797a6217671837263a942a230321021b96198b18781a39783a031613093b7a387638797a6a376a076))).map Grid.toRows)
private def box12898_8_gram13_run0 : Option (Grid 12) := box12898_8_gram13_run0Rows.map Grid.ofRows
private theorem box12898_8_gram13_run0_eq : (box12898_8_gram11_right.bind (run row12898Orientation.signs 26 0x312021767263321072b961a797a6217671837263a942a230321021b96198b18781a39783a031613093b7a387638797a6a376a076)) = box12898_8_gram13_run0 := by decide +kernel

private theorem box12898_8_gram13_run : box12898_8_gram11_right.bind (run row12898Orientation.signs 26 0x312021767263321072b961a797a6217671837263a942a230321021b96198b18781a39783a031613093b7a387638797a6a376a076) = box12898_8_gram13_run0 :=
  box12898_8_gram13_run0_eq

def box12898_8_gram13 : Tree 12 := .close 26 0x312021767263321072b961a797a6217671837263a942a230321021b96198b18781a39783a031613093b7a387638797a6a376a076
private theorem box12898_8_gram13_checked : box12898_8_gram13.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box12898_8_gram13_run (by decide +kernel)

def box12898_8_gram11 : Tree 12 := .split 3 0x91b2b183b387 6 7 (56896366629870) box12898_8_gram12 box12898_8_gram13
private theorem box12898_8_gram11_checked : box12898_8_gram11.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box12898_8_gram11_run box12898_8_gram11_left_eq box12898_8_gram11_right_eq box12898_8_gram12_checked box12898_8_gram13_checked

def box12898_8_gram9 : Tree 12 := .split 0 0x0 7 8 (100529324513834) box12898_8_gram10 box12898_8_gram11
private theorem box12898_8_gram9_checked : box12898_8_gram9.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box12898_8_gram9_run box12898_8_gram9_left_eq box12898_8_gram9_right_eq box12898_8_gram10_checked box12898_8_gram11_checked

def box12898_8_gram5 : Tree 12 := .split 1 0xb387 6 7 (45341255885944) box12898_8_gram6 box12898_8_gram9
private theorem box12898_8_gram5_checked : box12898_8_gram5.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box12898_8_gram5_run box12898_8_gram5_left_eq box12898_8_gram5_right_eq box12898_8_gram6_checked box12898_8_gram9_checked

def box12898_8_gram3 : Tree 12 := .split 0 0x0 7 8 (80712991099824) box12898_8_gram4 box12898_8_gram5
private theorem box12898_8_gram3_checked : box12898_8_gram3.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box12898_8_gram3_run box12898_8_gram3_left_eq box12898_8_gram3_right_eq box12898_8_gram4_checked box12898_8_gram5_checked

private def box12898_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram2_right.bind (run row12898Orientation.signs 2 0x61737263))).map Grid.toRows)
private def box12898_8_gram14_run0 : Option (Grid 12) := box12898_8_gram14_run0Rows.map Grid.ofRows
private theorem box12898_8_gram14_run0_eq : (box12898_8_gram2_right.bind (run row12898Orientation.signs 2 0x61737263)) = box12898_8_gram14_run0 := by decide +kernel

private theorem box12898_8_gram14_run : box12898_8_gram2_right.bind (run row12898Orientation.signs 2 0x61737263) = box12898_8_gram14_run0 :=
  box12898_8_gram14_run0_eq

private def box12898_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram14_run0 0 0 7 8 (80712991099824) false).map Grid.toRows)
private def box12898_8_gram14_left : Option (Grid 12) := box12898_8_gram14_leftRows.map Grid.ofRows
private theorem box12898_8_gram14_left_eq : splitChild? row12898Orientation.signs box12898_8_gram14_run0 0 0 7 8 (80712991099824) false = box12898_8_gram14_left := by decide +kernel

private def box12898_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram14_run0 0 0 7 8 (80712991099824) true).map Grid.toRows)
private def box12898_8_gram14_right : Option (Grid 12) := box12898_8_gram14_rightRows.map Grid.ofRows
private theorem box12898_8_gram14_right_eq : splitChild? row12898Orientation.signs box12898_8_gram14_run0 0 0 7 8 (80712991099824) true = box12898_8_gram14_right := by decide +kernel

private def box12898_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram14_left.bind (run row12898Orientation.signs 5 0xa87171a881a7a1878173))).map Grid.toRows)
private def box12898_8_gram15_run0 : Option (Grid 12) := box12898_8_gram15_run0Rows.map Grid.ofRows
private theorem box12898_8_gram15_run0_eq : (box12898_8_gram14_left.bind (run row12898Orientation.signs 5 0xa87171a881a7a1878173)) = box12898_8_gram15_run0 := by decide +kernel

private theorem box12898_8_gram15_run : box12898_8_gram14_left.bind (run row12898Orientation.signs 5 0xa87171a881a7a1878173) = box12898_8_gram15_run0 :=
  box12898_8_gram15_run0_eq

def box12898_8_gram15 : Tree 12 := .close 5 0xa87171a881a7a1878173
private theorem box12898_8_gram15_checked : box12898_8_gram15.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box12898_8_gram15_run (by decide +kernel)

private def box12898_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram14_right.bind (run row12898Orientation.signs 1 0xb387))).map Grid.toRows)
private def box12898_8_gram16_run0 : Option (Grid 12) := box12898_8_gram16_run0Rows.map Grid.ofRows
private theorem box12898_8_gram16_run0_eq : (box12898_8_gram14_right.bind (run row12898Orientation.signs 1 0xb387)) = box12898_8_gram16_run0 := by decide +kernel

private theorem box12898_8_gram16_run : box12898_8_gram14_right.bind (run row12898Orientation.signs 1 0xb387) = box12898_8_gram16_run0 :=
  box12898_8_gram16_run0_eq

private def box12898_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram16_run0 0 0 6 7 (91561698861648) false).map Grid.toRows)
private def box12898_8_gram16_left : Option (Grid 12) := box12898_8_gram16_leftRows.map Grid.ofRows
private theorem box12898_8_gram16_left_eq : splitChild? row12898Orientation.signs box12898_8_gram16_run0 0 0 6 7 (91561698861648) false = box12898_8_gram16_left := by decide +kernel

private def box12898_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram16_run0 0 0 6 7 (91561698861648) true).map Grid.toRows)
private def box12898_8_gram16_right : Option (Grid 12) := box12898_8_gram16_rightRows.map Grid.ofRows
private theorem box12898_8_gram16_right_eq : splitChild? row12898Orientation.signs box12898_8_gram16_run0 0 0 6 7 (91561698861648) true = box12898_8_gram16_right := by decide +kernel

private def box12898_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram16_left.bind (run row12898Orientation.signs 19 0x632121306120321021767263603232102176726332102176603161a7619891b2b18381a3a376))).map Grid.toRows)
private def box12898_8_gram17_run0 : Option (Grid 12) := box12898_8_gram17_run0Rows.map Grid.ofRows
private theorem box12898_8_gram17_run0_eq : (box12898_8_gram16_left.bind (run row12898Orientation.signs 19 0x632121306120321021767263603232102176726332102176603161a7619891b2b18381a3a376)) = box12898_8_gram17_run0 := by decide +kernel

private theorem box12898_8_gram17_run : box12898_8_gram16_left.bind (run row12898Orientation.signs 19 0x632121306120321021767263603232102176726332102176603161a7619891b2b18381a3a376) = box12898_8_gram17_run0 :=
  box12898_8_gram17_run0_eq

def box12898_8_gram17 : Tree 12 := .close 19 0x632121306120321021767263603232102176726332102176603161a7619891b2b18381a3a376
private theorem box12898_8_gram17_checked : box12898_8_gram17.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box12898_8_gram17_run (by decide +kernel)

private def box12898_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram16_right.bind (run row12898Orientation.signs 4 0xb18381a3a3766173))).map Grid.toRows)
private def box12898_8_gram18_run0 : Option (Grid 12) := box12898_8_gram18_run0Rows.map Grid.ofRows
private theorem box12898_8_gram18_run0_eq : (box12898_8_gram16_right.bind (run row12898Orientation.signs 4 0xb18381a3a3766173)) = box12898_8_gram18_run0 := by decide +kernel

private theorem box12898_8_gram18_run : box12898_8_gram16_right.bind (run row12898Orientation.signs 4 0xb18381a3a3766173) = box12898_8_gram18_run0 :=
  box12898_8_gram18_run0_eq

private def box12898_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram18_run0 0 0 7 8 (100529324513834) false).map Grid.toRows)
private def box12898_8_gram18_left : Option (Grid 12) := box12898_8_gram18_leftRows.map Grid.ofRows
private theorem box12898_8_gram18_left_eq : splitChild? row12898Orientation.signs box12898_8_gram18_run0 0 0 7 8 (100529324513834) false = box12898_8_gram18_left := by decide +kernel

private def box12898_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram18_run0 0 0 7 8 (100529324513834) true).map Grid.toRows)
private def box12898_8_gram18_right : Option (Grid 12) := box12898_8_gram18_rightRows.map Grid.ofRows
private theorem box12898_8_gram18_right_eq : splitChild? row12898Orientation.signs box12898_8_gram18_run0 0 0 7 8 (100529324513834) true = box12898_8_gram18_right := by decide +kernel

private def box12898_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram18_left.bind (run row12898Orientation.signs 4 0x81a7a1877183a871))).map Grid.toRows)
private def box12898_8_gram19_run0 : Option (Grid 12) := box12898_8_gram19_run0Rows.map Grid.ofRows
private theorem box12898_8_gram19_run0_eq : (box12898_8_gram18_left.bind (run row12898Orientation.signs 4 0x81a7a1877183a871)) = box12898_8_gram19_run0 := by decide +kernel

private theorem box12898_8_gram19_run : box12898_8_gram18_left.bind (run row12898Orientation.signs 4 0x81a7a1877183a871) = box12898_8_gram19_run0 :=
  box12898_8_gram19_run0_eq

def box12898_8_gram19 : Tree 12 := .close 4 0x81a7a1877183a871
private theorem box12898_8_gram19_checked : box12898_8_gram19.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box12898_8_gram19_run (by decide +kernel)

private def box12898_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram18_right.bind (run row12898Orientation.signs 23 0xb261b621b1602130321021b961a7918797a6a9839783b183b0737081603171a8619893b681a391b2b687b387a387))).map Grid.toRows)
private def box12898_8_gram20_run0 : Option (Grid 12) := box12898_8_gram20_run0Rows.map Grid.ofRows
private theorem box12898_8_gram20_run0_eq : (box12898_8_gram18_right.bind (run row12898Orientation.signs 23 0xb261b621b1602130321021b961a7918797a6a9839783b183b0737081603171a8619893b681a391b2b687b387a387)) = box12898_8_gram20_run0 := by decide +kernel

private theorem box12898_8_gram20_run : box12898_8_gram18_right.bind (run row12898Orientation.signs 23 0xb261b621b1602130321021b961a7918797a6a9839783b183b0737081603171a8619893b681a391b2b687b387a387) = box12898_8_gram20_run0 :=
  box12898_8_gram20_run0_eq

def box12898_8_gram20 : Tree 12 := .close 23 0xb261b621b1602130321021b961a7918797a6a9839783b183b0737081603171a8619893b681a391b2b687b387a387
private theorem box12898_8_gram20_checked : box12898_8_gram20.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box12898_8_gram20_run (by decide +kernel)

def box12898_8_gram18 : Tree 12 := .split 4 0xb18381a3a3766173 7 8 (100529324513834) box12898_8_gram19 box12898_8_gram20
private theorem box12898_8_gram18_checked : box12898_8_gram18.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box12898_8_gram18_run box12898_8_gram18_left_eq box12898_8_gram18_right_eq box12898_8_gram19_checked box12898_8_gram20_checked

def box12898_8_gram16 : Tree 12 := .split 1 0xb387 6 7 (91561698861648) box12898_8_gram17 box12898_8_gram18
private theorem box12898_8_gram16_checked : box12898_8_gram16.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box12898_8_gram16_run box12898_8_gram16_left_eq box12898_8_gram16_right_eq box12898_8_gram17_checked box12898_8_gram18_checked

def box12898_8_gram14 : Tree 12 := .split 2 0x61737263 7 8 (80712991099824) box12898_8_gram15 box12898_8_gram16
private theorem box12898_8_gram14_checked : box12898_8_gram14.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box12898_8_gram14_run box12898_8_gram14_left_eq box12898_8_gram14_right_eq box12898_8_gram15_checked box12898_8_gram16_checked

def box12898_8_gram2 : Tree 12 := .split 3 0x97b870838173 6 7 (68451477373796) box12898_8_gram3 box12898_8_gram14
private theorem box12898_8_gram2_checked : box12898_8_gram2.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box12898_8_gram2_run box12898_8_gram2_left_eq box12898_8_gram2_right_eq box12898_8_gram3_checked box12898_8_gram14_checked

private theorem box12898_8_gram21_run : box12898_8_gram1_right.bind (run row12898Orientation.signs 0 0x0) = box12898_8_gram1_right :=
  run_from_zero row12898Orientation.signs 0 box12898_8_gram1_right

private def box12898_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram1_right 0 0 6 7 (68451477373796) false).map Grid.toRows)
private def box12898_8_gram21_left : Option (Grid 12) := box12898_8_gram21_leftRows.map Grid.ofRows
private theorem box12898_8_gram21_left_eq : splitChild? row12898Orientation.signs box12898_8_gram1_right 0 0 6 7 (68451477373796) false = box12898_8_gram21_left := by decide +kernel

private def box12898_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram1_right 0 0 6 7 (68451477373796) true).map Grid.toRows)
private def box12898_8_gram21_right : Option (Grid 12) := box12898_8_gram21_rightRows.map Grid.ofRows
private theorem box12898_8_gram21_right_eq : splitChild? row12898Orientation.signs box12898_8_gram1_right 0 0 6 7 (68451477373796) true = box12898_8_gram21_right := by decide +kernel

private theorem box12898_8_gram22_run : box12898_8_gram21_left.bind (run row12898Orientation.signs 0 0x0) = box12898_8_gram21_left :=
  run_from_zero row12898Orientation.signs 0 box12898_8_gram21_left

private def box12898_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram21_left 0 0 7 8 (163729232114376) false).map Grid.toRows)
private def box12898_8_gram22_left : Option (Grid 12) := box12898_8_gram22_leftRows.map Grid.ofRows
private theorem box12898_8_gram22_left_eq : splitChild? row12898Orientation.signs box12898_8_gram21_left 0 0 7 8 (163729232114376) false = box12898_8_gram22_left := by decide +kernel

private def box12898_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram21_left 0 0 7 8 (163729232114376) true).map Grid.toRows)
private def box12898_8_gram22_right : Option (Grid 12) := box12898_8_gram22_rightRows.map Grid.ofRows
private theorem box12898_8_gram22_right_eq : splitChild? row12898Orientation.signs box12898_8_gram21_left 0 0 7 8 (163729232114376) true = box12898_8_gram22_right := by decide +kernel

private def box12898_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram22_left.bind (run row12898Orientation.signs 1 0x8173))).map Grid.toRows)
private def box12898_8_gram23_run0 : Option (Grid 12) := box12898_8_gram23_run0Rows.map Grid.ofRows
private theorem box12898_8_gram23_run0_eq : (box12898_8_gram22_left.bind (run row12898Orientation.signs 1 0x8173)) = box12898_8_gram23_run0 := by decide +kernel

private theorem box12898_8_gram23_run : box12898_8_gram22_left.bind (run row12898Orientation.signs 1 0x8173) = box12898_8_gram23_run0 :=
  box12898_8_gram23_run0_eq

private def box12898_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram23_run0 0 0 6 7 (45341255885944) false).map Grid.toRows)
private def box12898_8_gram23_left : Option (Grid 12) := box12898_8_gram23_leftRows.map Grid.ofRows
private theorem box12898_8_gram23_left_eq : splitChild? row12898Orientation.signs box12898_8_gram23_run0 0 0 6 7 (45341255885944) false = box12898_8_gram23_left := by decide +kernel

private def box12898_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram23_run0 0 0 6 7 (45341255885944) true).map Grid.toRows)
private def box12898_8_gram23_right : Option (Grid 12) := box12898_8_gram23_rightRows.map Grid.ofRows
private theorem box12898_8_gram23_right_eq : splitChild? row12898Orientation.signs box12898_8_gram23_run0 0 0 6 7 (45341255885944) true = box12898_8_gram23_right := by decide +kernel

private def box12898_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram23_left.bind (run row12898Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12898_8_gram24_run0 : Option (Grid 12) := box12898_8_gram24_run0Rows.map Grid.ofRows
private theorem box12898_8_gram24_run0_eq : (box12898_8_gram23_left.bind (run row12898Orientation.signs 1 0x7263)) = box12898_8_gram24_run0 := by decide +kernel

private theorem box12898_8_gram24_run : box12898_8_gram23_left.bind (run row12898Orientation.signs 1 0x7263) = box12898_8_gram24_run0 :=
  box12898_8_gram24_run0_eq

private def box12898_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram24_run0 0 0 7 8 (142037445021110) false).map Grid.toRows)
private def box12898_8_gram24_left : Option (Grid 12) := box12898_8_gram24_leftRows.map Grid.ofRows
private theorem box12898_8_gram24_left_eq : splitChild? row12898Orientation.signs box12898_8_gram24_run0 0 0 7 8 (142037445021110) false = box12898_8_gram24_left := by decide +kernel

private def box12898_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram24_run0 0 0 7 8 (142037445021110) true).map Grid.toRows)
private def box12898_8_gram24_right : Option (Grid 12) := box12898_8_gram24_rightRows.map Grid.ofRows
private theorem box12898_8_gram24_right_eq : splitChild? row12898Orientation.signs box12898_8_gram24_run0 0 0 7 8 (142037445021110) true = box12898_8_gram24_right := by decide +kernel

private def box12898_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram24_left.bind (run row12898Orientation.signs 4 0x9786978393b8b387))).map Grid.toRows)
private def box12898_8_gram25_run0 : Option (Grid 12) := box12898_8_gram25_run0Rows.map Grid.ofRows
private theorem box12898_8_gram25_run0_eq : (box12898_8_gram24_left.bind (run row12898Orientation.signs 4 0x9786978393b8b387)) = box12898_8_gram25_run0 := by decide +kernel

private theorem box12898_8_gram25_run : box12898_8_gram24_left.bind (run row12898Orientation.signs 4 0x9786978393b8b387) = box12898_8_gram25_run0 :=
  box12898_8_gram25_run0_eq

private def box12898_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram25_run0 0 0 6 7 (33786145142018) false).map Grid.toRows)
private def box12898_8_gram25_left : Option (Grid 12) := box12898_8_gram25_leftRows.map Grid.ofRows
private theorem box12898_8_gram25_left_eq : splitChild? row12898Orientation.signs box12898_8_gram25_run0 0 0 6 7 (33786145142018) false = box12898_8_gram25_left := by decide +kernel

private def box12898_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram25_run0 0 0 6 7 (33786145142018) true).map Grid.toRows)
private def box12898_8_gram25_right : Option (Grid 12) := box12898_8_gram25_rightRows.map Grid.ofRows
private theorem box12898_8_gram25_right_eq : splitChild? row12898Orientation.signs box12898_8_gram25_run0 0 0 6 7 (33786145142018) true = box12898_8_gram25_right := by decide +kernel

private def box12898_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram25_left.bind (run row12898Orientation.signs 21 0x219792767183726381636172972161302130321063b8219732767295b673726375b963b8b6879786b673))).map Grid.toRows)
private def box12898_8_gram26_run0 : Option (Grid 12) := box12898_8_gram26_run0Rows.map Grid.ofRows
private theorem box12898_8_gram26_run0_eq : (box12898_8_gram25_left.bind (run row12898Orientation.signs 21 0x219792767183726381636172972161302130321063b8219732767295b673726375b963b8b6879786b673)) = box12898_8_gram26_run0 := by decide +kernel

private theorem box12898_8_gram26_run : box12898_8_gram25_left.bind (run row12898Orientation.signs 21 0x219792767183726381636172972161302130321063b8219732767295b673726375b963b8b6879786b673) = box12898_8_gram26_run0 :=
  box12898_8_gram26_run0_eq

def box12898_8_gram26 : Tree 12 := .close 21 0x219792767183726381636172972161302130321063b8219732767295b673726375b963b8b6879786b673
private theorem box12898_8_gram26_checked : box12898_8_gram26.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box12898_8_gram26_run (by decide +kernel)

private def box12898_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram25_right.bind (run row12898Orientation.signs 15 0x32102197927632767263321063b82197b68772b9b69797a672a69786a976))).map Grid.toRows)
private def box12898_8_gram27_run0 : Option (Grid 12) := box12898_8_gram27_run0Rows.map Grid.ofRows
private theorem box12898_8_gram27_run0_eq : (box12898_8_gram25_right.bind (run row12898Orientation.signs 15 0x32102197927632767263321063b82197b68772b9b69797a672a69786a976)) = box12898_8_gram27_run0 := by decide +kernel

private theorem box12898_8_gram27_run : box12898_8_gram25_right.bind (run row12898Orientation.signs 15 0x32102197927632767263321063b82197b68772b9b69797a672a69786a976) = box12898_8_gram27_run0 :=
  box12898_8_gram27_run0_eq

def box12898_8_gram27 : Tree 12 := .close 15 0x32102197927632767263321063b82197b68772b9b69797a672a69786a976
private theorem box12898_8_gram27_checked : box12898_8_gram27.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box12898_8_gram27_run (by decide +kernel)

def box12898_8_gram25 : Tree 12 := .split 4 0x9786978393b8b387 6 7 (33786145142018) box12898_8_gram26 box12898_8_gram27
private theorem box12898_8_gram25_checked : box12898_8_gram25.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box12898_8_gram25_run box12898_8_gram25_left_eq box12898_8_gram25_right_eq box12898_8_gram26_checked box12898_8_gram27_checked

private def box12898_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram24_right.bind (run row12898Orientation.signs 5 0x9376978393b8b3879786))).map Grid.toRows)
private def box12898_8_gram28_run0 : Option (Grid 12) := box12898_8_gram28_run0Rows.map Grid.ofRows
private theorem box12898_8_gram28_run0_eq : (box12898_8_gram24_right.bind (run row12898Orientation.signs 5 0x9376978393b8b3879786)) = box12898_8_gram28_run0 := by decide +kernel

private theorem box12898_8_gram28_run : box12898_8_gram24_right.bind (run row12898Orientation.signs 5 0x9376978393b8b3879786) = box12898_8_gram28_run0 :=
  box12898_8_gram28_run0_eq

private def box12898_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram28_run0 0 0 6 7 (33786145142018) false).map Grid.toRows)
private def box12898_8_gram28_left : Option (Grid 12) := box12898_8_gram28_leftRows.map Grid.ofRows
private theorem box12898_8_gram28_left_eq : splitChild? row12898Orientation.signs box12898_8_gram28_run0 0 0 6 7 (33786145142018) false = box12898_8_gram28_left := by decide +kernel

private def box12898_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram28_run0 0 0 6 7 (33786145142018) true).map Grid.toRows)
private def box12898_8_gram28_right : Option (Grid 12) := box12898_8_gram28_rightRows.map Grid.ofRows
private theorem box12898_8_gram28_right_eq : splitChild? row12898Orientation.signs box12898_8_gram28_run0 0 0 6 7 (33786145142018) true = box12898_8_gram28_right := by decide +kernel

private def box12898_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram28_left.bind (run row12898Orientation.signs 23 0x97212130321072b92197978692763276978372632130321072b92197937697839376978372b972a6978693769783))).map Grid.toRows)
private def box12898_8_gram29_run0 : Option (Grid 12) := box12898_8_gram29_run0Rows.map Grid.ofRows
private theorem box12898_8_gram29_run0_eq : (box12898_8_gram28_left.bind (run row12898Orientation.signs 23 0x97212130321072b92197978692763276978372632130321072b92197937697839376978372b972a6978693769783)) = box12898_8_gram29_run0 := by decide +kernel

private theorem box12898_8_gram29_run : box12898_8_gram28_left.bind (run row12898Orientation.signs 23 0x97212130321072b92197978692763276978372632130321072b92197937697839376978372b972a6978693769783) = box12898_8_gram29_run0 :=
  box12898_8_gram29_run0_eq

def box12898_8_gram29 : Tree 12 := .close 23 0x97212130321072b92197978692763276978372632130321072b92197937697839376978372b972a6978693769783
private theorem box12898_8_gram29_checked : box12898_8_gram29.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box12898_8_gram29_run (by decide +kernel)

private def box12898_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram28_right.bind (run row12898Orientation.signs 6 0x978372b99376978372a69786))).map Grid.toRows)
private def box12898_8_gram30_run0 : Option (Grid 12) := box12898_8_gram30_run0Rows.map Grid.ofRows
private theorem box12898_8_gram30_run0_eq : (box12898_8_gram28_right.bind (run row12898Orientation.signs 6 0x978372b99376978372a69786)) = box12898_8_gram30_run0 := by decide +kernel

private theorem box12898_8_gram30_run : box12898_8_gram28_right.bind (run row12898Orientation.signs 6 0x978372b99376978372a69786) = box12898_8_gram30_run0 :=
  box12898_8_gram30_run0_eq

private def box12898_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram30_run0 0 0 7 8 (152883338567743) false).map Grid.toRows)
private def box12898_8_gram30_left : Option (Grid 12) := box12898_8_gram30_leftRows.map Grid.ofRows
private theorem box12898_8_gram30_left_eq : splitChild? row12898Orientation.signs box12898_8_gram30_run0 0 0 7 8 (152883338567743) false = box12898_8_gram30_left := by decide +kernel

private def box12898_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram30_run0 0 0 7 8 (152883338567743) true).map Grid.toRows)
private def box12898_8_gram30_right : Option (Grid 12) := box12898_8_gram30_rightRows.map Grid.ofRows
private theorem box12898_8_gram30_right_eq : splitChild? row12898Orientation.signs box12898_8_gram30_run0 0 0 7 8 (152883338567743) true = box12898_8_gram30_right := by decide +kernel

private def box12898_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram30_left.bind (run row12898Orientation.signs 7 0x3120219732767263321021979786))).map Grid.toRows)
private def box12898_8_gram31_run0 : Option (Grid 12) := box12898_8_gram31_run0Rows.map Grid.ofRows
private theorem box12898_8_gram31_run0_eq : (box12898_8_gram30_left.bind (run row12898Orientation.signs 7 0x3120219732767263321021979786)) = box12898_8_gram31_run0 := by decide +kernel

private theorem box12898_8_gram31_run : box12898_8_gram30_left.bind (run row12898Orientation.signs 7 0x3120219732767263321021979786) = box12898_8_gram31_run0 :=
  box12898_8_gram31_run0_eq

def box12898_8_gram31 : Tree 12 := .close 7 0x3120219732767263321021979786
private theorem box12898_8_gram31_checked : box12898_8_gram31.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box12898_8_gram31_run (by decide +kernel)

private def box12898_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram30_right.bind (run row12898Orientation.signs 9 0x31202197927632767263321072b921979786))).map Grid.toRows)
private def box12898_8_gram32_run0 : Option (Grid 12) := box12898_8_gram32_run0Rows.map Grid.ofRows
private theorem box12898_8_gram32_run0_eq : (box12898_8_gram30_right.bind (run row12898Orientation.signs 9 0x31202197927632767263321072b921979786)) = box12898_8_gram32_run0 := by decide +kernel

private theorem box12898_8_gram32_run : box12898_8_gram30_right.bind (run row12898Orientation.signs 9 0x31202197927632767263321072b921979786) = box12898_8_gram32_run0 :=
  box12898_8_gram32_run0_eq

def box12898_8_gram32 : Tree 12 := .close 9 0x31202197927632767263321072b921979786
private theorem box12898_8_gram32_checked : box12898_8_gram32.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box12898_8_gram32_run (by decide +kernel)

def box12898_8_gram30 : Tree 12 := .split 6 0x978372b99376978372a69786 7 8 (152883338567743) box12898_8_gram31 box12898_8_gram32
private theorem box12898_8_gram30_checked : box12898_8_gram30.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram28_right = true :=
  Tree.checkToFrom_split_eq box12898_8_gram30_run box12898_8_gram30_left_eq box12898_8_gram30_right_eq box12898_8_gram31_checked box12898_8_gram32_checked

def box12898_8_gram28 : Tree 12 := .split 5 0x9376978393b8b3879786 6 7 (33786145142018) box12898_8_gram29 box12898_8_gram30
private theorem box12898_8_gram28_checked : box12898_8_gram28.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box12898_8_gram28_run box12898_8_gram28_left_eq box12898_8_gram28_right_eq box12898_8_gram29_checked box12898_8_gram30_checked

def box12898_8_gram24 : Tree 12 := .split 1 0x7263 7 8 (142037445021110) box12898_8_gram25 box12898_8_gram28
private theorem box12898_8_gram24_checked : box12898_8_gram24.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram23_left = true :=
  Tree.checkToFrom_split_eq box12898_8_gram24_run box12898_8_gram24_left_eq box12898_8_gram24_right_eq box12898_8_gram25_checked box12898_8_gram28_checked

private def box12898_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram23_right.bind (run row12898Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12898_8_gram33_run0 : Option (Grid 12) := box12898_8_gram33_run0Rows.map Grid.ofRows
private theorem box12898_8_gram33_run0_eq : (box12898_8_gram23_right.bind (run row12898Orientation.signs 1 0x7263)) = box12898_8_gram33_run0 := by decide +kernel

private theorem box12898_8_gram33_run : box12898_8_gram23_right.bind (run row12898Orientation.signs 1 0x7263) = box12898_8_gram33_run0 :=
  box12898_8_gram33_run0_eq

private def box12898_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram33_run0 0 0 7 8 (142037445021110) false).map Grid.toRows)
private def box12898_8_gram33_left : Option (Grid 12) := box12898_8_gram33_leftRows.map Grid.ofRows
private theorem box12898_8_gram33_left_eq : splitChild? row12898Orientation.signs box12898_8_gram33_run0 0 0 7 8 (142037445021110) false = box12898_8_gram33_left := by decide +kernel

private def box12898_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram33_run0 0 0 7 8 (142037445021110) true).map Grid.toRows)
private def box12898_8_gram33_right : Option (Grid 12) := box12898_8_gram33_rightRows.map Grid.ofRows
private theorem box12898_8_gram33_right_eq : splitChild? row12898Orientation.signs box12898_8_gram33_run0 0 0 7 8 (142037445021110) true = box12898_8_gram33_right := by decide +kernel

private def box12898_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram33_left.bind (run row12898Orientation.signs 4 0xb18393b8b3878173))).map Grid.toRows)
private def box12898_8_gram34_run0 : Option (Grid 12) := box12898_8_gram34_run0Rows.map Grid.ofRows
private theorem box12898_8_gram34_run0_eq : (box12898_8_gram33_left.bind (run row12898Orientation.signs 4 0xb18393b8b3878173)) = box12898_8_gram34_run0 := by decide +kernel

private theorem box12898_8_gram34_run : box12898_8_gram33_left.bind (run row12898Orientation.signs 4 0xb18393b8b3878173) = box12898_8_gram34_run0 :=
  box12898_8_gram34_run0_eq

private def box12898_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram34_run0 0 0 6 7 (56896366629870) false).map Grid.toRows)
private def box12898_8_gram34_left : Option (Grid 12) := box12898_8_gram34_leftRows.map Grid.ofRows
private theorem box12898_8_gram34_left_eq : splitChild? row12898Orientation.signs box12898_8_gram34_run0 0 0 6 7 (56896366629870) false = box12898_8_gram34_left := by decide +kernel

private def box12898_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram34_run0 0 0 6 7 (56896366629870) true).map Grid.toRows)
private def box12898_8_gram34_right : Option (Grid 12) := box12898_8_gram34_rightRows.map Grid.ofRows
private theorem box12898_8_gram34_right_eq : splitChild? row12898Orientation.signs box12898_8_gram34_run0 0 0 6 7 (56896366629870) true = box12898_8_gram34_right := by decide +kernel

private def box12898_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram34_left.bind (run row12898Orientation.signs 4 0x91b2b18781a3a376))).map Grid.toRows)
private def box12898_8_gram35_run0 : Option (Grid 12) := box12898_8_gram35_run0Rows.map Grid.ofRows
private theorem box12898_8_gram35_run0_eq : (box12898_8_gram34_left.bind (run row12898Orientation.signs 4 0x91b2b18781a3a376)) = box12898_8_gram35_run0 := by decide +kernel

private theorem box12898_8_gram35_run : box12898_8_gram34_left.bind (run row12898Orientation.signs 4 0x91b2b18781a3a376) = box12898_8_gram35_run0 :=
  box12898_8_gram35_run0_eq

private def box12898_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram35_run0 0 0 7 8 (131191551474477) false).map Grid.toRows)
private def box12898_8_gram35_left : Option (Grid 12) := box12898_8_gram35_leftRows.map Grid.ofRows
private theorem box12898_8_gram35_left_eq : splitChild? row12898Orientation.signs box12898_8_gram35_run0 0 0 7 8 (131191551474477) false = box12898_8_gram35_left := by decide +kernel

private def box12898_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram35_run0 0 0 7 8 (131191551474477) true).map Grid.toRows)
private def box12898_8_gram35_right : Option (Grid 12) := box12898_8_gram35_rightRows.map Grid.ofRows
private theorem box12898_8_gram35_right_eq : splitChild? row12898Orientation.signs box12898_8_gram35_run0 0 0 7 8 (131191551474477) true = box12898_8_gram35_right := by decide +kernel

private def box12898_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram35_left.bind (run row12898Orientation.signs 25 0x3261632161302130321032b963b861972197b687938797a6a97693769176b6737263613072b9619893b7b387638797869783))).map Grid.toRows)
private def box12898_8_gram36_run0 : Option (Grid 12) := box12898_8_gram36_run0Rows.map Grid.ofRows
private theorem box12898_8_gram36_run0_eq : (box12898_8_gram35_left.bind (run row12898Orientation.signs 25 0x3261632161302130321032b963b861972197b687938797a6a97693769176b6737263613072b9619893b7b387638797869783)) = box12898_8_gram36_run0 := by decide +kernel

private theorem box12898_8_gram36_run : box12898_8_gram35_left.bind (run row12898Orientation.signs 25 0x3261632161302130321032b963b861972197b687938797a6a97693769176b6737263613072b9619893b7b387638797869783) = box12898_8_gram36_run0 :=
  box12898_8_gram36_run0_eq

def box12898_8_gram36 : Tree 12 := .close 25 0x3261632161302130321032b963b861972197b687938797a6a97693769176b6737263613072b9619893b7b387638797869783
private theorem box12898_8_gram36_checked : box12898_8_gram36.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram35_left = true :=
  Tree.checkToFrom_close_eq box12898_8_gram36_run (by decide +kernel)

private def box12898_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram35_right.bind (run row12898Orientation.signs 23 0xb2737263b2535362321053b765972197927672632130321075b972b9219797869783726372b993b7b38797869783))).map Grid.toRows)
private def box12898_8_gram37_run0 : Option (Grid 12) := box12898_8_gram37_run0Rows.map Grid.ofRows
private theorem box12898_8_gram37_run0_eq : (box12898_8_gram35_right.bind (run row12898Orientation.signs 23 0xb2737263b2535362321053b765972197927672632130321075b972b9219797869783726372b993b7b38797869783)) = box12898_8_gram37_run0 := by decide +kernel

private theorem box12898_8_gram37_run : box12898_8_gram35_right.bind (run row12898Orientation.signs 23 0xb2737263b2535362321053b765972197927672632130321075b972b9219797869783726372b993b7b38797869783) = box12898_8_gram37_run0 :=
  box12898_8_gram37_run0_eq

def box12898_8_gram37 : Tree 12 := .close 23 0xb2737263b2535362321053b765972197927672632130321075b972b9219797869783726372b993b7b38797869783
private theorem box12898_8_gram37_checked : box12898_8_gram37.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box12898_8_gram37_run (by decide +kernel)

def box12898_8_gram35 : Tree 12 := .split 4 0x91b2b18781a3a376 7 8 (131191551474477) box12898_8_gram36 box12898_8_gram37
private theorem box12898_8_gram35_checked : box12898_8_gram35.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram34_left = true :=
  Tree.checkToFrom_split_eq box12898_8_gram35_run box12898_8_gram35_left_eq box12898_8_gram35_right_eq box12898_8_gram36_checked box12898_8_gram37_checked

private def box12898_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram34_right.bind (run row12898Orientation.signs 8 0x61a7619891b2b18781a39786a3766173))).map Grid.toRows)
private def box12898_8_gram38_run0 : Option (Grid 12) := box12898_8_gram38_run0Rows.map Grid.ofRows
private theorem box12898_8_gram38_run0_eq : (box12898_8_gram34_right.bind (run row12898Orientation.signs 8 0x61a7619891b2b18781a39786a3766173)) = box12898_8_gram38_run0 := by decide +kernel

private theorem box12898_8_gram38_run : box12898_8_gram34_right.bind (run row12898Orientation.signs 8 0x61a7619891b2b18781a39786a3766173) = box12898_8_gram38_run0 :=
  box12898_8_gram38_run0_eq

private def box12898_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram38_run0 0 0 7 8 (131191551474477) false).map Grid.toRows)
private def box12898_8_gram38_left : Option (Grid 12) := box12898_8_gram38_leftRows.map Grid.ofRows
private theorem box12898_8_gram38_left_eq : splitChild? row12898Orientation.signs box12898_8_gram38_run0 0 0 7 8 (131191551474477) false = box12898_8_gram38_left := by decide +kernel

private def box12898_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram38_run0 0 0 7 8 (131191551474477) true).map Grid.toRows)
private def box12898_8_gram38_right : Option (Grid 12) := box12898_8_gram38_rightRows.map Grid.ofRows
private theorem box12898_8_gram38_right_eq : splitChild? row12898Orientation.signs box12898_8_gram38_run0 0 0 7 8 (131191551474477) true = box12898_8_gram38_right := by decide +kernel

private def box12898_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram38_left.bind (run row12898Orientation.signs 20 0x312021767263321072b9219797a69786a9839783a94272b99376a276978372b993b7b38763879783))).map Grid.toRows)
private def box12898_8_gram39_run0 : Option (Grid 12) := box12898_8_gram39_run0Rows.map Grid.ofRows
private theorem box12898_8_gram39_run0_eq : (box12898_8_gram38_left.bind (run row12898Orientation.signs 20 0x312021767263321072b9219797a69786a9839783a94272b99376a276978372b993b7b38763879783)) = box12898_8_gram39_run0 := by decide +kernel

private theorem box12898_8_gram39_run : box12898_8_gram38_left.bind (run row12898Orientation.signs 20 0x312021767263321072b9219797a69786a9839783a94272b99376a276978372b993b7b38763879783) = box12898_8_gram39_run0 :=
  box12898_8_gram39_run0_eq

def box12898_8_gram39 : Tree 12 := .close 20 0x312021767263321072b9219797a69786a9839783a94272b99376a276978372b993b7b38763879783
private theorem box12898_8_gram39_checked : box12898_8_gram39.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram38_left = true :=
  Tree.checkToFrom_close_eq box12898_8_gram39_run (by decide +kernel)

private def box12898_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram38_right.bind (run row12898Orientation.signs 9 0x31202176726332102176729572b997869783))).map Grid.toRows)
private def box12898_8_gram40_run0 : Option (Grid 12) := box12898_8_gram40_run0Rows.map Grid.ofRows
private theorem box12898_8_gram40_run0_eq : (box12898_8_gram38_right.bind (run row12898Orientation.signs 9 0x31202176726332102176729572b997869783)) = box12898_8_gram40_run0 := by decide +kernel

private theorem box12898_8_gram40_run : box12898_8_gram38_right.bind (run row12898Orientation.signs 9 0x31202176726332102176729572b997869783) = box12898_8_gram40_run0 :=
  box12898_8_gram40_run0_eq

def box12898_8_gram40 : Tree 12 := .close 9 0x31202176726332102176729572b997869783
private theorem box12898_8_gram40_checked : box12898_8_gram40.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram38_right = true :=
  Tree.checkToFrom_close_eq box12898_8_gram40_run (by decide +kernel)

def box12898_8_gram38 : Tree 12 := .split 8 0x61a7619891b2b18781a39786a3766173 7 8 (131191551474477) box12898_8_gram39 box12898_8_gram40
private theorem box12898_8_gram38_checked : box12898_8_gram38.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram34_right = true :=
  Tree.checkToFrom_split_eq box12898_8_gram38_run box12898_8_gram38_left_eq box12898_8_gram38_right_eq box12898_8_gram39_checked box12898_8_gram40_checked

def box12898_8_gram34 : Tree 12 := .split 4 0xb18393b8b3878173 6 7 (56896366629870) box12898_8_gram35 box12898_8_gram38
private theorem box12898_8_gram34_checked : box12898_8_gram34.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram33_left = true :=
  Tree.checkToFrom_split_eq box12898_8_gram34_run box12898_8_gram34_left_eq box12898_8_gram34_right_eq box12898_8_gram35_checked box12898_8_gram38_checked

private def box12898_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram33_right.bind (run row12898Orientation.signs 4 0x978393b6b687b387))).map Grid.toRows)
private def box12898_8_gram41_run0 : Option (Grid 12) := box12898_8_gram41_run0Rows.map Grid.ofRows
private theorem box12898_8_gram41_run0_eq : (box12898_8_gram33_right.bind (run row12898Orientation.signs 4 0x978393b6b687b387)) = box12898_8_gram41_run0 := by decide +kernel

private theorem box12898_8_gram41_run : box12898_8_gram33_right.bind (run row12898Orientation.signs 4 0x978393b6b687b387) = box12898_8_gram41_run0 :=
  box12898_8_gram41_run0_eq

private def box12898_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram41_run0 0 0 6 7 (56896366629870) false).map Grid.toRows)
private def box12898_8_gram41_left : Option (Grid 12) := box12898_8_gram41_leftRows.map Grid.ofRows
private theorem box12898_8_gram41_left_eq : splitChild? row12898Orientation.signs box12898_8_gram41_run0 0 0 6 7 (56896366629870) false = box12898_8_gram41_left := by decide +kernel

private def box12898_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram41_run0 0 0 6 7 (56896366629870) true).map Grid.toRows)
private def box12898_8_gram41_right : Option (Grid 12) := box12898_8_gram41_rightRows.map Grid.ofRows
private theorem box12898_8_gram41_right_eq : splitChild? row12898Orientation.signs box12898_8_gram41_run0 0 0 6 7 (56896366629870) true = box12898_8_gram41_right := by decide +kernel

private def box12898_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram41_left.bind (run row12898Orientation.signs 15 0x9376917572b961985197917581a3978375b993767295978393b79786a376))).map Grid.toRows)
private def box12898_8_gram42_run0 : Option (Grid 12) := box12898_8_gram42_run0Rows.map Grid.ofRows
private theorem box12898_8_gram42_run0_eq : (box12898_8_gram41_left.bind (run row12898Orientation.signs 15 0x9376917572b961985197917581a3978375b993767295978393b79786a376)) = box12898_8_gram42_run0 := by decide +kernel

private theorem box12898_8_gram42_run : box12898_8_gram41_left.bind (run row12898Orientation.signs 15 0x9376917572b961985197917581a3978375b993767295978393b79786a376) = box12898_8_gram42_run0 :=
  box12898_8_gram42_run0_eq

private def box12898_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram42_run0 0 0 7 8 (152883338567743) false).map Grid.toRows)
private def box12898_8_gram42_left : Option (Grid 12) := box12898_8_gram42_leftRows.map Grid.ofRows
private theorem box12898_8_gram42_left_eq : splitChild? row12898Orientation.signs box12898_8_gram42_run0 0 0 7 8 (152883338567743) false = box12898_8_gram42_left := by decide +kernel

private def box12898_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram42_run0 0 0 7 8 (152883338567743) true).map Grid.toRows)
private def box12898_8_gram42_right : Option (Grid 12) := box12898_8_gram42_rightRows.map Grid.ofRows
private theorem box12898_8_gram42_right_eq : splitChild? row12898Orientation.signs box12898_8_gram42_run0 0 0 7 8 (152883338567743) true = box12898_8_gram42_right := by decide +kernel

private def box12898_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram42_left.bind (run row12898Orientation.signs 9 0x31202197927632767263321072b921979783))).map Grid.toRows)
private def box12898_8_gram43_run0 : Option (Grid 12) := box12898_8_gram43_run0Rows.map Grid.ofRows
private theorem box12898_8_gram43_run0_eq : (box12898_8_gram42_left.bind (run row12898Orientation.signs 9 0x31202197927632767263321072b921979783)) = box12898_8_gram43_run0 := by decide +kernel

private theorem box12898_8_gram43_run : box12898_8_gram42_left.bind (run row12898Orientation.signs 9 0x31202197927632767263321072b921979783) = box12898_8_gram43_run0 :=
  box12898_8_gram43_run0_eq

def box12898_8_gram43 : Tree 12 := .close 9 0x31202197927632767263321072b921979783
private theorem box12898_8_gram43_checked : box12898_8_gram43.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram42_left = true :=
  Tree.checkToFrom_close_eq box12898_8_gram43_run (by decide +kernel)

private def box12898_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram42_right.bind (run row12898Orientation.signs 12 0x32103276217672632130321072b961972197918761879786))).map Grid.toRows)
private def box12898_8_gram44_run0 : Option (Grid 12) := box12898_8_gram44_run0Rows.map Grid.ofRows
private theorem box12898_8_gram44_run0_eq : (box12898_8_gram42_right.bind (run row12898Orientation.signs 12 0x32103276217672632130321072b961972197918761879786)) = box12898_8_gram44_run0 := by decide +kernel

private theorem box12898_8_gram44_run : box12898_8_gram42_right.bind (run row12898Orientation.signs 12 0x32103276217672632130321072b961972197918761879786) = box12898_8_gram44_run0 :=
  box12898_8_gram44_run0_eq

def box12898_8_gram44 : Tree 12 := .close 12 0x32103276217672632130321072b961972197918761879786
private theorem box12898_8_gram44_checked : box12898_8_gram44.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram42_right = true :=
  Tree.checkToFrom_close_eq box12898_8_gram44_run (by decide +kernel)

def box12898_8_gram42 : Tree 12 := .split 15 0x9376917572b961985197917581a3978375b993767295978393b79786a376 7 8 (152883338567743) box12898_8_gram43 box12898_8_gram44
private theorem box12898_8_gram42_checked : box12898_8_gram42.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram41_left = true :=
  Tree.checkToFrom_split_eq box12898_8_gram42_run box12898_8_gram42_left_eq box12898_8_gram42_right_eq box12898_8_gram43_checked box12898_8_gram44_checked

private def box12898_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram41_right.bind (run row12898Orientation.signs 14 0x312021979276327672957263321075b921977295978375b993b79786))).map Grid.toRows)
private def box12898_8_gram45_run0 : Option (Grid 12) := box12898_8_gram45_run0Rows.map Grid.ofRows
private theorem box12898_8_gram45_run0_eq : (box12898_8_gram41_right.bind (run row12898Orientation.signs 14 0x312021979276327672957263321075b921977295978375b993b79786)) = box12898_8_gram45_run0 := by decide +kernel

private theorem box12898_8_gram45_run : box12898_8_gram41_right.bind (run row12898Orientation.signs 14 0x312021979276327672957263321075b921977295978375b993b79786) = box12898_8_gram45_run0 :=
  box12898_8_gram45_run0_eq

def box12898_8_gram45 : Tree 12 := .close 14 0x312021979276327672957263321075b921977295978375b993b79786
private theorem box12898_8_gram45_checked : box12898_8_gram45.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram41_right = true :=
  Tree.checkToFrom_close_eq box12898_8_gram45_run (by decide +kernel)

def box12898_8_gram41 : Tree 12 := .split 4 0x978393b6b687b387 6 7 (56896366629870) box12898_8_gram42 box12898_8_gram45
private theorem box12898_8_gram41_checked : box12898_8_gram41.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram33_right = true :=
  Tree.checkToFrom_split_eq box12898_8_gram41_run box12898_8_gram41_left_eq box12898_8_gram41_right_eq box12898_8_gram42_checked box12898_8_gram45_checked

def box12898_8_gram33 : Tree 12 := .split 1 0x7263 7 8 (142037445021110) box12898_8_gram34 box12898_8_gram41
private theorem box12898_8_gram33_checked : box12898_8_gram33.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram23_right = true :=
  Tree.checkToFrom_split_eq box12898_8_gram33_run box12898_8_gram33_left_eq box12898_8_gram33_right_eq box12898_8_gram34_checked box12898_8_gram41_checked

def box12898_8_gram23 : Tree 12 := .split 1 0x8173 6 7 (45341255885944) box12898_8_gram24 box12898_8_gram33
private theorem box12898_8_gram23_checked : box12898_8_gram23.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box12898_8_gram23_run box12898_8_gram23_left_eq box12898_8_gram23_right_eq box12898_8_gram24_checked box12898_8_gram33_checked

private theorem box12898_8_gram46_run : box12898_8_gram22_right.bind (run row12898Orientation.signs 0 0x0) = box12898_8_gram22_right :=
  run_from_zero row12898Orientation.signs 0 box12898_8_gram22_right

private def box12898_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram22_right 0 0 6 7 (45341255885944) false).map Grid.toRows)
private def box12898_8_gram46_left : Option (Grid 12) := box12898_8_gram46_leftRows.map Grid.ofRows
private theorem box12898_8_gram46_left_eq : splitChild? row12898Orientation.signs box12898_8_gram22_right 0 0 6 7 (45341255885944) false = box12898_8_gram46_left := by decide +kernel

private def box12898_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram22_right 0 0 6 7 (45341255885944) true).map Grid.toRows)
private def box12898_8_gram46_right : Option (Grid 12) := box12898_8_gram46_rightRows.map Grid.ofRows
private theorem box12898_8_gram46_right_eq : splitChild? row12898Orientation.signs box12898_8_gram22_right 0 0 6 7 (45341255885944) true = box12898_8_gram46_right := by decide +kernel

private def box12898_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram46_left.bind (run row12898Orientation.signs 4 0x64a89786a8767263))).map Grid.toRows)
private def box12898_8_gram47_run0 : Option (Grid 12) := box12898_8_gram47_run0Rows.map Grid.ofRows
private theorem box12898_8_gram47_run0_eq : (box12898_8_gram46_left.bind (run row12898Orientation.signs 4 0x64a89786a8767263)) = box12898_8_gram47_run0 := by decide +kernel

private theorem box12898_8_gram47_run : box12898_8_gram46_left.bind (run row12898Orientation.signs 4 0x64a89786a8767263) = box12898_8_gram47_run0 :=
  box12898_8_gram47_run0_eq

private def box12898_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram47_run0 0 0 7 8 (185421019207642) false).map Grid.toRows)
private def box12898_8_gram47_left : Option (Grid 12) := box12898_8_gram47_leftRows.map Grid.ofRows
private theorem box12898_8_gram47_left_eq : splitChild? row12898Orientation.signs box12898_8_gram47_run0 0 0 7 8 (185421019207642) false = box12898_8_gram47_left := by decide +kernel

private def box12898_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram47_run0 0 0 7 8 (185421019207642) true).map Grid.toRows)
private def box12898_8_gram47_right : Option (Grid 12) := box12898_8_gram47_rightRows.map Grid.ofRows
private theorem box12898_8_gram47_right_eq : splitChild? row12898Orientation.signs box12898_8_gram47_run0 0 0 7 8 (185421019207642) true = box12898_8_gram47_right := by decide +kernel

private def box12898_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram47_left.bind (run row12898Orientation.signs 20 0x9175619464a8649851978496917575b964a864988496759272b964988496978393b864a8b3878496))).map Grid.toRows)
private def box12898_8_gram48_run0 : Option (Grid 12) := box12898_8_gram48_run0Rows.map Grid.ofRows
private theorem box12898_8_gram48_run0_eq : (box12898_8_gram47_left.bind (run row12898Orientation.signs 20 0x9175619464a8649851978496917575b964a864988496759272b964988496978393b864a8b3878496)) = box12898_8_gram48_run0 := by decide +kernel

private theorem box12898_8_gram48_run : box12898_8_gram47_left.bind (run row12898Orientation.signs 20 0x9175619464a8649851978496917575b964a864988496759272b964988496978393b864a8b3878496) = box12898_8_gram48_run0 :=
  box12898_8_gram48_run0_eq

private def box12898_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram48_run0 0 0 6 7 (33786145142018) false).map Grid.toRows)
private def box12898_8_gram48_left : Option (Grid 12) := box12898_8_gram48_leftRows.map Grid.ofRows
private theorem box12898_8_gram48_left_eq : splitChild? row12898Orientation.signs box12898_8_gram48_run0 0 0 6 7 (33786145142018) false = box12898_8_gram48_left := by decide +kernel

private def box12898_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram48_run0 0 0 6 7 (33786145142018) true).map Grid.toRows)
private def box12898_8_gram48_right : Option (Grid 12) := box12898_8_gram48_rightRows.map Grid.ofRows
private theorem box12898_8_gram48_right_eq : splitChild? row12898Orientation.signs box12898_8_gram48_run0 0 0 6 7 (33786145142018) true = box12898_8_gram48_right := by decide +kernel

private def box12898_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram48_left.bind (run row12898Orientation.signs 12 0x7263726121303210619721a6978361a7619797869376a276))).map Grid.toRows)
private def box12898_8_gram49_run0 : Option (Grid 12) := box12898_8_gram49_run0Rows.map Grid.ofRows
private theorem box12898_8_gram49_run0_eq : (box12898_8_gram48_left.bind (run row12898Orientation.signs 12 0x7263726121303210619721a6978361a7619797869376a276)) = box12898_8_gram49_run0 := by decide +kernel

private theorem box12898_8_gram49_run : box12898_8_gram48_left.bind (run row12898Orientation.signs 12 0x7263726121303210619721a6978361a7619797869376a276) = box12898_8_gram49_run0 :=
  box12898_8_gram49_run0_eq

def box12898_8_gram49 : Tree 12 := .close 12 0x7263726121303210619721a6978361a7619797869376a276
private theorem box12898_8_gram49_checked : box12898_8_gram49.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram48_left = true :=
  Tree.checkToFrom_close_eq box12898_8_gram49_run (by decide +kernel)

private def box12898_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram48_right.bind (run row12898Orientation.signs 18 0x7263726161302130321072b961972176978372636032326072b961a893b7619763879786))).map Grid.toRows)
private def box12898_8_gram50_run0 : Option (Grid 12) := box12898_8_gram50_run0Rows.map Grid.ofRows
private theorem box12898_8_gram50_run0_eq : (box12898_8_gram48_right.bind (run row12898Orientation.signs 18 0x7263726161302130321072b961972176978372636032326072b961a893b7619763879786)) = box12898_8_gram50_run0 := by decide +kernel

private theorem box12898_8_gram50_run : box12898_8_gram48_right.bind (run row12898Orientation.signs 18 0x7263726161302130321072b961972176978372636032326072b961a893b7619763879786) = box12898_8_gram50_run0 :=
  box12898_8_gram50_run0_eq

def box12898_8_gram50 : Tree 12 := .close 18 0x7263726161302130321072b961972176978372636032326072b961a893b7619763879786
private theorem box12898_8_gram50_checked : box12898_8_gram50.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram48_right = true :=
  Tree.checkToFrom_close_eq box12898_8_gram50_run (by decide +kernel)

def box12898_8_gram48 : Tree 12 := .split 20 0x9175619464a8649851978496917575b964a864988496759272b964988496978393b864a8b3878496 6 7 (33786145142018) box12898_8_gram49 box12898_8_gram50
private theorem box12898_8_gram48_checked : box12898_8_gram48.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram47_left = true :=
  Tree.checkToFrom_split_eq box12898_8_gram48_run box12898_8_gram48_left_eq box12898_8_gram48_right_eq box12898_8_gram49_checked box12898_8_gram50_checked

private def box12898_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram47_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_8_gram51_run0 : Option (Grid 12) := box12898_8_gram51_run0Rows.map Grid.ofRows
private theorem box12898_8_gram51_run0_eq : (box12898_8_gram47_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_8_gram51_run0 := by decide +kernel

private theorem box12898_8_gram51_run : box12898_8_gram47_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_8_gram51_run0 :=
  box12898_8_gram51_run0_eq

def box12898_8_gram51 : Tree 12 := .close 1 0x8076
private theorem box12898_8_gram51_checked : box12898_8_gram51.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram47_right = true :=
  Tree.checkToFrom_close_eq box12898_8_gram51_run (by decide +kernel)

def box12898_8_gram47 : Tree 12 := .split 4 0x64a89786a8767263 7 8 (185421019207642) box12898_8_gram48 box12898_8_gram51
private theorem box12898_8_gram47_checked : box12898_8_gram47.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram46_left = true :=
  Tree.checkToFrom_split_eq box12898_8_gram47_run box12898_8_gram47_left_eq box12898_8_gram47_right_eq box12898_8_gram48_checked box12898_8_gram51_checked

private def box12898_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram46_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_8_gram52_run0 : Option (Grid 12) := box12898_8_gram52_run0Rows.map Grid.ofRows
private theorem box12898_8_gram52_run0_eq : (box12898_8_gram46_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_8_gram52_run0 := by decide +kernel

private theorem box12898_8_gram52_run : box12898_8_gram46_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_8_gram52_run0 :=
  box12898_8_gram52_run0_eq

def box12898_8_gram52 : Tree 12 := .close 1 0x8076
private theorem box12898_8_gram52_checked : box12898_8_gram52.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram46_right = true :=
  Tree.checkToFrom_close_eq box12898_8_gram52_run (by decide +kernel)

def box12898_8_gram46 : Tree 12 := .split 0 0x0 6 7 (45341255885944) box12898_8_gram47 box12898_8_gram52
private theorem box12898_8_gram46_checked : box12898_8_gram46.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box12898_8_gram46_run box12898_8_gram46_left_eq box12898_8_gram46_right_eq box12898_8_gram47_checked box12898_8_gram52_checked

def box12898_8_gram22 : Tree 12 := .split 0 0x0 7 8 (163729232114376) box12898_8_gram23 box12898_8_gram46
private theorem box12898_8_gram22_checked : box12898_8_gram22.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram21_left = true :=
  Tree.checkToFrom_split_eq box12898_8_gram22_run box12898_8_gram22_left_eq box12898_8_gram22_right_eq box12898_8_gram23_checked box12898_8_gram46_checked

private def box12898_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram21_right.bind (run row12898Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12898_8_gram53_run0 : Option (Grid 12) := box12898_8_gram53_run0Rows.map Grid.ofRows
private theorem box12898_8_gram53_run0_eq : (box12898_8_gram21_right.bind (run row12898Orientation.signs 1 0x7263)) = box12898_8_gram53_run0 := by decide +kernel

private theorem box12898_8_gram53_run : box12898_8_gram21_right.bind (run row12898Orientation.signs 1 0x7263) = box12898_8_gram53_run0 :=
  box12898_8_gram53_run0_eq

private def box12898_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram53_run0 0 0 7 8 (146910954934326) false).map Grid.toRows)
private def box12898_8_gram53_left : Option (Grid 12) := box12898_8_gram53_leftRows.map Grid.ofRows
private theorem box12898_8_gram53_left_eq : splitChild? row12898Orientation.signs box12898_8_gram53_run0 0 0 7 8 (146910954934326) false = box12898_8_gram53_left := by decide +kernel

private def box12898_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram53_run0 0 0 7 8 (146910954934326) true).map Grid.toRows)
private def box12898_8_gram53_right : Option (Grid 12) := box12898_8_gram53_rightRows.map Grid.ofRows
private theorem box12898_8_gram53_right_eq : splitChild? row12898Orientation.signs box12898_8_gram53_run0 0 0 7 8 (146910954934326) true = box12898_8_gram53_right := by decide +kernel

private def box12898_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram53_left.bind (run row12898Orientation.signs 2 0xb3878173))).map Grid.toRows)
private def box12898_8_gram54_run0 : Option (Grid 12) := box12898_8_gram54_run0Rows.map Grid.ofRows
private theorem box12898_8_gram54_run0_eq : (box12898_8_gram53_left.bind (run row12898Orientation.signs 2 0xb3878173)) = box12898_8_gram54_run0 := by decide +kernel

private theorem box12898_8_gram54_run : box12898_8_gram53_left.bind (run row12898Orientation.signs 2 0xb3878173) = box12898_8_gram54_run0 :=
  box12898_8_gram54_run0_eq

private def box12898_8_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram54_run0 0 0 6 7 (91561698861648) false).map Grid.toRows)
private def box12898_8_gram54_left : Option (Grid 12) := box12898_8_gram54_leftRows.map Grid.ofRows
private theorem box12898_8_gram54_left_eq : splitChild? row12898Orientation.signs box12898_8_gram54_run0 0 0 6 7 (91561698861648) false = box12898_8_gram54_left := by decide +kernel

private def box12898_8_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram54_run0 0 0 6 7 (91561698861648) true).map Grid.toRows)
private def box12898_8_gram54_right : Option (Grid 12) := box12898_8_gram54_rightRows.map Grid.ofRows
private theorem box12898_8_gram54_right_eq : splitChild? row12898Orientation.signs box12898_8_gram54_run0 0 0 6 7 (91561698861648) true = box12898_8_gram54_right := by decide +kernel

private def box12898_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram54_left.bind (run row12898Orientation.signs 3 0x81a39786a376))).map Grid.toRows)
private def box12898_8_gram55_run0 : Option (Grid 12) := box12898_8_gram55_run0Rows.map Grid.ofRows
private theorem box12898_8_gram55_run0_eq : (box12898_8_gram54_left.bind (run row12898Orientation.signs 3 0x81a39786a376)) = box12898_8_gram55_run0 := by decide +kernel

private theorem box12898_8_gram55_run : box12898_8_gram54_left.bind (run row12898Orientation.signs 3 0x81a39786a376) = box12898_8_gram55_run0 :=
  box12898_8_gram55_run0_eq

private def box12898_8_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram55_run0 0 0 7 8 (133628306431085) false).map Grid.toRows)
private def box12898_8_gram55_left : Option (Grid 12) := box12898_8_gram55_leftRows.map Grid.ofRows
private theorem box12898_8_gram55_left_eq : splitChild? row12898Orientation.signs box12898_8_gram55_run0 0 0 7 8 (133628306431085) false = box12898_8_gram55_left := by decide +kernel

private def box12898_8_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_8_gram55_run0 0 0 7 8 (133628306431085) true).map Grid.toRows)
private def box12898_8_gram55_right : Option (Grid 12) := box12898_8_gram55_rightRows.map Grid.ofRows
private theorem box12898_8_gram55_right_eq : splitChild? row12898Orientation.signs box12898_8_gram55_run0 0 0 7 8 (133628306431085) true = box12898_8_gram55_right := by decide +kernel

private def box12898_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram55_left.bind (run row12898Orientation.signs 16 0x3120217672633210217672b961a79783619893b6617391b2b687b187b1838173))).map Grid.toRows)
private def box12898_8_gram56_run0 : Option (Grid 12) := box12898_8_gram56_run0Rows.map Grid.ofRows
private theorem box12898_8_gram56_run0_eq : (box12898_8_gram55_left.bind (run row12898Orientation.signs 16 0x3120217672633210217672b961a79783619893b6617391b2b687b187b1838173)) = box12898_8_gram56_run0 := by decide +kernel

private theorem box12898_8_gram56_run : box12898_8_gram55_left.bind (run row12898Orientation.signs 16 0x3120217672633210217672b961a79783619893b6617391b2b687b187b1838173) = box12898_8_gram56_run0 :=
  box12898_8_gram56_run0_eq

def box12898_8_gram56 : Tree 12 := .close 16 0x3120217672633210217672b961a79783619893b6617391b2b687b187b1838173
private theorem box12898_8_gram56_checked : box12898_8_gram56.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram55_left = true :=
  Tree.checkToFrom_close_eq box12898_8_gram56_run (by decide +kernel)

private def box12898_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram55_right.bind (run row12898Orientation.signs 16 0x63212130321061a72197726332106198219772959175978375b993b761879786))).map Grid.toRows)
private def box12898_8_gram57_run0 : Option (Grid 12) := box12898_8_gram57_run0Rows.map Grid.ofRows
private theorem box12898_8_gram57_run0_eq : (box12898_8_gram55_right.bind (run row12898Orientation.signs 16 0x63212130321061a72197726332106198219772959175978375b993b761879786)) = box12898_8_gram57_run0 := by decide +kernel

private theorem box12898_8_gram57_run : box12898_8_gram55_right.bind (run row12898Orientation.signs 16 0x63212130321061a72197726332106198219772959175978375b993b761879786) = box12898_8_gram57_run0 :=
  box12898_8_gram57_run0_eq

def box12898_8_gram57 : Tree 12 := .close 16 0x63212130321061a72197726332106198219772959175978375b993b761879786
private theorem box12898_8_gram57_checked : box12898_8_gram57.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram55_right = true :=
  Tree.checkToFrom_close_eq box12898_8_gram57_run (by decide +kernel)

def box12898_8_gram55 : Tree 12 := .split 3 0x81a39786a376 7 8 (133628306431085) box12898_8_gram56 box12898_8_gram57
private theorem box12898_8_gram55_checked : box12898_8_gram55.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram54_left = true :=
  Tree.checkToFrom_split_eq box12898_8_gram55_run box12898_8_gram55_left_eq box12898_8_gram55_right_eq box12898_8_gram56_checked box12898_8_gram57_checked

private def box12898_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram54_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_8_gram58_run0 : Option (Grid 12) := box12898_8_gram58_run0Rows.map Grid.ofRows
private theorem box12898_8_gram58_run0_eq : (box12898_8_gram54_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_8_gram58_run0 := by decide +kernel

private theorem box12898_8_gram58_run : box12898_8_gram54_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_8_gram58_run0 :=
  box12898_8_gram58_run0_eq

def box12898_8_gram58 : Tree 12 := .close 1 0x8076
private theorem box12898_8_gram58_checked : box12898_8_gram58.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram54_right = true :=
  Tree.checkToFrom_close_eq box12898_8_gram58_run (by decide +kernel)

def box12898_8_gram54 : Tree 12 := .split 2 0xb3878173 6 7 (91561698861648) box12898_8_gram55 box12898_8_gram58
private theorem box12898_8_gram54_checked : box12898_8_gram54.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram53_left = true :=
  Tree.checkToFrom_split_eq box12898_8_gram54_run box12898_8_gram54_left_eq box12898_8_gram54_right_eq box12898_8_gram55_checked box12898_8_gram58_checked

private def box12898_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram53_right.bind (run row12898Orientation.signs 1 0x8076))).map Grid.toRows)
private def box12898_8_gram59_run0 : Option (Grid 12) := box12898_8_gram59_run0Rows.map Grid.ofRows
private theorem box12898_8_gram59_run0_eq : (box12898_8_gram53_right.bind (run row12898Orientation.signs 1 0x8076)) = box12898_8_gram59_run0 := by decide +kernel

private theorem box12898_8_gram59_run : box12898_8_gram53_right.bind (run row12898Orientation.signs 1 0x8076) = box12898_8_gram59_run0 :=
  box12898_8_gram59_run0_eq

def box12898_8_gram59 : Tree 12 := .close 1 0x8076
private theorem box12898_8_gram59_checked : box12898_8_gram59.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram53_right = true :=
  Tree.checkToFrom_close_eq box12898_8_gram59_run (by decide +kernel)

def box12898_8_gram53 : Tree 12 := .split 1 0x7263 7 8 (146910954934326) box12898_8_gram54 box12898_8_gram59
private theorem box12898_8_gram53_checked : box12898_8_gram53.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box12898_8_gram53_run box12898_8_gram53_left_eq box12898_8_gram53_right_eq box12898_8_gram54_checked box12898_8_gram59_checked

def box12898_8_gram21 : Tree 12 := .split 0 0x0 6 7 (68451477373796) box12898_8_gram22 box12898_8_gram53
private theorem box12898_8_gram21_checked : box12898_8_gram21.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box12898_8_gram21_run box12898_8_gram21_left_eq box12898_8_gram21_right_eq box12898_8_gram22_checked box12898_8_gram53_checked

def box12898_8_gram1 : Tree 12 := .split 0 0x0 7 8 (120345657927845) box12898_8_gram2 box12898_8_gram21
private theorem box12898_8_gram1_checked : box12898_8_gram1.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box12898_8_gram1_run box12898_8_gram1_left_eq box12898_8_gram1_right_eq box12898_8_gram2_checked box12898_8_gram21_checked

private def box12898_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_8_gram0_right.bind (run row12898Orientation.signs 11 0x8196918661949183816364a163a761a793b6b6736173))).map Grid.toRows)
private def box12898_8_gram60_run0 : Option (Grid 12) := box12898_8_gram60_run0Rows.map Grid.ofRows
private theorem box12898_8_gram60_run0_eq : (box12898_8_gram0_right.bind (run row12898Orientation.signs 11 0x8196918661949183816364a163a761a793b6b6736173)) = box12898_8_gram60_run0 := by decide +kernel

private theorem box12898_8_gram60_run : box12898_8_gram0_right.bind (run row12898Orientation.signs 11 0x8196918661949183816364a163a761a793b6b6736173) = box12898_8_gram60_run0 :=
  box12898_8_gram60_run0_eq

def box12898_8_gram60 : Tree 12 := .close 11 0x8196918661949183816364a163a761a793b6b6736173
private theorem box12898_8_gram60_checked : box12898_8_gram60.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box12898_8_gram60_run (by decide +kernel)

def box12898_8_gram0 : Tree 12 := .split 8 0x2130906260323260a94260323260b295 6 7 (114671920349500) box12898_8_gram1 box12898_8_gram60
private theorem box12898_8_gram0_checked : box12898_8_gram0.checkToFrom row12898Orientation.signs (fun _ => false) box12898_8_start = true :=
  Tree.checkToFrom_split_eq box12898_8_gram0_run box12898_8_gram0_left_eq box12898_8_gram0_right_eq box12898_8_gram1_checked box12898_8_gram60_checked

def box12898_8 : CoherenceTree 12 := .box box12898_8_gram0

theorem box12898_8_checked : box12898_8.withAngles row12898Pattern row12898Orientation.signs row12898Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12898Pattern) (s := row12898Orientation.signs) (cuts := row12898Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box12898_8_gram0)
    box12898_8_start_eq box12898_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
