module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30654 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30654_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30654Pattern row30654Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box30654_10_start : Option (Grid 12) := box30654_10_startRows.map Grid.ofRows
private theorem box30654_10_start_eq : (some (angleStart row30654Pattern row30654Cuts (207482242207841, 207851678114774))) = box30654_10_start := by decide +kernel

private def box30654_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_start.bind (run row30654Orientation.signs 2 0x53b8a384))).map Grid.toRows)
private def box30654_10_gram0_run0 : Option (Grid 12) := box30654_10_gram0_run0Rows.map Grid.ofRows
private theorem box30654_10_gram0_run0_eq : (box30654_10_start.bind (run row30654Orientation.signs 2 0x53b8a384)) = box30654_10_gram0_run0 := by decide +kernel

private theorem box30654_10_gram0_run : box30654_10_start.bind (run row30654Orientation.signs 2 0x53b8a384) = box30654_10_gram0_run0 :=
  box30654_10_gram0_run0_eq

private def box30654_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram0_run0 0 0 6 7 (114965182942012) false).map Grid.toRows)
private def box30654_10_gram0_left : Option (Grid 12) := box30654_10_gram0_leftRows.map Grid.ofRows
private theorem box30654_10_gram0_left_eq : splitChild? row30654Orientation.signs box30654_10_gram0_run0 0 0 6 7 (114965182942012) false = box30654_10_gram0_left := by decide +kernel

private def box30654_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram0_run0 0 0 6 7 (114965182942012) true).map Grid.toRows)
private def box30654_10_gram0_right : Option (Grid 12) := box30654_10_gram0_rightRows.map Grid.ofRows
private theorem box30654_10_gram0_right_eq : splitChild? row30654Orientation.signs box30654_10_gram0_run0 0 0 6 7 (114965182942012) true = box30654_10_gram0_right := by decide +kernel

private def box30654_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram0_left.bind (run row30654Orientation.signs 1 0x6472))).map Grid.toRows)
private def box30654_10_gram1_run0 : Option (Grid 12) := box30654_10_gram1_run0Rows.map Grid.ofRows
private theorem box30654_10_gram1_run0_eq : (box30654_10_gram0_left.bind (run row30654Orientation.signs 1 0x6472)) = box30654_10_gram1_run0 := by decide +kernel

private theorem box30654_10_gram1_run : box30654_10_gram0_left.bind (run row30654Orientation.signs 1 0x6472) = box30654_10_gram1_run0 :=
  box30654_10_gram1_run0_eq

private def box30654_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram1_run0 0 0 6 8 (-114965182942013) false).map Grid.toRows)
private def box30654_10_gram1_left : Option (Grid 12) := box30654_10_gram1_leftRows.map Grid.ofRows
private theorem box30654_10_gram1_left_eq : splitChild? row30654Orientation.signs box30654_10_gram1_run0 0 0 6 8 (-114965182942013) false = box30654_10_gram1_left := by decide +kernel

private def box30654_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram1_run0 0 0 6 8 (-114965182942013) true).map Grid.toRows)
private def box30654_10_gram1_right : Option (Grid 12) := box30654_10_gram1_rightRows.map Grid.ofRows
private theorem box30654_10_gram1_right_eq : splitChild? row30654Orientation.signs box30654_10_gram1_run0 0 0 6 8 (-114965182942013) true = box30654_10_gram1_right := by decide +kernel

private def box30654_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram1_left.bind (run row30654Orientation.signs 1 0x63b8))).map Grid.toRows)
private def box30654_10_gram2_run0 : Option (Grid 12) := box30654_10_gram2_run0Rows.map Grid.ofRows
private theorem box30654_10_gram2_run0_eq : (box30654_10_gram1_left.bind (run row30654Orientation.signs 1 0x63b8)) = box30654_10_gram2_run0 := by decide +kernel

private theorem box30654_10_gram2_run : box30654_10_gram1_left.bind (run row30654Orientation.signs 1 0x63b8) = box30654_10_gram2_run0 :=
  box30654_10_gram2_run0_eq

private def box30654_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram2_run0 0 0 6 7 (69685450903131) false).map Grid.toRows)
private def box30654_10_gram2_left : Option (Grid 12) := box30654_10_gram2_leftRows.map Grid.ofRows
private theorem box30654_10_gram2_left_eq : splitChild? row30654Orientation.signs box30654_10_gram2_run0 0 0 6 7 (69685450903131) false = box30654_10_gram2_left := by decide +kernel

private def box30654_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram2_run0 0 0 6 7 (69685450903131) true).map Grid.toRows)
private def box30654_10_gram2_right : Option (Grid 12) := box30654_10_gram2_rightRows.map Grid.ofRows
private theorem box30654_10_gram2_right_eq : splitChild? row30654Orientation.signs box30654_10_gram2_run0 0 0 6 7 (69685450903131) true = box30654_10_gram2_right := by decide +kernel

private def box30654_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram2_left.bind (run row30654Orientation.signs 7 0xb27676b2b27676b2b27676b2b276))).map Grid.toRows)
private def box30654_10_gram3_run0 : Option (Grid 12) := box30654_10_gram3_run0Rows.map Grid.ofRows
private theorem box30654_10_gram3_run0_eq : (box30654_10_gram2_left.bind (run row30654Orientation.signs 7 0xb27676b2b27676b2b27676b2b276)) = box30654_10_gram3_run0 := by decide +kernel

private theorem box30654_10_gram3_run : box30654_10_gram2_left.bind (run row30654Orientation.signs 7 0xb27676b2b27676b2b27676b2b276) = box30654_10_gram3_run0 :=
  box30654_10_gram3_run0_eq

def box30654_10_gram3 : Tree 12 := .close 7 0xb27676b2b27676b2b27676b2b276
private theorem box30654_10_gram3_checked : box30654_10_gram3.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box30654_10_gram3_run (by decide +kernel)

private def box30654_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram2_right.bind (run row30654Orientation.signs 32 0x96a898a686b3986396b863b896a863a898a6b38686b3b863986396b863a886b3986396b863b863a8a36586b3b86363a8a586a36586b363a8a36586b363a8a384847664b7b46286a764a7a576b276))).map Grid.toRows)
private def box30654_10_gram4_run0 : Option (Grid 12) := box30654_10_gram4_run0Rows.map Grid.ofRows
private theorem box30654_10_gram4_run0_eq : (box30654_10_gram2_right.bind (run row30654Orientation.signs 32 0x96a898a686b3986396b863b896a863a898a6b38686b3b863986396b863a886b3986396b863b863a8a36586b3b86363a8a586a36586b363a8a36586b363a8a384847664b7b46286a764a7a576b276)) = box30654_10_gram4_run0 := by decide +kernel

private def box30654_10_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram4_run0.bind (run row30654Orientation.signs 7 0x96a898a686b3986396b863b896a8))).map Grid.toRows)
private def box30654_10_gram4_run32 : Option (Grid 12) := box30654_10_gram4_run32Rows.map Grid.ofRows
private theorem box30654_10_gram4_run32_eq : (box30654_10_gram4_run0.bind (run row30654Orientation.signs 7 0x96a898a686b3986396b863b896a8)) = box30654_10_gram4_run32 := by decide +kernel

private theorem box30654_10_gram4_run : box30654_10_gram2_right.bind (run row30654Orientation.signs 39 0x96a898a686b3986396b863b896a863a898a6b38686b3b863986396b863a886b3986396b863b863a8a36586b3b86363a8a586a36586b363a8a36586b363a8a384847664b7b46286a764a7a576b276) = box30654_10_gram4_run32 :=
  run_from_eq row30654Orientation.signs 32 7 0x96a898a686b3986396b863b896a863a898a6b38686b3b863986396b863a886b3986396b863b863a8a36586b3b86363a8a586a36586b363a8a36586b363a8a384847664b7b46286a764a7a576b276 box30654_10_gram4_run0_eq (box30654_10_gram4_run32_eq)

def box30654_10_gram4 : Tree 12 := .close 39 0x96a898a686b3986396b863b896a863a898a6b38686b3b863986396b863a886b3986396b863b863a8a36586b3b86363a8a586a36586b363a8a36586b363a8a384847664b7b46286a764a7a576b276
private theorem box30654_10_gram4_checked : box30654_10_gram4.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box30654_10_gram4_run (by decide +kernel)

def box30654_10_gram2 : Tree 12 := .split 1 0x63b8 6 7 (69685450903131) box30654_10_gram3 box30654_10_gram4
private theorem box30654_10_gram2_checked : box30654_10_gram2.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box30654_10_gram2_run box30654_10_gram2_left_eq box30654_10_gram2_right_eq box30654_10_gram3_checked box30654_10_gram4_checked

private theorem box30654_10_gram5_run : box30654_10_gram1_right.bind (run row30654Orientation.signs 0 0x0) = box30654_10_gram1_right :=
  run_from_zero row30654Orientation.signs 0 box30654_10_gram1_right

private def box30654_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram1_right 0 0 6 8 (-69685450903132) false).map Grid.toRows)
private def box30654_10_gram5_left : Option (Grid 12) := box30654_10_gram5_leftRows.map Grid.ofRows
private theorem box30654_10_gram5_left_eq : splitChild? row30654Orientation.signs box30654_10_gram1_right 0 0 6 8 (-69685450903132) false = box30654_10_gram5_left := by decide +kernel

private def box30654_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram1_right 0 0 6 8 (-69685450903132) true).map Grid.toRows)
private def box30654_10_gram5_right : Option (Grid 12) := box30654_10_gram5_rightRows.map Grid.ofRows
private theorem box30654_10_gram5_right_eq : splitChild? row30654Orientation.signs box30654_10_gram1_right 0 0 6 8 (-69685450903132) true = box30654_10_gram5_right := by decide +kernel

private def box30654_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram5_left.bind (run row30654Orientation.signs 1 0x63b8))).map Grid.toRows)
private def box30654_10_gram6_run0 : Option (Grid 12) := box30654_10_gram6_run0Rows.map Grid.ofRows
private theorem box30654_10_gram6_run0_eq : (box30654_10_gram5_left.bind (run row30654Orientation.signs 1 0x63b8)) = box30654_10_gram6_run0 := by decide +kernel

private theorem box30654_10_gram6_run : box30654_10_gram5_left.bind (run row30654Orientation.signs 1 0x63b8) = box30654_10_gram6_run0 :=
  box30654_10_gram6_run0_eq

private def box30654_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram6_run0 0 0 6 7 (69685450903131) false).map Grid.toRows)
private def box30654_10_gram6_left : Option (Grid 12) := box30654_10_gram6_leftRows.map Grid.ofRows
private theorem box30654_10_gram6_left_eq : splitChild? row30654Orientation.signs box30654_10_gram6_run0 0 0 6 7 (69685450903131) false = box30654_10_gram6_left := by decide +kernel

private def box30654_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram6_run0 0 0 6 7 (69685450903131) true).map Grid.toRows)
private def box30654_10_gram6_right : Option (Grid 12) := box30654_10_gram6_rightRows.map Grid.ofRows
private theorem box30654_10_gram6_right_eq : splitChild? row30654Orientation.signs box30654_10_gram6_run0 0 0 6 7 (69685450903131) true = box30654_10_gram6_right := by decide +kernel

private def box30654_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram6_left.bind (run row30654Orientation.signs 7 0xb27676b2b27676b2b27676b2b276))).map Grid.toRows)
private def box30654_10_gram7_run0 : Option (Grid 12) := box30654_10_gram7_run0Rows.map Grid.ofRows
private theorem box30654_10_gram7_run0_eq : (box30654_10_gram6_left.bind (run row30654Orientation.signs 7 0xb27676b2b27676b2b27676b2b276)) = box30654_10_gram7_run0 := by decide +kernel

private theorem box30654_10_gram7_run : box30654_10_gram6_left.bind (run row30654Orientation.signs 7 0xb27676b2b27676b2b27676b2b276) = box30654_10_gram7_run0 :=
  box30654_10_gram7_run0_eq

def box30654_10_gram7 : Tree 12 := .close 7 0xb27676b2b27676b2b27676b2b276
private theorem box30654_10_gram7_checked : box30654_10_gram7.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box30654_10_gram7_run (by decide +kernel)

private def box30654_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram6_right.bind (run row30654Orientation.signs 1 0x64a7))).map Grid.toRows)
private def box30654_10_gram8_run0 : Option (Grid 12) := box30654_10_gram8_run0Rows.map Grid.ofRows
private theorem box30654_10_gram8_run0_eq : (box30654_10_gram6_right.bind (run row30654Orientation.signs 1 0x64a7)) = box30654_10_gram8_run0 := by decide +kernel

private theorem box30654_10_gram8_run : box30654_10_gram6_right.bind (run row30654Orientation.signs 1 0x64a7) = box30654_10_gram8_run0 :=
  box30654_10_gram8_run0_eq

private def box30654_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram8_run0 0 0 6 7 (92325316922571) false).map Grid.toRows)
private def box30654_10_gram8_left : Option (Grid 12) := box30654_10_gram8_leftRows.map Grid.ofRows
private theorem box30654_10_gram8_left_eq : splitChild? row30654Orientation.signs box30654_10_gram8_run0 0 0 6 7 (92325316922571) false = box30654_10_gram8_left := by decide +kernel

private def box30654_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram8_run0 0 0 6 7 (92325316922571) true).map Grid.toRows)
private def box30654_10_gram8_right : Option (Grid 12) := box30654_10_gram8_rightRows.map Grid.ofRows
private theorem box30654_10_gram8_right_eq : splitChild? row30654Orientation.signs box30654_10_gram8_run0 0 0 6 7 (92325316922571) true = box30654_10_gram8_right := by decide +kernel

private def box30654_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram8_left.bind (run row30654Orientation.signs 3 0xba72b462b276))).map Grid.toRows)
private def box30654_10_gram9_run0 : Option (Grid 12) := box30654_10_gram9_run0Rows.map Grid.ofRows
private theorem box30654_10_gram9_run0_eq : (box30654_10_gram8_left.bind (run row30654Orientation.signs 3 0xba72b462b276)) = box30654_10_gram9_run0 := by decide +kernel

private theorem box30654_10_gram9_run : box30654_10_gram8_left.bind (run row30654Orientation.signs 3 0xba72b462b276) = box30654_10_gram9_run0 :=
  box30654_10_gram9_run0_eq

private def box30654_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram9_run0 0 0 6 8 (-92325316922573) false).map Grid.toRows)
private def box30654_10_gram9_left : Option (Grid 12) := box30654_10_gram9_leftRows.map Grid.ofRows
private theorem box30654_10_gram9_left_eq : splitChild? row30654Orientation.signs box30654_10_gram9_run0 0 0 6 8 (-92325316922573) false = box30654_10_gram9_left := by decide +kernel

private def box30654_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram9_run0 0 0 6 8 (-92325316922573) true).map Grid.toRows)
private def box30654_10_gram9_right : Option (Grid 12) := box30654_10_gram9_rightRows.map Grid.ofRows
private theorem box30654_10_gram9_right_eq : splitChild? row30654Orientation.signs box30654_10_gram9_run0 0 0 6 8 (-92325316922573) true = box30654_10_gram9_right := by decide +kernel

private def box30654_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram9_left.bind (run row30654Orientation.signs 7 0xba5363a853a8a36563b863a8a586))).map Grid.toRows)
private def box30654_10_gram10_run0 : Option (Grid 12) := box30654_10_gram10_run0Rows.map Grid.ofRows
private theorem box30654_10_gram10_run0_eq : (box30654_10_gram9_left.bind (run row30654Orientation.signs 7 0xba5363a853a8a36563b863a8a586)) = box30654_10_gram10_run0 := by decide +kernel

private theorem box30654_10_gram10_run : box30654_10_gram9_left.bind (run row30654Orientation.signs 7 0xba5363a853a8a36563b863a8a586) = box30654_10_gram10_run0 :=
  box30654_10_gram10_run0_eq

private def box30654_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram10_run0 0 0 6 7 (81005383912851) false).map Grid.toRows)
private def box30654_10_gram10_left : Option (Grid 12) := box30654_10_gram10_leftRows.map Grid.ofRows
private theorem box30654_10_gram10_left_eq : splitChild? row30654Orientation.signs box30654_10_gram10_run0 0 0 6 7 (81005383912851) false = box30654_10_gram10_left := by decide +kernel

private def box30654_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram10_run0 0 0 6 7 (81005383912851) true).map Grid.toRows)
private def box30654_10_gram10_right : Option (Grid 12) := box30654_10_gram10_rightRows.map Grid.ofRows
private theorem box30654_10_gram10_right_eq : splitChild? row30654Orientation.signs box30654_10_gram10_run0 0 0 6 7 (81005383912851) true = box30654_10_gram10_right := by decide +kernel

private def box30654_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram10_left.bind (run row30654Orientation.signs 4 0xa4b964b7ba76b276))).map Grid.toRows)
private def box30654_10_gram11_run0 : Option (Grid 12) := box30654_10_gram11_run0Rows.map Grid.ofRows
private theorem box30654_10_gram11_run0_eq : (box30654_10_gram10_left.bind (run row30654Orientation.signs 4 0xa4b964b7ba76b276)) = box30654_10_gram11_run0 := by decide +kernel

private theorem box30654_10_gram11_run : box30654_10_gram10_left.bind (run row30654Orientation.signs 4 0xa4b964b7ba76b276) = box30654_10_gram11_run0 :=
  box30654_10_gram11_run0_eq

private def box30654_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram11_run0 0 0 6 8 (-103645249932293) false).map Grid.toRows)
private def box30654_10_gram11_left : Option (Grid 12) := box30654_10_gram11_leftRows.map Grid.ofRows
private theorem box30654_10_gram11_left_eq : splitChild? row30654Orientation.signs box30654_10_gram11_run0 0 0 6 8 (-103645249932293) false = box30654_10_gram11_left := by decide +kernel

private def box30654_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram11_run0 0 0 6 8 (-103645249932293) true).map Grid.toRows)
private def box30654_10_gram11_right : Option (Grid 12) := box30654_10_gram11_rightRows.map Grid.ofRows
private theorem box30654_10_gram11_right_eq : splitChild? row30654Orientation.signs box30654_10_gram11_run0 0 0 6 8 (-103645249932293) true = box30654_10_gram11_right := by decide +kernel

private def box30654_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram11_left.bind (run row30654Orientation.signs 28 0x532121303120321032b65276317571a421a463b853b873b67586b386a175a1657154b86363b863a853a842a7a2b675a654a6ba86a786a586))).map Grid.toRows)
private def box30654_10_gram12_run0 : Option (Grid 12) := box30654_10_gram12_run0Rows.map Grid.ofRows
private theorem box30654_10_gram12_run0_eq : (box30654_10_gram11_left.bind (run row30654Orientation.signs 28 0x532121303120321032b65276317571a421a463b853b873b67586b386a175a1657154b86363b863a853a842a7a2b675a654a6ba86a786a586)) = box30654_10_gram12_run0 := by decide +kernel

private theorem box30654_10_gram12_run : box30654_10_gram11_left.bind (run row30654Orientation.signs 28 0x532121303120321032b65276317571a421a463b853b873b67586b386a175a1657154b86363b863a853a842a7a2b675a654a6ba86a786a586) = box30654_10_gram12_run0 :=
  box30654_10_gram12_run0_eq

def box30654_10_gram12 : Tree 12 := .close 28 0x532121303120321032b65276317571a421a463b853b873b67586b386a175a1657154b86363b863a853a842a7a2b675a654a6ba86a786a586
private theorem box30654_10_gram12_checked : box30654_10_gram12.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box30654_10_gram12_run (by decide +kernel)

private def box30654_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram11_right.bind (run row30654Orientation.signs 31 0xa0434082a04280424051437680b350b3a083b082b0628032a3b632b654a673868276b3a963b853b863a853a842a7a2b682b6b5a6ba86a586b87684768463))).map Grid.toRows)
private def box30654_10_gram13_run0 : Option (Grid 12) := box30654_10_gram13_run0Rows.map Grid.ofRows
private theorem box30654_10_gram13_run0_eq : (box30654_10_gram11_right.bind (run row30654Orientation.signs 31 0xa0434082a04280424051437680b350b3a083b082b0628032a3b632b654a673868276b3a963b853b863a853a842a7a2b682b6b5a6ba86a586b87684768463)) = box30654_10_gram13_run0 := by decide +kernel

private theorem box30654_10_gram13_run : box30654_10_gram11_right.bind (run row30654Orientation.signs 31 0xa0434082a04280424051437680b350b3a083b082b0628032a3b632b654a673868276b3a963b853b863a853a842a7a2b682b6b5a6ba86a586b87684768463) = box30654_10_gram13_run0 :=
  box30654_10_gram13_run0_eq

def box30654_10_gram13 : Tree 12 := .close 31 0xa0434082a04280424051437680b350b3a083b082b0628032a3b632b654a673868276b3a963b853b863a853a842a7a2b682b6b5a6ba86a586b87684768463
private theorem box30654_10_gram13_checked : box30654_10_gram13.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box30654_10_gram13_run (by decide +kernel)

def box30654_10_gram11 : Tree 12 := .split 4 0xa4b964b7ba76b276 6 8 (-103645249932293) box30654_10_gram12 box30654_10_gram13
private theorem box30654_10_gram11_checked : box30654_10_gram11.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box30654_10_gram11_run box30654_10_gram11_left_eq box30654_10_gram11_right_eq box30654_10_gram12_checked box30654_10_gram13_checked

private def box30654_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram10_right.bind (run row30654Orientation.signs 7 0xb4767364a4b964b764a7ba76b276))).map Grid.toRows)
private def box30654_10_gram14_run0 : Option (Grid 12) := box30654_10_gram14_run0Rows.map Grid.ofRows
private theorem box30654_10_gram14_run0_eq : (box30654_10_gram10_right.bind (run row30654Orientation.signs 7 0xb4767364a4b964b764a7ba76b276)) = box30654_10_gram14_run0 := by decide +kernel

private theorem box30654_10_gram14_run : box30654_10_gram10_right.bind (run row30654Orientation.signs 7 0xb4767364a4b964b764a7ba76b276) = box30654_10_gram14_run0 :=
  box30654_10_gram14_run0_eq

private def box30654_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram14_run0 0 0 6 8 (-103645249932293) false).map Grid.toRows)
private def box30654_10_gram14_left : Option (Grid 12) := box30654_10_gram14_leftRows.map Grid.ofRows
private theorem box30654_10_gram14_left_eq : splitChild? row30654Orientation.signs box30654_10_gram14_run0 0 0 6 8 (-103645249932293) false = box30654_10_gram14_left := by decide +kernel

private def box30654_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram14_run0 0 0 6 8 (-103645249932293) true).map Grid.toRows)
private def box30654_10_gram14_right : Option (Grid 12) := box30654_10_gram14_rightRows.map Grid.ofRows
private theorem box30654_10_gram14_right_eq : splitChild? row30654Orientation.signs box30654_10_gram14_run0 0 0 6 8 (-103645249932293) true = box30654_10_gram14_right := by decide +kernel

private def box30654_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram14_left.bind (run row30654Orientation.signs 25 0x321032b631a421a44387a3b67386a17571547563a4b9b3a963b853b863a853a8a2b654a6ba86a586758673868476a185b863))).map Grid.toRows)
private def box30654_10_gram15_run0 : Option (Grid 12) := box30654_10_gram15_run0Rows.map Grid.ofRows
private theorem box30654_10_gram15_run0_eq : (box30654_10_gram14_left.bind (run row30654Orientation.signs 25 0x321032b631a421a44387a3b67386a17571547563a4b9b3a963b853b863a853a8a2b654a6ba86a586758673868476a185b863)) = box30654_10_gram15_run0 := by decide +kernel

private theorem box30654_10_gram15_run : box30654_10_gram14_left.bind (run row30654Orientation.signs 25 0x321032b631a421a44387a3b67386a17571547563a4b9b3a963b853b863a853a8a2b654a6ba86a586758673868476a185b863) = box30654_10_gram15_run0 :=
  box30654_10_gram15_run0_eq

def box30654_10_gram15 : Tree 12 := .close 25 0x321032b631a421a44387a3b67386a17571547563a4b9b3a963b853b863a853a8a2b654a6ba86a586758673868476a185b863
private theorem box30654_10_gram15_checked : box30654_10_gram15.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box30654_10_gram15_run (by decide +kernel)

private def box30654_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram14_right.bind (run row30654Orientation.signs 29 0x5431312032104376317571a421a4736432b654a6758673864376a175a1657154a4b9b3a963a853a864a742a7a2b675a654a6a786a58675867386))).map Grid.toRows)
private def box30654_10_gram16_run0 : Option (Grid 12) := box30654_10_gram16_run0Rows.map Grid.ofRows
private theorem box30654_10_gram16_run0_eq : (box30654_10_gram14_right.bind (run row30654Orientation.signs 29 0x5431312032104376317571a421a4736432b654a6758673864376a175a1657154a4b9b3a963a853a864a742a7a2b675a654a6a786a58675867386)) = box30654_10_gram16_run0 := by decide +kernel

private theorem box30654_10_gram16_run : box30654_10_gram14_right.bind (run row30654Orientation.signs 29 0x5431312032104376317571a421a4736432b654a6758673864376a175a1657154a4b9b3a963a853a864a742a7a2b675a654a6a786a58675867386) = box30654_10_gram16_run0 :=
  box30654_10_gram16_run0_eq

def box30654_10_gram16 : Tree 12 := .close 29 0x5431312032104376317571a421a4736432b654a6758673864376a175a1657154a4b9b3a963a853a864a742a7a2b675a654a6a786a58675867386
private theorem box30654_10_gram16_checked : box30654_10_gram16.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box30654_10_gram16_run (by decide +kernel)

def box30654_10_gram14 : Tree 12 := .split 7 0xb4767364a4b964b764a7ba76b276 6 8 (-103645249932293) box30654_10_gram15 box30654_10_gram16
private theorem box30654_10_gram14_checked : box30654_10_gram14.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box30654_10_gram14_run box30654_10_gram14_left_eq box30654_10_gram14_right_eq box30654_10_gram15_checked box30654_10_gram16_checked

def box30654_10_gram10 : Tree 12 := .split 7 0xba5363a853a8a36563b863a8a586 6 7 (81005383912851) box30654_10_gram11 box30654_10_gram14
private theorem box30654_10_gram10_checked : box30654_10_gram10.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box30654_10_gram10_run box30654_10_gram10_left_eq box30654_10_gram10_right_eq box30654_10_gram11_checked box30654_10_gram14_checked

private def box30654_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram9_right.bind (run row30654Orientation.signs 5 0xa365ba72a786a5866385))).map Grid.toRows)
private def box30654_10_gram17_run0 : Option (Grid 12) := box30654_10_gram17_run0Rows.map Grid.ofRows
private theorem box30654_10_gram17_run0_eq : (box30654_10_gram9_right.bind (run row30654Orientation.signs 5 0xa365ba72a786a5866385)) = box30654_10_gram17_run0 := by decide +kernel

private theorem box30654_10_gram17_run : box30654_10_gram9_right.bind (run row30654Orientation.signs 5 0xa365ba72a786a5866385) = box30654_10_gram17_run0 :=
  box30654_10_gram17_run0_eq

private def box30654_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram17_run0 0 0 6 8 (-81005383912853) false).map Grid.toRows)
private def box30654_10_gram17_left : Option (Grid 12) := box30654_10_gram17_leftRows.map Grid.ofRows
private theorem box30654_10_gram17_left_eq : splitChild? row30654Orientation.signs box30654_10_gram17_run0 0 0 6 8 (-81005383912853) false = box30654_10_gram17_left := by decide +kernel

private def box30654_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram17_run0 0 0 6 8 (-81005383912853) true).map Grid.toRows)
private def box30654_10_gram17_right : Option (Grid 12) := box30654_10_gram17_rightRows.map Grid.ofRows
private theorem box30654_10_gram17_right_eq : splitChild? row30654Orientation.signs box30654_10_gram17_run0 0 0 6 8 (-81005383912853) true = box30654_10_gram17_right := by decide +kernel

private def box30654_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram17_left.bind (run row30654Orientation.signs 9 0xa4b9b3a963a853a882b675a6ba86a586b876))).map Grid.toRows)
private def box30654_10_gram18_run0 : Option (Grid 12) := box30654_10_gram18_run0Rows.map Grid.ofRows
private theorem box30654_10_gram18_run0_eq : (box30654_10_gram17_left.bind (run row30654Orientation.signs 9 0xa4b9b3a963a853a882b675a6ba86a586b876)) = box30654_10_gram18_run0 := by decide +kernel

private theorem box30654_10_gram18_run : box30654_10_gram17_left.bind (run row30654Orientation.signs 9 0xa4b9b3a963a853a882b675a6ba86a586b876) = box30654_10_gram18_run0 :=
  box30654_10_gram18_run0_eq

private def box30654_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram18_run0 0 0 6 7 (81005383912851) false).map Grid.toRows)
private def box30654_10_gram18_left : Option (Grid 12) := box30654_10_gram18_leftRows.map Grid.ofRows
private theorem box30654_10_gram18_left_eq : splitChild? row30654Orientation.signs box30654_10_gram18_run0 0 0 6 7 (81005383912851) false = box30654_10_gram18_left := by decide +kernel

private def box30654_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram18_run0 0 0 6 7 (81005383912851) true).map Grid.toRows)
private def box30654_10_gram18_right : Option (Grid 12) := box30654_10_gram18_rightRows.map Grid.ofRows
private theorem box30654_10_gram18_right_eq : splitChild? row30654Orientation.signs box30654_10_gram18_run0 0 0 6 7 (81005383912851) true = box30654_10_gram18_right := by decide +kernel

private def box30654_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram18_left.bind (run row30654Orientation.signs 32 0xa074a064a07370636042405150b3a0836073b082708280b3b082b0626073703232b654a6a38673868053b3a963b853b864b764a742a7b5a6a786ba76b876b2768276))).map Grid.toRows)
private def box30654_10_gram19_run0 : Option (Grid 12) := box30654_10_gram19_run0Rows.map Grid.ofRows
private theorem box30654_10_gram19_run0_eq : (box30654_10_gram18_left.bind (run row30654Orientation.signs 32 0xa074a064a07370636042405150b3a0836073b082708280b3b082b0626073703232b654a6a38673868053b3a963b853b864b764a742a7b5a6a786ba76b876b2768276)) = box30654_10_gram19_run0 := by decide +kernel

private def box30654_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram19_run0.bind (run row30654Orientation.signs 1 0xa074))).map Grid.toRows)
private def box30654_10_gram19_run32 : Option (Grid 12) := box30654_10_gram19_run32Rows.map Grid.ofRows
private theorem box30654_10_gram19_run32_eq : (box30654_10_gram19_run0.bind (run row30654Orientation.signs 1 0xa074)) = box30654_10_gram19_run32 := by decide +kernel

private theorem box30654_10_gram19_run : box30654_10_gram18_left.bind (run row30654Orientation.signs 33 0xa074a064a07370636042405150b3a0836073b082708280b3b082b0626073703232b654a6a38673868053b3a963b853b864b764a742a7b5a6a786ba76b876b2768276) = box30654_10_gram19_run32 :=
  run_from_eq row30654Orientation.signs 32 1 0xa074a064a07370636042405150b3a0836073b082708280b3b082b0626073703232b654a6a38673868053b3a963b853b864b764a742a7b5a6a786ba76b876b2768276 box30654_10_gram19_run0_eq (box30654_10_gram19_run32_eq)

def box30654_10_gram19 : Tree 12 := .close 33 0xa074a064a07370636042405150b3a0836073b082708280b3b082b0626073703232b654a6a38673868053b3a963b853b864b764a742a7b5a6a786ba76b876b2768276
private theorem box30654_10_gram19_checked : box30654_10_gram19.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box30654_10_gram19_run (by decide +kernel)

private def box30654_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram18_right.bind (run row30654Orientation.signs 21 0x7043735143513120317571a421a4a175a174715432b654a6738663b864b742b764a7a2b6a7867586b276))).map Grid.toRows)
private def box30654_10_gram20_run0 : Option (Grid 12) := box30654_10_gram20_run0Rows.map Grid.ofRows
private theorem box30654_10_gram20_run0_eq : (box30654_10_gram18_right.bind (run row30654Orientation.signs 21 0x7043735143513120317571a421a4a175a174715432b654a6738663b864b742b764a7a2b6a7867586b276)) = box30654_10_gram20_run0 := by decide +kernel

private theorem box30654_10_gram20_run : box30654_10_gram18_right.bind (run row30654Orientation.signs 21 0x7043735143513120317571a421a4a175a174715432b654a6738663b864b742b764a7a2b6a7867586b276) = box30654_10_gram20_run0 :=
  box30654_10_gram20_run0_eq

def box30654_10_gram20 : Tree 12 := .close 21 0x7043735143513120317571a421a4a175a174715432b654a6738663b864b742b764a7a2b6a7867586b276
private theorem box30654_10_gram20_checked : box30654_10_gram20.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box30654_10_gram20_run (by decide +kernel)

def box30654_10_gram18 : Tree 12 := .split 9 0xa4b9b3a963a853a882b675a6ba86a586b876 6 7 (81005383912851) box30654_10_gram19 box30654_10_gram20
private theorem box30654_10_gram18_checked : box30654_10_gram18.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box30654_10_gram18_run box30654_10_gram18_left_eq box30654_10_gram18_right_eq box30654_10_gram19_checked box30654_10_gram20_checked

private def box30654_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram17_right.bind (run row30654Orientation.signs 9 0xa4b9b3a9ba86ba8563a882b675a6a586b876))).map Grid.toRows)
private def box30654_10_gram21_run0 : Option (Grid 12) := box30654_10_gram21_run0Rows.map Grid.ofRows
private theorem box30654_10_gram21_run0_eq : (box30654_10_gram17_right.bind (run row30654Orientation.signs 9 0xa4b9b3a9ba86ba8563a882b675a6a586b876)) = box30654_10_gram21_run0 := by decide +kernel

private theorem box30654_10_gram21_run : box30654_10_gram17_right.bind (run row30654Orientation.signs 9 0xa4b9b3a9ba86ba8563a882b675a6a586b876) = box30654_10_gram21_run0 :=
  box30654_10_gram21_run0_eq

private def box30654_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram21_run0 0 0 6 7 (81005383912851) false).map Grid.toRows)
private def box30654_10_gram21_left : Option (Grid 12) := box30654_10_gram21_leftRows.map Grid.ofRows
private theorem box30654_10_gram21_left_eq : splitChild? row30654Orientation.signs box30654_10_gram21_run0 0 0 6 7 (81005383912851) false = box30654_10_gram21_left := by decide +kernel

private def box30654_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram21_run0 0 0 6 7 (81005383912851) true).map Grid.toRows)
private def box30654_10_gram21_right : Option (Grid 12) := box30654_10_gram21_rightRows.map Grid.ofRows
private theorem box30654_10_gram21_right_eq : splitChild? row30654Orientation.signs box30654_10_gram21_run0 0 0 6 7 (81005383912851) true = box30654_10_gram21_right := by decide +kernel

private def box30654_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram21_left.bind (run row30654Orientation.signs 1 0xb276))).map Grid.toRows)
private def box30654_10_gram22_run0 : Option (Grid 12) := box30654_10_gram22_run0Rows.map Grid.ofRows
private theorem box30654_10_gram22_run0_eq : (box30654_10_gram21_left.bind (run row30654Orientation.signs 1 0xb276)) = box30654_10_gram22_run0 := by decide +kernel

private theorem box30654_10_gram22_run : box30654_10_gram21_left.bind (run row30654Orientation.signs 1 0xb276) = box30654_10_gram22_run0 :=
  box30654_10_gram22_run0_eq

private def box30654_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram22_run0 0 0 6 8 (-75345417407993) false).map Grid.toRows)
private def box30654_10_gram22_left : Option (Grid 12) := box30654_10_gram22_leftRows.map Grid.ofRows
private theorem box30654_10_gram22_left_eq : splitChild? row30654Orientation.signs box30654_10_gram22_run0 0 0 6 8 (-75345417407993) false = box30654_10_gram22_left := by decide +kernel

private def box30654_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram22_run0 0 0 6 8 (-75345417407993) true).map Grid.toRows)
private def box30654_10_gram22_right : Option (Grid 12) := box30654_10_gram22_rightRows.map Grid.ofRows
private theorem box30654_10_gram22_right_eq : splitChild? row30654Orientation.signs box30654_10_gram22_run0 0 0 6 8 (-75345417407993) true = box30654_10_gram22_right := by decide +kernel

private def box30654_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram22_left.bind (run row30654Orientation.signs 30 0x52415231213031203210317571a421a4738632b5a175a165715454a2a4b9b3a963b853b853a854a742a75287a2b6b5a6ba86a786a5867586b8768276))).map Grid.toRows)
private def box30654_10_gram23_run0 : Option (Grid 12) := box30654_10_gram23_run0Rows.map Grid.ofRows
private theorem box30654_10_gram23_run0_eq : (box30654_10_gram22_left.bind (run row30654Orientation.signs 30 0x52415231213031203210317571a421a4738632b5a175a165715454a2a4b9b3a963b853b853a854a742a75287a2b6b5a6ba86a786a5867586b8768276)) = box30654_10_gram23_run0 := by decide +kernel

private theorem box30654_10_gram23_run : box30654_10_gram22_left.bind (run row30654Orientation.signs 30 0x52415231213031203210317571a421a4738632b5a175a165715454a2a4b9b3a963b853b853a854a742a75287a2b6b5a6ba86a786a5867586b8768276) = box30654_10_gram23_run0 :=
  box30654_10_gram23_run0_eq

def box30654_10_gram23 : Tree 12 := .close 30 0x52415231213031203210317571a421a4738632b5a175a165715454a2a4b9b3a963b853b853a854a742a75287a2b6b5a6ba86a786a5867586b8768276
private theorem box30654_10_gram23_checked : box30654_10_gram23.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box30654_10_gram23_run (by decide +kernel)

private def box30654_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram22_right.bind (run row30654Orientation.signs 32 0x532121303120321031b521a4b184a1522130b4a6847632b5a17581753175715454a2b152a4b9b3a953b864a742a75287a2b6b5a6ba86a786a58675867386b8768276))).map Grid.toRows)
private def box30654_10_gram24_run0 : Option (Grid 12) := box30654_10_gram24_run0Rows.map Grid.ofRows
private theorem box30654_10_gram24_run0_eq : (box30654_10_gram22_right.bind (run row30654Orientation.signs 32 0x532121303120321031b521a4b184a1522130b4a6847632b5a17581753175715454a2b152a4b9b3a953b864a742a75287a2b6b5a6ba86a786a58675867386b8768276)) = box30654_10_gram24_run0 := by decide +kernel

private def box30654_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram24_run0.bind (run row30654Orientation.signs 1 0x5321))).map Grid.toRows)
private def box30654_10_gram24_run32 : Option (Grid 12) := box30654_10_gram24_run32Rows.map Grid.ofRows
private theorem box30654_10_gram24_run32_eq : (box30654_10_gram24_run0.bind (run row30654Orientation.signs 1 0x5321)) = box30654_10_gram24_run32 := by decide +kernel

private theorem box30654_10_gram24_run : box30654_10_gram22_right.bind (run row30654Orientation.signs 33 0x532121303120321031b521a4b184a1522130b4a6847632b5a17581753175715454a2b152a4b9b3a953b864a742a75287a2b6b5a6ba86a786a58675867386b8768276) = box30654_10_gram24_run32 :=
  run_from_eq row30654Orientation.signs 32 1 0x532121303120321031b521a4b184a1522130b4a6847632b5a17581753175715454a2b152a4b9b3a953b864a742a75287a2b6b5a6ba86a786a58675867386b8768276 box30654_10_gram24_run0_eq (box30654_10_gram24_run32_eq)

def box30654_10_gram24 : Tree 12 := .close 33 0x532121303120321031b521a4b184a1522130b4a6847632b5a17581753175715454a2b152a4b9b3a953b864a742a75287a2b6b5a6ba86a786a58675867386b8768276
private theorem box30654_10_gram24_checked : box30654_10_gram24.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box30654_10_gram24_run (by decide +kernel)

def box30654_10_gram22 : Tree 12 := .split 1 0xb276 6 8 (-75345417407993) box30654_10_gram23 box30654_10_gram24
private theorem box30654_10_gram22_checked : box30654_10_gram22.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box30654_10_gram22_run box30654_10_gram22_left_eq box30654_10_gram22_right_eq box30654_10_gram23_checked box30654_10_gram24_checked

private def box30654_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram21_right.bind (run row30654Orientation.signs 32 0xb174b1537153b143435131203210317571a421a4a17571a4a175715432b654a673864386b4768476a18563b853b864b742b764a742a7a2b6a7867586b876b276))).map Grid.toRows)
private def box30654_10_gram25_run0 : Option (Grid 12) := box30654_10_gram25_run0Rows.map Grid.ofRows
private theorem box30654_10_gram25_run0_eq : (box30654_10_gram21_right.bind (run row30654Orientation.signs 32 0xb174b1537153b143435131203210317571a421a4a17571a4a175715432b654a673864386b4768476a18563b853b864b742b764a742a7a2b6a7867586b876b276)) = box30654_10_gram25_run0 := by decide +kernel

private theorem box30654_10_gram25_run : box30654_10_gram21_right.bind (run row30654Orientation.signs 32 0xb174b1537153b143435131203210317571a421a4a17571a4a175715432b654a673864386b4768476a18563b853b864b742b764a742a7a2b6a7867586b876b276) = box30654_10_gram25_run0 :=
  box30654_10_gram25_run0_eq

def box30654_10_gram25 : Tree 12 := .close 32 0xb174b1537153b143435131203210317571a421a4a17571a4a175715432b654a673864386b4768476a18563b853b864b742b764a742a7a2b6a7867586b876b276
private theorem box30654_10_gram25_checked : box30654_10_gram25.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box30654_10_gram25_run (by decide +kernel)

def box30654_10_gram21 : Tree 12 := .split 9 0xa4b9b3a9ba86ba8563a882b675a6a586b876 6 7 (81005383912851) box30654_10_gram22 box30654_10_gram25
private theorem box30654_10_gram21_checked : box30654_10_gram21.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box30654_10_gram21_run box30654_10_gram21_left_eq box30654_10_gram21_right_eq box30654_10_gram22_checked box30654_10_gram25_checked

def box30654_10_gram17 : Tree 12 := .split 5 0xa365ba72a786a5866385 6 8 (-81005383912853) box30654_10_gram18 box30654_10_gram21
private theorem box30654_10_gram17_checked : box30654_10_gram17.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box30654_10_gram17_run box30654_10_gram17_left_eq box30654_10_gram17_right_eq box30654_10_gram18_checked box30654_10_gram21_checked

def box30654_10_gram9 : Tree 12 := .split 3 0xba72b462b276 6 8 (-92325316922573) box30654_10_gram10 box30654_10_gram17
private theorem box30654_10_gram9_checked : box30654_10_gram9.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box30654_10_gram9_run box30654_10_gram9_left_eq box30654_10_gram9_right_eq box30654_10_gram10_checked box30654_10_gram17_checked

private def box30654_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram8_right.bind (run row30654Orientation.signs 17 0x96a7ba769764ba4296a742a7b476a7649764a26464b742b796a764a7ba72b462b276))).map Grid.toRows)
private def box30654_10_gram26_run0 : Option (Grid 12) := box30654_10_gram26_run0Rows.map Grid.ofRows
private theorem box30654_10_gram26_run0_eq : (box30654_10_gram8_right.bind (run row30654Orientation.signs 17 0x96a7ba769764ba4296a742a7b476a7649764a26464b742b796a764a7ba72b462b276)) = box30654_10_gram26_run0 := by decide +kernel

private theorem box30654_10_gram26_run : box30654_10_gram8_right.bind (run row30654Orientation.signs 17 0x96a7ba769764ba4296a742a7b476a7649764a26464b742b796a764a7ba72b462b276) = box30654_10_gram26_run0 :=
  box30654_10_gram26_run0_eq

private def box30654_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram26_run0 0 0 6 8 (-92325316922573) false).map Grid.toRows)
private def box30654_10_gram26_left : Option (Grid 12) := box30654_10_gram26_leftRows.map Grid.ofRows
private theorem box30654_10_gram26_left_eq : splitChild? row30654Orientation.signs box30654_10_gram26_run0 0 0 6 8 (-92325316922573) false = box30654_10_gram26_left := by decide +kernel

private def box30654_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram26_run0 0 0 6 8 (-92325316922573) true).map Grid.toRows)
private def box30654_10_gram26_right : Option (Grid 12) := box30654_10_gram26_rightRows.map Grid.ofRows
private theorem box30654_10_gram26_right_eq : splitChild? row30654Orientation.signs box30654_10_gram26_run0 0 0 6 8 (-92325316922573) true = box30654_10_gram26_right := by decide +kernel

private def box30654_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram26_left.bind (run row30654Orientation.signs 9 0xb3a963a853a84386a36563b863a8a5868476))).map Grid.toRows)
private def box30654_10_gram27_run0 : Option (Grid 12) := box30654_10_gram27_run0Rows.map Grid.ofRows
private theorem box30654_10_gram27_run0_eq : (box30654_10_gram26_left.bind (run row30654Orientation.signs 9 0xb3a963a853a84386a36563b863a8a5868476)) = box30654_10_gram27_run0 := by decide +kernel

private theorem box30654_10_gram27_run : box30654_10_gram26_left.bind (run row30654Orientation.signs 9 0xb3a963a853a84386a36563b863a8a5868476) = box30654_10_gram27_run0 :=
  box30654_10_gram27_run0_eq

private def box30654_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram27_run0 0 0 6 7 (103645249932291) false).map Grid.toRows)
private def box30654_10_gram27_left : Option (Grid 12) := box30654_10_gram27_leftRows.map Grid.ofRows
private theorem box30654_10_gram27_left_eq : splitChild? row30654Orientation.signs box30654_10_gram27_run0 0 0 6 7 (103645249932291) false = box30654_10_gram27_left := by decide +kernel

private def box30654_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram27_run0 0 0 6 7 (103645249932291) true).map Grid.toRows)
private def box30654_10_gram27_right : Option (Grid 12) := box30654_10_gram27_rightRows.map Grid.ofRows
private theorem box30654_10_gram27_right_eq : splitChild? row30654Orientation.signs box30654_10_gram27_run0 0 0 6 7 (103645249932291) true = box30654_10_gram27_right := by decide +kernel

private def box30654_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram27_left.bind (run row30654Orientation.signs 30 0x60436042405154a650b3b082b072703264a782a7a2b632b6b5a6ba76a7648073b8637032a4b9b3a964b742b7438732b67386ba768476b27682767364))).map Grid.toRows)
private def box30654_10_gram28_run0 : Option (Grid 12) := box30654_10_gram28_run0Rows.map Grid.ofRows
private theorem box30654_10_gram28_run0_eq : (box30654_10_gram27_left.bind (run row30654Orientation.signs 30 0x60436042405154a650b3b082b072703264a782a7a2b632b6b5a6ba76a7648073b8637032a4b9b3a964b742b7438732b67386ba768476b27682767364)) = box30654_10_gram28_run0 := by decide +kernel

private theorem box30654_10_gram28_run : box30654_10_gram27_left.bind (run row30654Orientation.signs 30 0x60436042405154a650b3b082b072703264a782a7a2b632b6b5a6ba76a7648073b8637032a4b9b3a964b742b7438732b67386ba768476b27682767364) = box30654_10_gram28_run0 :=
  box30654_10_gram28_run0_eq

def box30654_10_gram28 : Tree 12 := .close 30 0x60436042405154a650b3b082b072703264a782a7a2b632b6b5a6ba76a7648073b8637032a4b9b3a964b742b7438732b67386ba768476b27682767364
private theorem box30654_10_gram28_checked : box30654_10_gram28.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box30654_10_gram28_run (by decide +kernel)

private def box30654_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram27_right.bind (run row30654Orientation.signs 29 0x321032b631b563a4a394b1942184815454b384635463b1439143b4623120a4b9b3a964b742b764a7438732b6b5a67386ba768476b2768276a764))).map Grid.toRows)
private def box30654_10_gram29_run0 : Option (Grid 12) := box30654_10_gram29_run0Rows.map Grid.ofRows
private theorem box30654_10_gram29_run0_eq : (box30654_10_gram27_right.bind (run row30654Orientation.signs 29 0x321032b631b563a4a394b1942184815454b384635463b1439143b4623120a4b9b3a964b742b764a7438732b6b5a67386ba768476b2768276a764)) = box30654_10_gram29_run0 := by decide +kernel

private theorem box30654_10_gram29_run : box30654_10_gram27_right.bind (run row30654Orientation.signs 29 0x321032b631b563a4a394b1942184815454b384635463b1439143b4623120a4b9b3a964b742b764a7438732b6b5a67386ba768476b2768276a764) = box30654_10_gram29_run0 :=
  box30654_10_gram29_run0_eq

def box30654_10_gram29 : Tree 12 := .close 29 0x321032b631b563a4a394b1942184815454b384635463b1439143b4623120a4b9b3a964b742b764a7438732b6b5a67386ba768476b2768276a764
private theorem box30654_10_gram29_checked : box30654_10_gram29.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box30654_10_gram29_run (by decide +kernel)

def box30654_10_gram27 : Tree 12 := .split 9 0xb3a963a853a84386a36563b863a8a5868476 6 7 (103645249932291) box30654_10_gram28 box30654_10_gram29
private theorem box30654_10_gram27_checked : box30654_10_gram27.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram26_left = true :=
  Tree.checkToFrom_split_eq box30654_10_gram27_run box30654_10_gram27_left_eq box30654_10_gram27_right_eq box30654_10_gram28_checked box30654_10_gram29_checked

private def box30654_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram26_right.bind (run row30654Orientation.signs 2 0x63a8a586))).map Grid.toRows)
private def box30654_10_gram30_run0 : Option (Grid 12) := box30654_10_gram30_run0Rows.map Grid.ofRows
private theorem box30654_10_gram30_run0_eq : (box30654_10_gram26_right.bind (run row30654Orientation.signs 2 0x63a8a586)) = box30654_10_gram30_run0 := by decide +kernel

private theorem box30654_10_gram30_run : box30654_10_gram26_right.bind (run row30654Orientation.signs 2 0x63a8a586) = box30654_10_gram30_run0 :=
  box30654_10_gram30_run0_eq

private def box30654_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram30_run0 0 0 6 7 (103645249932291) false).map Grid.toRows)
private def box30654_10_gram30_left : Option (Grid 12) := box30654_10_gram30_leftRows.map Grid.ofRows
private theorem box30654_10_gram30_left_eq : splitChild? row30654Orientation.signs box30654_10_gram30_run0 0 0 6 7 (103645249932291) false = box30654_10_gram30_left := by decide +kernel

private def box30654_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram30_run0 0 0 6 7 (103645249932291) true).map Grid.toRows)
private def box30654_10_gram30_right : Option (Grid 12) := box30654_10_gram30_rightRows.map Grid.ofRows
private theorem box30654_10_gram30_right_eq : splitChild? row30654Orientation.signs box30654_10_gram30_run0 0 0 6 7 (103645249932291) true = box30654_10_gram30_right := by decide +kernel

private def box30654_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram30_left.bind (run row30654Orientation.signs 11 0xa4b9b3a964a7a3b6a2b6ba76a764736464b742b7b276))).map Grid.toRows)
private def box30654_10_gram31_run0 : Option (Grid 12) := box30654_10_gram31_run0Rows.map Grid.ofRows
private theorem box30654_10_gram31_run0_eq : (box30654_10_gram30_left.bind (run row30654Orientation.signs 11 0xa4b9b3a964a7a3b6a2b6ba76a764736464b742b7b276)) = box30654_10_gram31_run0 := by decide +kernel

private theorem box30654_10_gram31_run : box30654_10_gram30_left.bind (run row30654Orientation.signs 11 0xa4b9b3a964a7a3b6a2b6ba76a764736464b742b7b276) = box30654_10_gram31_run0 :=
  box30654_10_gram31_run0_eq

private def box30654_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram31_run0 0 0 6 8 (-81005383912853) false).map Grid.toRows)
private def box30654_10_gram31_left : Option (Grid 12) := box30654_10_gram31_leftRows.map Grid.ofRows
private theorem box30654_10_gram31_left_eq : splitChild? row30654Orientation.signs box30654_10_gram31_run0 0 0 6 8 (-81005383912853) false = box30654_10_gram31_left := by decide +kernel

private def box30654_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram31_run0 0 0 6 8 (-81005383912853) true).map Grid.toRows)
private def box30654_10_gram31_right : Option (Grid 12) := box30654_10_gram31_rightRows.map Grid.ofRows
private theorem box30654_10_gram31_right_eq : splitChild? row30654Orientation.signs box30654_10_gram31_run0 0 0 6 8 (-81005383912853) true = box30654_10_gram31_right := by decide +kernel

private def box30654_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram31_left.bind (run row30654Orientation.signs 15 0x5431312021a432b64386a175a165715463a853a875a654a6a58675868476))).map Grid.toRows)
private def box30654_10_gram32_run0 : Option (Grid 12) := box30654_10_gram32_run0Rows.map Grid.ofRows
private theorem box30654_10_gram32_run0_eq : (box30654_10_gram31_left.bind (run row30654Orientation.signs 15 0x5431312021a432b64386a175a165715463a853a875a654a6a58675868476)) = box30654_10_gram32_run0 := by decide +kernel

private theorem box30654_10_gram32_run : box30654_10_gram31_left.bind (run row30654Orientation.signs 15 0x5431312021a432b64386a175a165715463a853a875a654a6a58675868476) = box30654_10_gram32_run0 :=
  box30654_10_gram32_run0_eq

def box30654_10_gram32 : Tree 12 := .close 15 0x5431312021a432b64386a175a165715463a853a875a654a6a58675868476
private theorem box30654_10_gram32_checked : box30654_10_gram32.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram31_left = true :=
  Tree.checkToFrom_close_eq box30654_10_gram32_run (by decide +kernel)

private def box30654_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram31_right.bind (run row30654Orientation.signs 24 0x543131203210317571a421a432b654a67586738643868476a175a165715463b863a864a775a654a6a786a5867586b876))).map Grid.toRows)
private def box30654_10_gram33_run0 : Option (Grid 12) := box30654_10_gram33_run0Rows.map Grid.ofRows
private theorem box30654_10_gram33_run0_eq : (box30654_10_gram31_right.bind (run row30654Orientation.signs 24 0x543131203210317571a421a432b654a67586738643868476a175a165715463b863a864a775a654a6a786a5867586b876)) = box30654_10_gram33_run0 := by decide +kernel

private theorem box30654_10_gram33_run : box30654_10_gram31_right.bind (run row30654Orientation.signs 24 0x543131203210317571a421a432b654a67586738643868476a175a165715463b863a864a775a654a6a786a5867586b876) = box30654_10_gram33_run0 :=
  box30654_10_gram33_run0_eq

def box30654_10_gram33 : Tree 12 := .close 24 0x543131203210317571a421a432b654a67586738643868476a175a165715463b863a864a775a654a6a786a5867586b876
private theorem box30654_10_gram33_checked : box30654_10_gram33.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box30654_10_gram33_run (by decide +kernel)

def box30654_10_gram31 : Tree 12 := .split 11 0xa4b9b3a964a7a3b6a2b6ba76a764736464b742b7b276 6 8 (-81005383912853) box30654_10_gram32 box30654_10_gram33
private theorem box30654_10_gram31_checked : box30654_10_gram31.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram30_left = true :=
  Tree.checkToFrom_split_eq box30654_10_gram31_run box30654_10_gram31_left_eq box30654_10_gram31_right_eq box30654_10_gram32_checked box30654_10_gram33_checked

private def box30654_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram30_right.bind (run row30654Orientation.signs 32 0xa4212130321032a992b792a7a19797b631b5a17571a421a4b1949174a76497647154a49296b792b796a797b675a6b4a654a6a175a174a76497647154b3a996b796a764a742a797b6a3b6a2b6b5a675a654a6ba76a476a7649764a4b996b764b742b796a764a797b6ba76b276a7649764))).map Grid.toRows)
private def box30654_10_gram34_run0 : Option (Grid 12) := box30654_10_gram34_run0Rows.map Grid.ofRows
private theorem box30654_10_gram34_run0_eq : (box30654_10_gram30_right.bind (run row30654Orientation.signs 32 0xa4212130321032a992b792a7a19797b631b5a17571a421a4b1949174a76497647154a49296b792b796a797b675a6b4a654a6a175a174a76497647154b3a996b796a764a742a797b6a3b6a2b6b5a675a654a6ba76a476a7649764a4b996b764b742b796a764a797b6ba76b276a7649764)) = box30654_10_gram34_run0 := by decide +kernel

private def box30654_10_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram34_run0.bind (run row30654Orientation.signs 24 0xa4212130321032a992b792a7a19797b631b5a17571a421a4b1949174a76497647154a49296b792b796a797b675a6b4a6))).map Grid.toRows)
private def box30654_10_gram34_run32 : Option (Grid 12) := box30654_10_gram34_run32Rows.map Grid.ofRows
private theorem box30654_10_gram34_run32_eq : (box30654_10_gram34_run0.bind (run row30654Orientation.signs 24 0xa4212130321032a992b792a7a19797b631b5a17571a421a4b1949174a76497647154a49296b792b796a797b675a6b4a6)) = box30654_10_gram34_run32 := by decide +kernel

private theorem box30654_10_gram34_run : box30654_10_gram30_right.bind (run row30654Orientation.signs 56 0xa4212130321032a992b792a7a19797b631b5a17571a421a4b1949174a76497647154a49296b792b796a797b675a6b4a654a6a175a174a76497647154b3a996b796a764a742a797b6a3b6a2b6b5a675a654a6ba76a476a7649764a4b996b764b742b796a764a797b6ba76b276a7649764) = box30654_10_gram34_run32 :=
  run_from_eq row30654Orientation.signs 32 24 0xa4212130321032a992b792a7a19797b631b5a17571a421a4b1949174a76497647154a49296b792b796a797b675a6b4a654a6a175a174a76497647154b3a996b796a764a742a797b6a3b6a2b6b5a675a654a6ba76a476a7649764a4b996b764b742b796a764a797b6ba76b276a7649764 box30654_10_gram34_run0_eq (box30654_10_gram34_run32_eq)

def box30654_10_gram34 : Tree 12 := .close 56 0xa4212130321032a992b792a7a19797b631b5a17571a421a4b1949174a76497647154a49296b792b796a797b675a6b4a654a6a175a174a76497647154b3a996b796a764a742a797b6a3b6a2b6b5a675a654a6ba76a476a7649764a4b996b764b742b796a764a797b6ba76b276a7649764
private theorem box30654_10_gram34_checked : box30654_10_gram34.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram30_right = true :=
  Tree.checkToFrom_close_eq box30654_10_gram34_run (by decide +kernel)

def box30654_10_gram30 : Tree 12 := .split 2 0x63a8a586 6 7 (103645249932291) box30654_10_gram31 box30654_10_gram34
private theorem box30654_10_gram30_checked : box30654_10_gram30.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram26_right = true :=
  Tree.checkToFrom_split_eq box30654_10_gram30_run box30654_10_gram30_left_eq box30654_10_gram30_right_eq box30654_10_gram31_checked box30654_10_gram34_checked

def box30654_10_gram26 : Tree 12 := .split 17 0x96a7ba769764ba4296a742a7b476a7649764a26464b742b796a764a7ba72b462b276 6 8 (-92325316922573) box30654_10_gram27 box30654_10_gram30
private theorem box30654_10_gram26_checked : box30654_10_gram26.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box30654_10_gram26_run box30654_10_gram26_left_eq box30654_10_gram26_right_eq box30654_10_gram27_checked box30654_10_gram30_checked

def box30654_10_gram8 : Tree 12 := .split 1 0x64a7 6 7 (92325316922571) box30654_10_gram9 box30654_10_gram26
private theorem box30654_10_gram8_checked : box30654_10_gram8.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box30654_10_gram8_run box30654_10_gram8_left_eq box30654_10_gram8_right_eq box30654_10_gram9_checked box30654_10_gram26_checked

def box30654_10_gram6 : Tree 12 := .split 1 0x63b8 6 7 (69685450903131) box30654_10_gram7 box30654_10_gram8
private theorem box30654_10_gram6_checked : box30654_10_gram6.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box30654_10_gram6_run box30654_10_gram6_left_eq box30654_10_gram6_right_eq box30654_10_gram7_checked box30654_10_gram8_checked

private def box30654_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram5_right.bind (run row30654Orientation.signs 7 0xa58686a5a58686a5a58686a5a586))).map Grid.toRows)
private def box30654_10_gram35_run0 : Option (Grid 12) := box30654_10_gram35_run0Rows.map Grid.ofRows
private theorem box30654_10_gram35_run0_eq : (box30654_10_gram5_right.bind (run row30654Orientation.signs 7 0xa58686a5a58686a5a58686a5a586)) = box30654_10_gram35_run0 := by decide +kernel

private theorem box30654_10_gram35_run : box30654_10_gram5_right.bind (run row30654Orientation.signs 7 0xa58686a5a58686a5a58686a5a586) = box30654_10_gram35_run0 :=
  box30654_10_gram35_run0_eq

def box30654_10_gram35 : Tree 12 := .close 7 0xa58686a5a58686a5a58686a5a586
private theorem box30654_10_gram35_checked : box30654_10_gram35.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box30654_10_gram35_run (by decide +kernel)

def box30654_10_gram5 : Tree 12 := .split 0 0x0 6 8 (-69685450903132) box30654_10_gram6 box30654_10_gram35
private theorem box30654_10_gram5_checked : box30654_10_gram5.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box30654_10_gram5_run box30654_10_gram5_left_eq box30654_10_gram5_right_eq box30654_10_gram6_checked box30654_10_gram35_checked

def box30654_10_gram1 : Tree 12 := .split 1 0x6472 6 8 (-114965182942013) box30654_10_gram2 box30654_10_gram5
private theorem box30654_10_gram1_checked : box30654_10_gram1.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box30654_10_gram1_run box30654_10_gram1_left_eq box30654_10_gram1_right_eq box30654_10_gram2_checked box30654_10_gram5_checked

private def box30654_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram0_right.bind (run row30654Orientation.signs 4 0x86b796a764a7a576))).map Grid.toRows)
private def box30654_10_gram36_run0 : Option (Grid 12) := box30654_10_gram36_run0Rows.map Grid.ofRows
private theorem box30654_10_gram36_run0_eq : (box30654_10_gram0_right.bind (run row30654Orientation.signs 4 0x86b796a764a7a576)) = box30654_10_gram36_run0 := by decide +kernel

private theorem box30654_10_gram36_run : box30654_10_gram0_right.bind (run row30654Orientation.signs 4 0x86b796a764a7a576) = box30654_10_gram36_run0 :=
  box30654_10_gram36_run0_eq

private def box30654_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram36_run0 0 0 6 8 (-81916699738507) false).map Grid.toRows)
private def box30654_10_gram36_left : Option (Grid 12) := box30654_10_gram36_leftRows.map Grid.ofRows
private theorem box30654_10_gram36_left_eq : splitChild? row30654Orientation.signs box30654_10_gram36_run0 0 0 6 8 (-81916699738507) false = box30654_10_gram36_left := by decide +kernel

private def box30654_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram36_run0 0 0 6 8 (-81916699738507) true).map Grid.toRows)
private def box30654_10_gram36_right : Option (Grid 12) := box30654_10_gram36_rightRows.map Grid.ofRows
private theorem box30654_10_gram36_right_eq : splitChild? row30654Orientation.signs box30654_10_gram36_run0 0 0 6 8 (-81916699738507) true = box30654_10_gram36_right := by decide +kernel

private def box30654_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram36_left.bind (run row30654Orientation.signs 32 0x97b676a49764a49264b996b792b742b796a797b6b27676a49764a26496b764b796a764a7a47676a4a7649764b46264b796a764a742a797b6b27676a4a764976464b776a4b46264b7b473738663a8a36576b863b863a8b286))).map Grid.toRows)
private def box30654_10_gram37_run0 : Option (Grid 12) := box30654_10_gram37_run0Rows.map Grid.ofRows
private theorem box30654_10_gram37_run0_eq : (box30654_10_gram36_left.bind (run row30654Orientation.signs 32 0x97b676a49764a49264b996b792b742b796a797b6b27676a49764a26496b764b796a764a7a47676a4a7649764b46264b796a764a742a797b6b27676a4a764976464b776a4b46264b7b473738663a8a36576b863b863a8b286)) = box30654_10_gram37_run0 := by decide +kernel

private def box30654_10_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram37_run0.bind (run row30654Orientation.signs 12 0x97b676a49764a49264b996b792b742b796a797b6b27676a4))).map Grid.toRows)
private def box30654_10_gram37_run32 : Option (Grid 12) := box30654_10_gram37_run32Rows.map Grid.ofRows
private theorem box30654_10_gram37_run32_eq : (box30654_10_gram37_run0.bind (run row30654Orientation.signs 12 0x97b676a49764a49264b996b792b742b796a797b6b27676a4)) = box30654_10_gram37_run32 := by decide +kernel

private theorem box30654_10_gram37_run : box30654_10_gram36_left.bind (run row30654Orientation.signs 44 0x97b676a49764a49264b996b792b742b796a797b6b27676a49764a26496b764b796a764a7a47676a4a7649764b46264b796a764a742a797b6b27676a4a764976464b776a4b46264b7b473738663a8a36576b863b863a8b286) = box30654_10_gram37_run32 :=
  run_from_eq row30654Orientation.signs 32 12 0x97b676a49764a49264b996b792b742b796a797b6b27676a49764a26496b764b796a764a7a47676a4a7649764b46264b796a764a742a797b6b27676a4a764976464b776a4b46264b7b473738663a8a36576b863b863a8b286 box30654_10_gram37_run0_eq (box30654_10_gram37_run32_eq)

def box30654_10_gram37 : Tree 12 := .close 44 0x97b676a49764a49264b996b792b742b796a797b6b27676a49764a26496b764b796a764a7a47676a4a7649764b46264b796a764a742a797b6b27676a4a764976464b776a4b46264b7b473738663a8a36576b863b863a8b286
private theorem box30654_10_gram37_checked : box30654_10_gram37.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram36_left = true :=
  Tree.checkToFrom_close_eq box30654_10_gram37_run (by decide +kernel)

private theorem box30654_10_gram38_run : box30654_10_gram36_right.bind (run row30654Orientation.signs 0 0x0) = box30654_10_gram36_right :=
  run_from_zero row30654Orientation.signs 0 box30654_10_gram36_right

private def box30654_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram36_right 0 0 6 7 (160244914980893) false).map Grid.toRows)
private def box30654_10_gram38_left : Option (Grid 12) := box30654_10_gram38_leftRows.map Grid.ofRows
private theorem box30654_10_gram38_left_eq : splitChild? row30654Orientation.signs box30654_10_gram36_right 0 0 6 7 (160244914980893) false = box30654_10_gram38_left := by decide +kernel

private def box30654_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_10_gram36_right 0 0 6 7 (160244914980893) true).map Grid.toRows)
private def box30654_10_gram38_right : Option (Grid 12) := box30654_10_gram38_rightRows.map Grid.ofRows
private theorem box30654_10_gram38_right_eq : splitChild? row30654Orientation.signs box30654_10_gram36_right 0 0 6 7 (160244914980893) true = box30654_10_gram38_right := by decide +kernel

private def box30654_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram38_left.bind (run row30654Orientation.signs 25 0x96b796a797b676a4976496b764b796a764a797b6a47676a4a764976496b764b796a776a4976464b7b46264b7b49797b6b276))).map Grid.toRows)
private def box30654_10_gram39_run0 : Option (Grid 12) := box30654_10_gram39_run0Rows.map Grid.ofRows
private theorem box30654_10_gram39_run0_eq : (box30654_10_gram38_left.bind (run row30654Orientation.signs 25 0x96b796a797b676a4976496b764b796a764a797b6a47676a4a764976496b764b796a776a4976464b7b46264b7b49797b6b276)) = box30654_10_gram39_run0 := by decide +kernel

private theorem box30654_10_gram39_run : box30654_10_gram38_left.bind (run row30654Orientation.signs 25 0x96b796a797b676a4976496b764b796a764a797b6a47676a4a764976496b764b796a776a4976464b7b46264b7b49797b6b276) = box30654_10_gram39_run0 :=
  box30654_10_gram39_run0_eq

def box30654_10_gram39 : Tree 12 := .close 25 0x96b796a797b676a4976496b764b796a764a797b6a47676a4a764976496b764b796a776a4976464b7b46264b7b49797b6b276
private theorem box30654_10_gram39_checked : box30654_10_gram39.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box30654_10_gram39_run (by decide +kernel)

private def box30654_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_10_gram38_right.bind (run row30654Orientation.signs 1 0xa576))).map Grid.toRows)
private def box30654_10_gram40_run0 : Option (Grid 12) := box30654_10_gram40_run0Rows.map Grid.ofRows
private theorem box30654_10_gram40_run0_eq : (box30654_10_gram38_right.bind (run row30654Orientation.signs 1 0xa576)) = box30654_10_gram40_run0 := by decide +kernel

private theorem box30654_10_gram40_run : box30654_10_gram38_right.bind (run row30654Orientation.signs 1 0xa576) = box30654_10_gram40_run0 :=
  box30654_10_gram40_run0_eq

def box30654_10_gram40 : Tree 12 := .close 1 0xa576
private theorem box30654_10_gram40_checked : box30654_10_gram40.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box30654_10_gram40_run (by decide +kernel)

def box30654_10_gram38 : Tree 12 := .split 0 0x0 6 7 (160244914980893) box30654_10_gram39 box30654_10_gram40
private theorem box30654_10_gram38_checked : box30654_10_gram38.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram36_right = true :=
  Tree.checkToFrom_split_eq box30654_10_gram38_run box30654_10_gram38_left_eq box30654_10_gram38_right_eq box30654_10_gram39_checked box30654_10_gram40_checked

def box30654_10_gram36 : Tree 12 := .split 4 0x86b796a764a7a576 6 8 (-81916699738507) box30654_10_gram37 box30654_10_gram38
private theorem box30654_10_gram36_checked : box30654_10_gram36.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box30654_10_gram36_run box30654_10_gram36_left_eq box30654_10_gram36_right_eq box30654_10_gram37_checked box30654_10_gram38_checked

def box30654_10_gram0 : Tree 12 := .split 2 0x53b8a384 6 7 (114965182942012) box30654_10_gram1 box30654_10_gram36
private theorem box30654_10_gram0_checked : box30654_10_gram0.checkToFrom row30654Orientation.signs (fun _ => false) box30654_10_start = true :=
  Tree.checkToFrom_split_eq box30654_10_gram0_run box30654_10_gram0_left_eq box30654_10_gram0_right_eq box30654_10_gram1_checked box30654_10_gram36_checked

def box30654_10 : CoherenceTree 12 := .box box30654_10_gram0

theorem box30654_10_checked : box30654_10.withAngles row30654Pattern row30654Orientation.signs row30654Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30654Pattern) (s := row30654Orientation.signs) (cuts := row30654Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box30654_10_gram0)
    box30654_10_start_eq box30654_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
