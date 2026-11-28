module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30654 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30654_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30654Pattern row30654Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box30654_9_start : Option (Grid 12) := box30654_9_startRows.map Grid.ofRows
private theorem box30654_9_start_eq : (some (angleStart row30654Pattern row30654Cuts (207112806300908, 207482242207841))) = box30654_9_start := by decide +kernel

private def box30654_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_start.bind (run row30654Orientation.signs 3 0x53b842a7a384))).map Grid.toRows)
private def box30654_9_gram0_run0 : Option (Grid 12) := box30654_9_gram0_run0Rows.map Grid.ofRows
private theorem box30654_9_gram0_run0_eq : (box30654_9_start.bind (run row30654Orientation.signs 3 0x53b842a7a384)) = box30654_9_gram0_run0 := by decide +kernel

private theorem box30654_9_gram0_run : box30654_9_start.bind (run row30654Orientation.signs 3 0x53b842a7a384) = box30654_9_gram0_run0 :=
  box30654_9_gram0_run0_eq

private def box30654_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram0_run0 0 0 6 7 (114872357371953) false).map Grid.toRows)
private def box30654_9_gram0_left : Option (Grid 12) := box30654_9_gram0_leftRows.map Grid.ofRows
private theorem box30654_9_gram0_left_eq : splitChild? row30654Orientation.signs box30654_9_gram0_run0 0 0 6 7 (114872357371953) false = box30654_9_gram0_left := by decide +kernel

private def box30654_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram0_run0 0 0 6 7 (114872357371953) true).map Grid.toRows)
private def box30654_9_gram0_right : Option (Grid 12) := box30654_9_gram0_rightRows.map Grid.ofRows
private theorem box30654_9_gram0_right_eq : splitChild? row30654Orientation.signs box30654_9_gram0_run0 0 0 6 7 (114872357371953) true = box30654_9_gram0_right := by decide +kernel

private theorem box30654_9_gram1_run : box30654_9_gram0_left.bind (run row30654Orientation.signs 0 0x0) = box30654_9_gram0_left :=
  run_from_zero row30654Orientation.signs 0 box30654_9_gram0_left

private def box30654_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram0_left 0 0 6 8 (-114872357371954) false).map Grid.toRows)
private def box30654_9_gram1_left : Option (Grid 12) := box30654_9_gram1_leftRows.map Grid.ofRows
private theorem box30654_9_gram1_left_eq : splitChild? row30654Orientation.signs box30654_9_gram0_left 0 0 6 8 (-114872357371954) false = box30654_9_gram1_left := by decide +kernel

private def box30654_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram0_left 0 0 6 8 (-114872357371954) true).map Grid.toRows)
private def box30654_9_gram1_right : Option (Grid 12) := box30654_9_gram1_rightRows.map Grid.ofRows
private theorem box30654_9_gram1_right_eq : splitChild? row30654Orientation.signs box30654_9_gram0_left 0 0 6 8 (-114872357371954) true = box30654_9_gram1_right := by decide +kernel

private def box30654_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram1_left.bind (run row30654Orientation.signs 2 0x63b863a8))).map Grid.toRows)
private def box30654_9_gram2_run0 : Option (Grid 12) := box30654_9_gram2_run0Rows.map Grid.ofRows
private theorem box30654_9_gram2_run0_eq : (box30654_9_gram1_left.bind (run row30654Orientation.signs 2 0x63b863a8)) = box30654_9_gram2_run0 := by decide +kernel

private theorem box30654_9_gram2_run : box30654_9_gram1_left.bind (run row30654Orientation.signs 2 0x63b863a8) = box30654_9_gram2_run0 :=
  box30654_9_gram2_run0_eq

private def box30654_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram2_run0 0 0 6 7 (69094882116933) false).map Grid.toRows)
private def box30654_9_gram2_left : Option (Grid 12) := box30654_9_gram2_leftRows.map Grid.ofRows
private theorem box30654_9_gram2_left_eq : splitChild? row30654Orientation.signs box30654_9_gram2_run0 0 0 6 7 (69094882116933) false = box30654_9_gram2_left := by decide +kernel

private def box30654_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram2_run0 0 0 6 7 (69094882116933) true).map Grid.toRows)
private def box30654_9_gram2_right : Option (Grid 12) := box30654_9_gram2_rightRows.map Grid.ofRows
private theorem box30654_9_gram2_right_eq : splitChild? row30654Orientation.signs box30654_9_gram2_run0 0 0 6 7 (69094882116933) true = box30654_9_gram2_right := by decide +kernel

private def box30654_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram2_left.bind (run row30654Orientation.signs 32 0x6043604240324051504163a864a7438732b654a6a586738686b350b376b2b082b0728032a4b9b3a963a853a864a7a3b632b6b5a6a586ba768476b276827686b3b86376b2b3a963a8ba76b27686b376b2b462b3a963a886a764a7a3b6ba76b27676b2ba72b2766472))).map Grid.toRows)
private def box30654_9_gram3_run0 : Option (Grid 12) := box30654_9_gram3_run0Rows.map Grid.ofRows
private theorem box30654_9_gram3_run0_eq : (box30654_9_gram2_left.bind (run row30654Orientation.signs 32 0x6043604240324051504163a864a7438732b654a6a586738686b350b376b2b082b0728032a4b9b3a963a853a864a7a3b632b6b5a6a586ba768476b276827686b3b86376b2b3a963a8ba76b27686b376b2b462b3a963a886a764a7a3b6ba76b27676b2ba72b2766472)) = box30654_9_gram3_run0 := by decide +kernel

private def box30654_9_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram3_run0.bind (run row30654Orientation.signs 20 0x6043604240324051504163a864a7438732b654a6a586738686b350b376b2b082b0728032a4b9b3a9))).map Grid.toRows)
private def box30654_9_gram3_run32 : Option (Grid 12) := box30654_9_gram3_run32Rows.map Grid.ofRows
private theorem box30654_9_gram3_run32_eq : (box30654_9_gram3_run0.bind (run row30654Orientation.signs 20 0x6043604240324051504163a864a7438732b654a6a586738686b350b376b2b082b0728032a4b9b3a9)) = box30654_9_gram3_run32 := by decide +kernel

private theorem box30654_9_gram3_run : box30654_9_gram2_left.bind (run row30654Orientation.signs 52 0x6043604240324051504163a864a7438732b654a6a586738686b350b376b2b082b0728032a4b9b3a963a853a864a7a3b632b6b5a6a586ba768476b276827686b3b86376b2b3a963a8ba76b27686b376b2b462b3a963a886a764a7a3b6ba76b27676b2ba72b2766472) = box30654_9_gram3_run32 :=
  run_from_eq row30654Orientation.signs 32 20 0x6043604240324051504163a864a7438732b654a6a586738686b350b376b2b082b0728032a4b9b3a963a853a864a7a3b632b6b5a6a586ba768476b276827686b3b86376b2b3a963a8ba76b27686b376b2b462b3a963a886a764a7a3b6ba76b27676b2ba72b2766472 box30654_9_gram3_run0_eq (box30654_9_gram3_run32_eq)

def box30654_9_gram3 : Tree 12 := .close 52 0x6043604240324051504163a864a7438732b654a6a586738686b350b376b2b082b0728032a4b9b3a963a853a864a7a3b632b6b5a6a586ba768476b276827686b3b86376b2b3a963a8ba76b27686b376b2b462b3a963a886a764a7a3b6ba76b27676b2ba72b2766472
private theorem box30654_9_gram3_checked : box30654_9_gram3.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box30654_9_gram3_run (by decide +kernel)

private theorem box30654_9_gram4_run : box30654_9_gram2_right.bind (run row30654Orientation.signs 0 0x0) = box30654_9_gram2_right :=
  run_from_zero row30654Orientation.signs 0 box30654_9_gram2_right

private def box30654_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram2_right 0 0 6 8 (-151015326647258) false).map Grid.toRows)
private def box30654_9_gram4_left : Option (Grid 12) := box30654_9_gram4_leftRows.map Grid.ofRows
private theorem box30654_9_gram4_left_eq : splitChild? row30654Orientation.signs box30654_9_gram2_right 0 0 6 8 (-151015326647258) false = box30654_9_gram4_left := by decide +kernel

private def box30654_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram2_right 0 0 6 8 (-151015326647258) true).map Grid.toRows)
private def box30654_9_gram4_right : Option (Grid 12) := box30654_9_gram4_rightRows.map Grid.ofRows
private theorem box30654_9_gram4_right_eq : splitChild? row30654Orientation.signs box30654_9_gram2_right 0 0 6 8 (-151015326647258) true = box30654_9_gram4_right := by decide +kernel

private def box30654_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram4_left.bind (run row30654Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30654_9_gram5_run0 : Option (Grid 12) := box30654_9_gram5_run0Rows.map Grid.ofRows
private theorem box30654_9_gram5_run0_eq : (box30654_9_gram4_left.bind (run row30654Orientation.signs 1 0x8076)) = box30654_9_gram5_run0 := by decide +kernel

private theorem box30654_9_gram5_run : box30654_9_gram4_left.bind (run row30654Orientation.signs 1 0x8076) = box30654_9_gram5_run0 :=
  box30654_9_gram5_run0_eq

def box30654_9_gram5 : Tree 12 := .close 1 0x8076
private theorem box30654_9_gram5_checked : box30654_9_gram5.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box30654_9_gram5_run (by decide +kernel)

private def box30654_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram4_right.bind (run row30654Orientation.signs 23 0x96a898a686b3986396b896a863a898a6b38686b3986396b896a863a898a6b38686b3986396b863a8a36563a8a586))).map Grid.toRows)
private def box30654_9_gram6_run0 : Option (Grid 12) := box30654_9_gram6_run0Rows.map Grid.ofRows
private theorem box30654_9_gram6_run0_eq : (box30654_9_gram4_right.bind (run row30654Orientation.signs 23 0x96a898a686b3986396b896a863a898a6b38686b3986396b896a863a898a6b38686b3986396b863a8a36563a8a586)) = box30654_9_gram6_run0 := by decide +kernel

private theorem box30654_9_gram6_run : box30654_9_gram4_right.bind (run row30654Orientation.signs 23 0x96a898a686b3986396b896a863a898a6b38686b3986396b896a863a898a6b38686b3986396b863a8a36563a8a586) = box30654_9_gram6_run0 :=
  box30654_9_gram6_run0_eq

def box30654_9_gram6 : Tree 12 := .close 23 0x96a898a686b3986396b896a863a898a6b38686b3986396b896a863a898a6b38686b3986396b863a8a36563a8a586
private theorem box30654_9_gram6_checked : box30654_9_gram6.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box30654_9_gram6_run (by decide +kernel)

def box30654_9_gram4 : Tree 12 := .split 0 0x0 6 8 (-151015326647258) box30654_9_gram5 box30654_9_gram6
private theorem box30654_9_gram4_checked : box30654_9_gram4.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box30654_9_gram4_run box30654_9_gram4_left_eq box30654_9_gram4_right_eq box30654_9_gram5_checked box30654_9_gram6_checked

def box30654_9_gram2 : Tree 12 := .split 2 0x63b863a8 6 7 (69094882116933) box30654_9_gram3 box30654_9_gram4
private theorem box30654_9_gram2_checked : box30654_9_gram2.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box30654_9_gram2_run box30654_9_gram2_left_eq box30654_9_gram2_right_eq box30654_9_gram3_checked box30654_9_gram4_checked

private theorem box30654_9_gram7_run : box30654_9_gram1_right.bind (run row30654Orientation.signs 0 0x0) = box30654_9_gram1_right :=
  run_from_zero row30654Orientation.signs 0 box30654_9_gram1_right

private def box30654_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram1_right 0 0 6 8 (-69094882116934) false).map Grid.toRows)
private def box30654_9_gram7_left : Option (Grid 12) := box30654_9_gram7_leftRows.map Grid.ofRows
private theorem box30654_9_gram7_left_eq : splitChild? row30654Orientation.signs box30654_9_gram1_right 0 0 6 8 (-69094882116934) false = box30654_9_gram7_left := by decide +kernel

private def box30654_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram1_right 0 0 6 8 (-69094882116934) true).map Grid.toRows)
private def box30654_9_gram7_right : Option (Grid 12) := box30654_9_gram7_rightRows.map Grid.ofRows
private theorem box30654_9_gram7_right_eq : splitChild? row30654Orientation.signs box30654_9_gram1_right 0 0 6 8 (-69094882116934) true = box30654_9_gram7_right := by decide +kernel

private def box30654_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram7_left.bind (run row30654Orientation.signs 1 0x63b8))).map Grid.toRows)
private def box30654_9_gram8_run0 : Option (Grid 12) := box30654_9_gram8_run0Rows.map Grid.ofRows
private theorem box30654_9_gram8_run0_eq : (box30654_9_gram7_left.bind (run row30654Orientation.signs 1 0x63b8)) = box30654_9_gram8_run0 := by decide +kernel

private theorem box30654_9_gram8_run : box30654_9_gram7_left.bind (run row30654Orientation.signs 1 0x63b8) = box30654_9_gram8_run0 :=
  box30654_9_gram8_run0_eq

private def box30654_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram8_run0 0 0 6 7 (69094882116933) false).map Grid.toRows)
private def box30654_9_gram8_left : Option (Grid 12) := box30654_9_gram8_leftRows.map Grid.ofRows
private theorem box30654_9_gram8_left_eq : splitChild? row30654Orientation.signs box30654_9_gram8_run0 0 0 6 7 (69094882116933) false = box30654_9_gram8_left := by decide +kernel

private def box30654_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram8_run0 0 0 6 7 (69094882116933) true).map Grid.toRows)
private def box30654_9_gram8_right : Option (Grid 12) := box30654_9_gram8_rightRows.map Grid.ofRows
private theorem box30654_9_gram8_right_eq : splitChild? row30654Orientation.signs box30654_9_gram8_run0 0 0 6 7 (69094882116933) true = box30654_9_gram8_right := by decide +kernel

private def box30654_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram8_left.bind (run row30654Orientation.signs 11 0xb27676b2b27676b2b27676b2b27676b2b27676b2b276))).map Grid.toRows)
private def box30654_9_gram9_run0 : Option (Grid 12) := box30654_9_gram9_run0Rows.map Grid.ofRows
private theorem box30654_9_gram9_run0_eq : (box30654_9_gram8_left.bind (run row30654Orientation.signs 11 0xb27676b2b27676b2b27676b2b27676b2b27676b2b276)) = box30654_9_gram9_run0 := by decide +kernel

private theorem box30654_9_gram9_run : box30654_9_gram8_left.bind (run row30654Orientation.signs 11 0xb27676b2b27676b2b27676b2b27676b2b27676b2b276) = box30654_9_gram9_run0 :=
  box30654_9_gram9_run0_eq

def box30654_9_gram9 : Tree 12 := .close 11 0xb27676b2b27676b2b27676b2b27676b2b27676b2b276
private theorem box30654_9_gram9_checked : box30654_9_gram9.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram8_left = true :=
  Tree.checkToFrom_close_eq box30654_9_gram9_run (by decide +kernel)

private def box30654_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram8_right.bind (run row30654Orientation.signs 1 0x64a7))).map Grid.toRows)
private def box30654_9_gram10_run0 : Option (Grid 12) := box30654_9_gram10_run0Rows.map Grid.ofRows
private theorem box30654_9_gram10_run0_eq : (box30654_9_gram8_right.bind (run row30654Orientation.signs 1 0x64a7)) = box30654_9_gram10_run0 := by decide +kernel

private theorem box30654_9_gram10_run : box30654_9_gram8_right.bind (run row30654Orientation.signs 1 0x64a7) = box30654_9_gram10_run0 :=
  box30654_9_gram10_run0_eq

private def box30654_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram10_run0 0 0 6 7 (91983619744443) false).map Grid.toRows)
private def box30654_9_gram10_left : Option (Grid 12) := box30654_9_gram10_leftRows.map Grid.ofRows
private theorem box30654_9_gram10_left_eq : splitChild? row30654Orientation.signs box30654_9_gram10_run0 0 0 6 7 (91983619744443) false = box30654_9_gram10_left := by decide +kernel

private def box30654_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram10_run0 0 0 6 7 (91983619744443) true).map Grid.toRows)
private def box30654_9_gram10_right : Option (Grid 12) := box30654_9_gram10_rightRows.map Grid.ofRows
private theorem box30654_9_gram10_right_eq : splitChild? row30654Orientation.signs box30654_9_gram10_run0 0 0 6 7 (91983619744443) true = box30654_9_gram10_right := by decide +kernel

private def box30654_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram10_left.bind (run row30654Orientation.signs 4 0xba72b462b2766472))).map Grid.toRows)
private def box30654_9_gram11_run0 : Option (Grid 12) := box30654_9_gram11_run0Rows.map Grid.ofRows
private theorem box30654_9_gram11_run0_eq : (box30654_9_gram10_left.bind (run row30654Orientation.signs 4 0xba72b462b2766472)) = box30654_9_gram11_run0 := by decide +kernel

private theorem box30654_9_gram11_run : box30654_9_gram10_left.bind (run row30654Orientation.signs 4 0xba72b462b2766472) = box30654_9_gram11_run0 :=
  box30654_9_gram11_run0_eq

private def box30654_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram11_run0 0 0 6 8 (-91983619744444) false).map Grid.toRows)
private def box30654_9_gram11_left : Option (Grid 12) := box30654_9_gram11_leftRows.map Grid.ofRows
private theorem box30654_9_gram11_left_eq : splitChild? row30654Orientation.signs box30654_9_gram11_run0 0 0 6 8 (-91983619744444) false = box30654_9_gram11_left := by decide +kernel

private def box30654_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram11_run0 0 0 6 8 (-91983619744444) true).map Grid.toRows)
private def box30654_9_gram11_right : Option (Grid 12) := box30654_9_gram11_rightRows.map Grid.ofRows
private theorem box30654_9_gram11_right_eq : splitChild? row30654Orientation.signs box30654_9_gram11_run0 0 0 6 8 (-91983619744444) true = box30654_9_gram11_right := by decide +kernel

private def box30654_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram11_left.bind (run row30654Orientation.signs 7 0xba5363a853a8a36563b863a8a586))).map Grid.toRows)
private def box30654_9_gram12_run0 : Option (Grid 12) := box30654_9_gram12_run0Rows.map Grid.ofRows
private theorem box30654_9_gram12_run0_eq : (box30654_9_gram11_left.bind (run row30654Orientation.signs 7 0xba5363a853a8a36563b863a8a586)) = box30654_9_gram12_run0 := by decide +kernel

private theorem box30654_9_gram12_run : box30654_9_gram11_left.bind (run row30654Orientation.signs 7 0xba5363a853a8a36563b863a8a586) = box30654_9_gram12_run0 :=
  box30654_9_gram12_run0_eq

private def box30654_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram12_run0 0 0 6 7 (80539250930688) false).map Grid.toRows)
private def box30654_9_gram12_left : Option (Grid 12) := box30654_9_gram12_leftRows.map Grid.ofRows
private theorem box30654_9_gram12_left_eq : splitChild? row30654Orientation.signs box30654_9_gram12_run0 0 0 6 7 (80539250930688) false = box30654_9_gram12_left := by decide +kernel

private def box30654_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram12_run0 0 0 6 7 (80539250930688) true).map Grid.toRows)
private def box30654_9_gram12_right : Option (Grid 12) := box30654_9_gram12_rightRows.map Grid.ofRows
private theorem box30654_9_gram12_right_eq : splitChild? row30654Orientation.signs box30654_9_gram12_run0 0 0 6 7 (80539250930688) true = box30654_9_gram12_right := by decide +kernel

private def box30654_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram12_left.bind (run row30654Orientation.signs 4 0xa4b964b7ba76b276))).map Grid.toRows)
private def box30654_9_gram13_run0 : Option (Grid 12) := box30654_9_gram13_run0Rows.map Grid.ofRows
private theorem box30654_9_gram13_run0_eq : (box30654_9_gram12_left.bind (run row30654Orientation.signs 4 0xa4b964b7ba76b276)) = box30654_9_gram13_run0 := by decide +kernel

private theorem box30654_9_gram13_run : box30654_9_gram12_left.bind (run row30654Orientation.signs 4 0xa4b964b7ba76b276) = box30654_9_gram13_run0 :=
  box30654_9_gram13_run0_eq

private def box30654_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram13_run0 0 0 6 8 (-103427988558199) false).map Grid.toRows)
private def box30654_9_gram13_left : Option (Grid 12) := box30654_9_gram13_leftRows.map Grid.ofRows
private theorem box30654_9_gram13_left_eq : splitChild? row30654Orientation.signs box30654_9_gram13_run0 0 0 6 8 (-103427988558199) false = box30654_9_gram13_left := by decide +kernel

private def box30654_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram13_run0 0 0 6 8 (-103427988558199) true).map Grid.toRows)
private def box30654_9_gram13_right : Option (Grid 12) := box30654_9_gram13_rightRows.map Grid.ofRows
private theorem box30654_9_gram13_right_eq : splitChild? row30654Orientation.signs box30654_9_gram13_run0 0 0 6 8 (-103427988558199) true = box30654_9_gram13_right := by decide +kernel

private def box30654_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram13_left.bind (run row30654Orientation.signs 23 0x532121303120321032b65276317571a421a473b67586a175a1657154b3a963b863a853a8a2b675a654a6a786a586))).map Grid.toRows)
private def box30654_9_gram14_run0 : Option (Grid 12) := box30654_9_gram14_run0Rows.map Grid.ofRows
private theorem box30654_9_gram14_run0_eq : (box30654_9_gram13_left.bind (run row30654Orientation.signs 23 0x532121303120321032b65276317571a421a473b67586a175a1657154b3a963b863a853a8a2b675a654a6a786a586)) = box30654_9_gram14_run0 := by decide +kernel

private theorem box30654_9_gram14_run : box30654_9_gram13_left.bind (run row30654Orientation.signs 23 0x532121303120321032b65276317571a421a473b67586a175a1657154b3a963b863a853a8a2b675a654a6a786a586) = box30654_9_gram14_run0 :=
  box30654_9_gram14_run0_eq

def box30654_9_gram14 : Tree 12 := .close 23 0x532121303120321032b65276317571a421a473b67586a175a1657154b3a963b863a853a8a2b675a654a6a786a586
private theorem box30654_9_gram14_checked : box30654_9_gram14.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box30654_9_gram14_run (by decide +kernel)

private def box30654_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram13_right.bind (run row30654Orientation.signs 32 0xa0434082a04280424051437680b350b3a083b082b0728032703232b654a6a386738684768276b3a963b863a853a864a7a2b682b6b5a6ba86a786a586b8768463))).map Grid.toRows)
private def box30654_9_gram15_run0 : Option (Grid 12) := box30654_9_gram15_run0Rows.map Grid.ofRows
private theorem box30654_9_gram15_run0_eq : (box30654_9_gram13_right.bind (run row30654Orientation.signs 32 0xa0434082a04280424051437680b350b3a083b082b0728032703232b654a6a386738684768276b3a963b863a853a864a7a2b682b6b5a6ba86a786a586b8768463)) = box30654_9_gram15_run0 := by decide +kernel

private theorem box30654_9_gram15_run : box30654_9_gram13_right.bind (run row30654Orientation.signs 32 0xa0434082a04280424051437680b350b3a083b082b0728032703232b654a6a386738684768276b3a963b863a853a864a7a2b682b6b5a6ba86a786a586b8768463) = box30654_9_gram15_run0 :=
  box30654_9_gram15_run0_eq

def box30654_9_gram15 : Tree 12 := .close 32 0xa0434082a04280424051437680b350b3a083b082b0728032703232b654a6a386738684768276b3a963b863a853a864a7a2b682b6b5a6ba86a786a586b8768463
private theorem box30654_9_gram15_checked : box30654_9_gram15.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box30654_9_gram15_run (by decide +kernel)

def box30654_9_gram13 : Tree 12 := .split 4 0xa4b964b7ba76b276 6 8 (-103427988558199) box30654_9_gram14 box30654_9_gram15
private theorem box30654_9_gram13_checked : box30654_9_gram13.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box30654_9_gram13_run box30654_9_gram13_left_eq box30654_9_gram13_right_eq box30654_9_gram14_checked box30654_9_gram15_checked

private def box30654_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram12_right.bind (run row30654Orientation.signs 7 0x7364a4b964b742b764a7ba76b276))).map Grid.toRows)
private def box30654_9_gram16_run0 : Option (Grid 12) := box30654_9_gram16_run0Rows.map Grid.ofRows
private theorem box30654_9_gram16_run0_eq : (box30654_9_gram12_right.bind (run row30654Orientation.signs 7 0x7364a4b964b742b764a7ba76b276)) = box30654_9_gram16_run0 := by decide +kernel

private theorem box30654_9_gram16_run : box30654_9_gram12_right.bind (run row30654Orientation.signs 7 0x7364a4b964b742b764a7ba76b276) = box30654_9_gram16_run0 :=
  box30654_9_gram16_run0_eq

private def box30654_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram16_run0 0 0 6 8 (-103427988558199) false).map Grid.toRows)
private def box30654_9_gram16_left : Option (Grid 12) := box30654_9_gram16_leftRows.map Grid.ofRows
private theorem box30654_9_gram16_left_eq : splitChild? row30654Orientation.signs box30654_9_gram16_run0 0 0 6 8 (-103427988558199) false = box30654_9_gram16_left := by decide +kernel

private def box30654_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram16_run0 0 0 6 8 (-103427988558199) true).map Grid.toRows)
private def box30654_9_gram16_right : Option (Grid 12) := box30654_9_gram16_rightRows.map Grid.ofRows
private theorem box30654_9_gram16_right_eq : splitChild? row30654Orientation.signs box30654_9_gram16_run0 0 0 6 8 (-103427988558199) true = box30654_9_gram16_right := by decide +kernel

private def box30654_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram16_left.bind (run row30654Orientation.signs 32 0x432121303120321032b64376317571a421a47364756363b853b8b3867386a175a165a76473647154b8637563a4b9b3a963b853b863a853a84387a2b654a6ba86a586758673868476b863))).map Grid.toRows)
private def box30654_9_gram17_run0 : Option (Grid 12) := box30654_9_gram17_run0Rows.map Grid.ofRows
private theorem box30654_9_gram17_run0_eq : (box30654_9_gram16_left.bind (run row30654Orientation.signs 32 0x432121303120321032b64376317571a421a47364756363b853b8b3867386a175a165a76473647154b8637563a4b9b3a963b853b863a853a84387a2b654a6ba86a586758673868476b863)) = box30654_9_gram17_run0 := by decide +kernel

private def box30654_9_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram17_run0.bind (run row30654Orientation.signs 5 0x432121303120321032b6))).map Grid.toRows)
private def box30654_9_gram17_run32 : Option (Grid 12) := box30654_9_gram17_run32Rows.map Grid.ofRows
private theorem box30654_9_gram17_run32_eq : (box30654_9_gram17_run0.bind (run row30654Orientation.signs 5 0x432121303120321032b6)) = box30654_9_gram17_run32 := by decide +kernel

private theorem box30654_9_gram17_run : box30654_9_gram16_left.bind (run row30654Orientation.signs 37 0x432121303120321032b64376317571a421a47364756363b853b8b3867386a175a165a76473647154b8637563a4b9b3a963b853b863a853a84387a2b654a6ba86a586758673868476b863) = box30654_9_gram17_run32 :=
  run_from_eq row30654Orientation.signs 32 5 0x432121303120321032b64376317571a421a47364756363b853b8b3867386a175a165a76473647154b8637563a4b9b3a963b853b863a853a84387a2b654a6ba86a586758673868476b863 box30654_9_gram17_run0_eq (box30654_9_gram17_run32_eq)

def box30654_9_gram17 : Tree 12 := .close 37 0x432121303120321032b64376317571a421a47364756363b853b8b3867386a175a165a76473647154b8637563a4b9b3a963b853b863a853a84387a2b654a6ba86a586758673868476b863
private theorem box30654_9_gram17_checked : box30654_9_gram17.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram16_left = true :=
  Tree.checkToFrom_close_eq box30654_9_gram17_run (by decide +kernel)

private def box30654_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram16_right.bind (run row30654Orientation.signs 22 0x5431312032104376317571a421a473b632b675867386a175a1657154b3a963a853a8a2b675a654a6a786a586))).map Grid.toRows)
private def box30654_9_gram18_run0 : Option (Grid 12) := box30654_9_gram18_run0Rows.map Grid.ofRows
private theorem box30654_9_gram18_run0_eq : (box30654_9_gram16_right.bind (run row30654Orientation.signs 22 0x5431312032104376317571a421a473b632b675867386a175a1657154b3a963a853a8a2b675a654a6a786a586)) = box30654_9_gram18_run0 := by decide +kernel

private theorem box30654_9_gram18_run : box30654_9_gram16_right.bind (run row30654Orientation.signs 22 0x5431312032104376317571a421a473b632b675867386a175a1657154b3a963a853a8a2b675a654a6a786a586) = box30654_9_gram18_run0 :=
  box30654_9_gram18_run0_eq

def box30654_9_gram18 : Tree 12 := .close 22 0x5431312032104376317571a421a473b632b675867386a175a1657154b3a963a853a8a2b675a654a6a786a586
private theorem box30654_9_gram18_checked : box30654_9_gram18.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box30654_9_gram18_run (by decide +kernel)

def box30654_9_gram16 : Tree 12 := .split 7 0x7364a4b964b742b764a7ba76b276 6 8 (-103427988558199) box30654_9_gram17 box30654_9_gram18
private theorem box30654_9_gram16_checked : box30654_9_gram16.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box30654_9_gram16_run box30654_9_gram16_left_eq box30654_9_gram16_right_eq box30654_9_gram17_checked box30654_9_gram18_checked

def box30654_9_gram12 : Tree 12 := .split 7 0xba5363a853a8a36563b863a8a586 6 7 (80539250930688) box30654_9_gram13 box30654_9_gram16
private theorem box30654_9_gram12_checked : box30654_9_gram12.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box30654_9_gram12_run box30654_9_gram12_left_eq box30654_9_gram12_right_eq box30654_9_gram13_checked box30654_9_gram16_checked

private def box30654_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram11_right.bind (run row30654Orientation.signs 2 0xa5866385))).map Grid.toRows)
private def box30654_9_gram19_run0 : Option (Grid 12) := box30654_9_gram19_run0Rows.map Grid.ofRows
private theorem box30654_9_gram19_run0_eq : (box30654_9_gram11_right.bind (run row30654Orientation.signs 2 0xa5866385)) = box30654_9_gram19_run0 := by decide +kernel

private theorem box30654_9_gram19_run : box30654_9_gram11_right.bind (run row30654Orientation.signs 2 0xa5866385) = box30654_9_gram19_run0 :=
  box30654_9_gram19_run0_eq

private def box30654_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram19_run0 0 0 6 7 (80539250930688) false).map Grid.toRows)
private def box30654_9_gram19_left : Option (Grid 12) := box30654_9_gram19_leftRows.map Grid.ofRows
private theorem box30654_9_gram19_left_eq : splitChild? row30654Orientation.signs box30654_9_gram19_run0 0 0 6 7 (80539250930688) false = box30654_9_gram19_left := by decide +kernel

private def box30654_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram19_run0 0 0 6 7 (80539250930688) true).map Grid.toRows)
private def box30654_9_gram19_right : Option (Grid 12) := box30654_9_gram19_rightRows.map Grid.ofRows
private theorem box30654_9_gram19_right_eq : splitChild? row30654Orientation.signs box30654_9_gram19_run0 0 0 6 7 (80539250930688) true = box30654_9_gram19_right := by decide +kernel

private def box30654_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram19_left.bind (run row30654Orientation.signs 5 0xa36564b782b675a6b876))).map Grid.toRows)
private def box30654_9_gram20_run0 : Option (Grid 12) := box30654_9_gram20_run0Rows.map Grid.ofRows
private theorem box30654_9_gram20_run0_eq : (box30654_9_gram19_left.bind (run row30654Orientation.signs 5 0xa36564b782b675a6b876)) = box30654_9_gram20_run0 := by decide +kernel

private theorem box30654_9_gram20_run : box30654_9_gram19_left.bind (run row30654Orientation.signs 5 0xa36564b782b675a6b876) = box30654_9_gram20_run0 :=
  box30654_9_gram20_run0_eq

private def box30654_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram20_run0 0 0 6 8 (-80539250930689) false).map Grid.toRows)
private def box30654_9_gram20_left : Option (Grid 12) := box30654_9_gram20_leftRows.map Grid.ofRows
private theorem box30654_9_gram20_left_eq : splitChild? row30654Orientation.signs box30654_9_gram20_run0 0 0 6 8 (-80539250930689) false = box30654_9_gram20_left := by decide +kernel

private def box30654_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram20_run0 0 0 6 8 (-80539250930689) true).map Grid.toRows)
private def box30654_9_gram20_right : Option (Grid 12) := box30654_9_gram20_rightRows.map Grid.ofRows
private theorem box30654_9_gram20_right_eq : splitChild? row30654Orientation.signs box30654_9_gram20_run0 0 0 6 8 (-80539250930689) true = box30654_9_gram20_right := by decide +kernel

private def box30654_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram20_left.bind (run row30654Orientation.signs 8 0x8053704253b863a853a8ba86a586b876))).map Grid.toRows)
private def box30654_9_gram21_run0 : Option (Grid 12) := box30654_9_gram21_run0Rows.map Grid.ofRows
private theorem box30654_9_gram21_run0_eq : (box30654_9_gram20_left.bind (run row30654Orientation.signs 8 0x8053704253b863a853a8ba86a586b876)) = box30654_9_gram21_run0 := by decide +kernel

private theorem box30654_9_gram21_run : box30654_9_gram20_left.bind (run row30654Orientation.signs 8 0x8053704253b863a853a8ba86a586b876) = box30654_9_gram21_run0 :=
  box30654_9_gram21_run0_eq

private def box30654_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram21_run0 0 0 6 7 (74817066523810) false).map Grid.toRows)
private def box30654_9_gram21_left : Option (Grid 12) := box30654_9_gram21_leftRows.map Grid.ofRows
private theorem box30654_9_gram21_left_eq : splitChild? row30654Orientation.signs box30654_9_gram21_run0 0 0 6 7 (74817066523810) false = box30654_9_gram21_left := by decide +kernel

private def box30654_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram21_run0 0 0 6 7 (74817066523810) true).map Grid.toRows)
private def box30654_9_gram21_right : Option (Grid 12) := box30654_9_gram21_rightRows.map Grid.ofRows
private theorem box30654_9_gram21_right_eq : splitChild? row30654Orientation.signs box30654_9_gram21_run0 0 0 6 7 (74817066523810) true = box30654_9_gram21_right := by decide +kernel

private def box30654_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram21_left.bind (run row30654Orientation.signs 22 0x7063708270626042405164a754a742a7738680b350b3b082b072a4b9b3a963b8b5a6a7867586ba76b2768276))).map Grid.toRows)
private def box30654_9_gram22_run0 : Option (Grid 12) := box30654_9_gram22_run0Rows.map Grid.ofRows
private theorem box30654_9_gram22_run0_eq : (box30654_9_gram21_left.bind (run row30654Orientation.signs 22 0x7063708270626042405164a754a742a7738680b350b3b082b072a4b9b3a963b8b5a6a7867586ba76b2768276)) = box30654_9_gram22_run0 := by decide +kernel

private theorem box30654_9_gram22_run : box30654_9_gram21_left.bind (run row30654Orientation.signs 22 0x7063708270626042405164a754a742a7738680b350b3b082b072a4b9b3a963b8b5a6a7867586ba76b2768276) = box30654_9_gram22_run0 :=
  box30654_9_gram22_run0_eq

def box30654_9_gram22 : Tree 12 := .close 22 0x7063708270626042405164a754a742a7738680b350b3b082b072a4b9b3a963b8b5a6a7867586ba76b2768276
private theorem box30654_9_gram22_checked : box30654_9_gram22.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box30654_9_gram22_run (by decide +kernel)

private def box30654_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram21_right.bind (run row30654Orientation.signs 23 0x406340826042405164a754a68476437680b350b3b082b072a4b9b3a963b864b742b7b5a6a7867386ba76b2768276))).map Grid.toRows)
private def box30654_9_gram23_run0 : Option (Grid 12) := box30654_9_gram23_run0Rows.map Grid.ofRows
private theorem box30654_9_gram23_run0_eq : (box30654_9_gram21_right.bind (run row30654Orientation.signs 23 0x406340826042405164a754a68476437680b350b3b082b072a4b9b3a963b864b742b7b5a6a7867386ba76b2768276)) = box30654_9_gram23_run0 := by decide +kernel

private theorem box30654_9_gram23_run : box30654_9_gram21_right.bind (run row30654Orientation.signs 23 0x406340826042405164a754a68476437680b350b3b082b072a4b9b3a963b864b742b7b5a6a7867386ba76b2768276) = box30654_9_gram23_run0 :=
  box30654_9_gram23_run0_eq

def box30654_9_gram23 : Tree 12 := .close 23 0x406340826042405164a754a68476437680b350b3b082b072a4b9b3a963b864b742b7b5a6a7867386ba76b2768276
private theorem box30654_9_gram23_checked : box30654_9_gram23.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box30654_9_gram23_run (by decide +kernel)

def box30654_9_gram21 : Tree 12 := .split 8 0x8053704253b863a853a8ba86a586b876 6 7 (74817066523810) box30654_9_gram22 box30654_9_gram23
private theorem box30654_9_gram21_checked : box30654_9_gram21.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box30654_9_gram21_run box30654_9_gram21_left_eq box30654_9_gram21_right_eq box30654_9_gram22_checked box30654_9_gram23_checked

private def box30654_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram20_right.bind (run row30654Orientation.signs 5 0x70828053a786a5868276))).map Grid.toRows)
private def box30654_9_gram24_run0 : Option (Grid 12) := box30654_9_gram24_run0Rows.map Grid.ofRows
private theorem box30654_9_gram24_run0_eq : (box30654_9_gram20_right.bind (run row30654Orientation.signs 5 0x70828053a786a5868276)) = box30654_9_gram24_run0 := by decide +kernel

private theorem box30654_9_gram24_run : box30654_9_gram20_right.bind (run row30654Orientation.signs 5 0x70828053a786a5868276) = box30654_9_gram24_run0 :=
  box30654_9_gram24_run0_eq

private def box30654_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram24_run0 0 0 6 7 (74817066523810) false).map Grid.toRows)
private def box30654_9_gram24_left : Option (Grid 12) := box30654_9_gram24_leftRows.map Grid.ofRows
private theorem box30654_9_gram24_left_eq : splitChild? row30654Orientation.signs box30654_9_gram24_run0 0 0 6 7 (74817066523810) false = box30654_9_gram24_left := by decide +kernel

private def box30654_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram24_run0 0 0 6 7 (74817066523810) true).map Grid.toRows)
private def box30654_9_gram24_right : Option (Grid 12) := box30654_9_gram24_rightRows.map Grid.ofRows
private theorem box30654_9_gram24_right_eq : splitChild? row30654Orientation.signs box30654_9_gram24_run0 0 0 6 7 (74817066523810) true = box30654_9_gram24_right := by decide +kernel

private def box30654_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram24_left.bind (run row30654Orientation.signs 32 0x50415421213032b531b5b18450b354a2b0824082b152405153b832b8a2b6b5a6ba76b47684768175715480b350b354a2b082b062a4b9b3a964a742a75287a2b6a7867586ba76b876b27682766072))).map Grid.toRows)
private def box30654_9_gram25_run0 : Option (Grid 12) := box30654_9_gram25_run0Rows.map Grid.ofRows
private theorem box30654_9_gram25_run0_eq : (box30654_9_gram24_left.bind (run row30654Orientation.signs 32 0x50415421213032b531b5b18450b354a2b0824082b152405153b832b8a2b6b5a6ba76b47684768175715480b350b354a2b082b062a4b9b3a964a742a75287a2b6a7867586ba76b876b27682766072)) = box30654_9_gram25_run0 := by decide +kernel

private def box30654_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram25_run0.bind (run row30654Orientation.signs 7 0x50415421213032b531b5b18450b3))).map Grid.toRows)
private def box30654_9_gram25_run32 : Option (Grid 12) := box30654_9_gram25_run32Rows.map Grid.ofRows
private theorem box30654_9_gram25_run32_eq : (box30654_9_gram25_run0.bind (run row30654Orientation.signs 7 0x50415421213032b531b5b18450b3)) = box30654_9_gram25_run32 := by decide +kernel

private theorem box30654_9_gram25_run : box30654_9_gram24_left.bind (run row30654Orientation.signs 39 0x50415421213032b531b5b18450b354a2b0824082b152405153b832b8a2b6b5a6ba76b47684768175715480b350b354a2b082b062a4b9b3a964a742a75287a2b6a7867586ba76b876b27682766072) = box30654_9_gram25_run32 :=
  run_from_eq row30654Orientation.signs 32 7 0x50415421213032b531b5b18450b354a2b0824082b152405153b832b8a2b6b5a6ba76b47684768175715480b350b354a2b082b062a4b9b3a964a742a75287a2b6a7867586ba76b876b27682766072 box30654_9_gram25_run0_eq (box30654_9_gram25_run32_eq)

def box30654_9_gram25 : Tree 12 := .close 39 0x50415421213032b531b5b18450b354a2b0824082b152405153b832b8a2b6b5a6ba76b47684768175715480b350b354a2b082b062a4b9b3a964a742a75287a2b6a7867586ba76b876b27682766072
private theorem box30654_9_gram25_checked : box30654_9_gram25.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box30654_9_gram25_run (by decide +kernel)

private def box30654_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram24_right.bind (run row30654Orientation.signs 21 0x80424051847680b350b354a2b08280b3b082b062a4b9b3a964a752877586ba76b876b276a27682766072))).map Grid.toRows)
private def box30654_9_gram26_run0 : Option (Grid 12) := box30654_9_gram26_run0Rows.map Grid.ofRows
private theorem box30654_9_gram26_run0_eq : (box30654_9_gram24_right.bind (run row30654Orientation.signs 21 0x80424051847680b350b354a2b08280b3b082b062a4b9b3a964a752877586ba76b876b276a27682766072)) = box30654_9_gram26_run0 := by decide +kernel

private theorem box30654_9_gram26_run : box30654_9_gram24_right.bind (run row30654Orientation.signs 21 0x80424051847680b350b354a2b08280b3b082b062a4b9b3a964a752877586ba76b876b276a27682766072) = box30654_9_gram26_run0 :=
  box30654_9_gram26_run0_eq

def box30654_9_gram26 : Tree 12 := .close 21 0x80424051847680b350b354a2b08280b3b082b062a4b9b3a964a752877586ba76b876b276a27682766072
private theorem box30654_9_gram26_checked : box30654_9_gram26.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram24_right = true :=
  Tree.checkToFrom_close_eq box30654_9_gram26_run (by decide +kernel)

def box30654_9_gram24 : Tree 12 := .split 5 0x70828053a786a5868276 6 7 (74817066523810) box30654_9_gram25 box30654_9_gram26
private theorem box30654_9_gram24_checked : box30654_9_gram24.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box30654_9_gram24_run box30654_9_gram24_left_eq box30654_9_gram24_right_eq box30654_9_gram25_checked box30654_9_gram26_checked

def box30654_9_gram20 : Tree 12 := .split 5 0xa36564b782b675a6b876 6 8 (-80539250930689) box30654_9_gram21 box30654_9_gram24
private theorem box30654_9_gram20_checked : box30654_9_gram20.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram19_left = true :=
  Tree.checkToFrom_split_eq box30654_9_gram20_run box30654_9_gram20_left_eq box30654_9_gram20_right_eq box30654_9_gram21_checked box30654_9_gram24_checked

private def box30654_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram19_right.bind (run row30654Orientation.signs 11 0xa4b9b3a9a3b6a2b6ba7664b742b764a775a6a786b276))).map Grid.toRows)
private def box30654_9_gram27_run0 : Option (Grid 12) := box30654_9_gram27_run0Rows.map Grid.ofRows
private theorem box30654_9_gram27_run0_eq : (box30654_9_gram19_right.bind (run row30654Orientation.signs 11 0xa4b9b3a9a3b6a2b6ba7664b742b764a775a6a786b276)) = box30654_9_gram27_run0 := by decide +kernel

private theorem box30654_9_gram27_run : box30654_9_gram19_right.bind (run row30654Orientation.signs 11 0xa4b9b3a9a3b6a2b6ba7664b742b764a775a6a786b276) = box30654_9_gram27_run0 :=
  box30654_9_gram27_run0_eq

private def box30654_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram27_run0 0 0 6 8 (-80539250930689) false).map Grid.toRows)
private def box30654_9_gram27_left : Option (Grid 12) := box30654_9_gram27_leftRows.map Grid.ofRows
private theorem box30654_9_gram27_left_eq : splitChild? row30654Orientation.signs box30654_9_gram27_run0 0 0 6 8 (-80539250930689) false = box30654_9_gram27_left := by decide +kernel

private def box30654_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram27_run0 0 0 6 8 (-80539250930689) true).map Grid.toRows)
private def box30654_9_gram27_right : Option (Grid 12) := box30654_9_gram27_rightRows.map Grid.ofRows
private theorem box30654_9_gram27_right_eq : splitChild? row30654Orientation.signs box30654_9_gram27_run0 0 0 6 8 (-80539250930689) true = box30654_9_gram27_right := by decide +kernel

private def box30654_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram27_left.bind (run row30654Orientation.signs 21 0x70437351435131203210317571a421a4a175a165715432b654a6738663b863a853a864a7a786a5867586))).map Grid.toRows)
private def box30654_9_gram28_run0 : Option (Grid 12) := box30654_9_gram28_run0Rows.map Grid.ofRows
private theorem box30654_9_gram28_run0_eq : (box30654_9_gram27_left.bind (run row30654Orientation.signs 21 0x70437351435131203210317571a421a4a175a165715432b654a6738663b863a853a864a7a786a5867586)) = box30654_9_gram28_run0 := by decide +kernel

private theorem box30654_9_gram28_run : box30654_9_gram27_left.bind (run row30654Orientation.signs 21 0x70437351435131203210317571a421a4a175a165715432b654a6738663b863a853a864a7a786a5867586) = box30654_9_gram28_run0 :=
  box30654_9_gram28_run0_eq

def box30654_9_gram28 : Tree 12 := .close 21 0x70437351435131203210317571a421a4a175a165715432b654a6738663b863a853a864a7a786a5867586
private theorem box30654_9_gram28_checked : box30654_9_gram28.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram27_left = true :=
  Tree.checkToFrom_close_eq box30654_9_gram28_run (by decide +kernel)

private def box30654_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram27_right.bind (run row30654Orientation.signs 32 0x31646153637273513120321031b571a421a4b184b174a175817571a4a175715432b654a673864386b4768476a18581757154a4b963b853b863a864a7b5a654a6ba86a786a5867586b876))).map Grid.toRows)
private def box30654_9_gram29_run0 : Option (Grid 12) := box30654_9_gram29_run0Rows.map Grid.ofRows
private theorem box30654_9_gram29_run0_eq : (box30654_9_gram27_right.bind (run row30654Orientation.signs 32 0x31646153637273513120321031b571a421a4b184b174a175817571a4a175715432b654a673864386b4768476a18581757154a4b963b853b863a864a7b5a654a6ba86a786a5867586b876)) = box30654_9_gram29_run0 := by decide +kernel

private def box30654_9_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram29_run0.bind (run row30654Orientation.signs 5 0x31646153637273513120))).map Grid.toRows)
private def box30654_9_gram29_run32 : Option (Grid 12) := box30654_9_gram29_run32Rows.map Grid.ofRows
private theorem box30654_9_gram29_run32_eq : (box30654_9_gram29_run0.bind (run row30654Orientation.signs 5 0x31646153637273513120)) = box30654_9_gram29_run32 := by decide +kernel

private theorem box30654_9_gram29_run : box30654_9_gram27_right.bind (run row30654Orientation.signs 37 0x31646153637273513120321031b571a421a4b184b174a175817571a4a175715432b654a673864386b4768476a18581757154a4b963b853b863a864a7b5a654a6ba86a786a5867586b876) = box30654_9_gram29_run32 :=
  run_from_eq row30654Orientation.signs 32 5 0x31646153637273513120321031b571a421a4b184b174a175817571a4a175715432b654a673864386b4768476a18581757154a4b963b853b863a864a7b5a654a6ba86a786a5867586b876 box30654_9_gram29_run0_eq (box30654_9_gram29_run32_eq)

def box30654_9_gram29 : Tree 12 := .close 37 0x31646153637273513120321031b571a421a4b184b174a175817571a4a175715432b654a673864386b4768476a18581757154a4b963b853b863a864a7b5a654a6ba86a786a5867586b876
private theorem box30654_9_gram29_checked : box30654_9_gram29.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram27_right = true :=
  Tree.checkToFrom_close_eq box30654_9_gram29_run (by decide +kernel)

def box30654_9_gram27 : Tree 12 := .split 11 0xa4b9b3a9a3b6a2b6ba7664b742b764a775a6a786b276 6 8 (-80539250930689) box30654_9_gram28 box30654_9_gram29
private theorem box30654_9_gram27_checked : box30654_9_gram27.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram19_right = true :=
  Tree.checkToFrom_split_eq box30654_9_gram27_run box30654_9_gram27_left_eq box30654_9_gram27_right_eq box30654_9_gram28_checked box30654_9_gram29_checked

def box30654_9_gram19 : Tree 12 := .split 2 0xa5866385 6 7 (80539250930688) box30654_9_gram20 box30654_9_gram27
private theorem box30654_9_gram19_checked : box30654_9_gram19.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram11_right = true :=
  Tree.checkToFrom_split_eq box30654_9_gram19_run box30654_9_gram19_left_eq box30654_9_gram19_right_eq box30654_9_gram20_checked box30654_9_gram27_checked

def box30654_9_gram11 : Tree 12 := .split 4 0xba72b462b2766472 6 8 (-91983619744444) box30654_9_gram12 box30654_9_gram19
private theorem box30654_9_gram11_checked : box30654_9_gram11.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box30654_9_gram11_run box30654_9_gram11_left_eq box30654_9_gram11_right_eq box30654_9_gram12_checked box30654_9_gram19_checked

private def box30654_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram10_right.bind (run row30654Orientation.signs 8 0xba4264b742b764a7ba72b46264b7b276))).map Grid.toRows)
private def box30654_9_gram30_run0 : Option (Grid 12) := box30654_9_gram30_run0Rows.map Grid.ofRows
private theorem box30654_9_gram30_run0_eq : (box30654_9_gram10_right.bind (run row30654Orientation.signs 8 0xba4264b742b764a7ba72b46264b7b276)) = box30654_9_gram30_run0 := by decide +kernel

private theorem box30654_9_gram30_run : box30654_9_gram10_right.bind (run row30654Orientation.signs 8 0xba4264b742b764a7ba72b46264b7b276) = box30654_9_gram30_run0 :=
  box30654_9_gram30_run0_eq

private def box30654_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram30_run0 0 0 6 8 (-91983619744444) false).map Grid.toRows)
private def box30654_9_gram30_left : Option (Grid 12) := box30654_9_gram30_leftRows.map Grid.ofRows
private theorem box30654_9_gram30_left_eq : splitChild? row30654Orientation.signs box30654_9_gram30_run0 0 0 6 8 (-91983619744444) false = box30654_9_gram30_left := by decide +kernel

private def box30654_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram30_run0 0 0 6 8 (-91983619744444) true).map Grid.toRows)
private def box30654_9_gram30_right : Option (Grid 12) := box30654_9_gram30_rightRows.map Grid.ofRows
private theorem box30654_9_gram30_right_eq : splitChild? row30654Orientation.signs box30654_9_gram30_run0 0 0 6 8 (-91983619744444) true = box30654_9_gram30_right := by decide +kernel

private def box30654_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram30_left.bind (run row30654Orientation.signs 6 0x63a853a8a36563b863a8a586))).map Grid.toRows)
private def box30654_9_gram31_run0 : Option (Grid 12) := box30654_9_gram31_run0Rows.map Grid.ofRows
private theorem box30654_9_gram31_run0_eq : (box30654_9_gram30_left.bind (run row30654Orientation.signs 6 0x63a853a8a36563b863a8a586)) = box30654_9_gram31_run0 := by decide +kernel

private theorem box30654_9_gram31_run : box30654_9_gram30_left.bind (run row30654Orientation.signs 6 0x63a853a8a36563b863a8a586) = box30654_9_gram31_run0 :=
  box30654_9_gram31_run0_eq

private def box30654_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram31_run0 0 0 6 7 (103427988558198) false).map Grid.toRows)
private def box30654_9_gram31_left : Option (Grid 12) := box30654_9_gram31_leftRows.map Grid.ofRows
private theorem box30654_9_gram31_left_eq : splitChild? row30654Orientation.signs box30654_9_gram31_run0 0 0 6 7 (103427988558198) false = box30654_9_gram31_left := by decide +kernel

private def box30654_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram31_run0 0 0 6 7 (103427988558198) true).map Grid.toRows)
private def box30654_9_gram31_right : Option (Grid 12) := box30654_9_gram31_rightRows.map Grid.ofRows
private theorem box30654_9_gram31_right_eq : splitChild? row30654Orientation.signs box30654_9_gram31_run0 0 0 6 7 (103427988558198) true = box30654_9_gram31_right := by decide +kernel

private def box30654_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram31_left.bind (run row30654Orientation.signs 22 0x60436042405154a650b3b0828073b072703232b6b5a67364a4b9b3a964b743877386ba76b4768476b2768276))).map Grid.toRows)
private def box30654_9_gram32_run0 : Option (Grid 12) := box30654_9_gram32_run0Rows.map Grid.ofRows
private theorem box30654_9_gram32_run0_eq : (box30654_9_gram31_left.bind (run row30654Orientation.signs 22 0x60436042405154a650b3b0828073b072703232b6b5a67364a4b9b3a964b743877386ba76b4768476b2768276)) = box30654_9_gram32_run0 := by decide +kernel

private theorem box30654_9_gram32_run : box30654_9_gram31_left.bind (run row30654Orientation.signs 22 0x60436042405154a650b3b0828073b072703232b6b5a67364a4b9b3a964b743877386ba76b4768476b2768276) = box30654_9_gram32_run0 :=
  box30654_9_gram32_run0_eq

def box30654_9_gram32 : Tree 12 := .close 22 0x60436042405154a650b3b0828073b072703232b6b5a67364a4b9b3a964b743877386ba76b4768476b2768276
private theorem box30654_9_gram32_checked : box30654_9_gram32.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram31_left = true :=
  Tree.checkToFrom_close_eq box30654_9_gram32_run (by decide +kernel)

private def box30654_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram31_right.bind (run row30654Orientation.signs 29 0x4321213031203210438732b6847631b5b1942184815484635463b1439143b462b3a964b742b764a74387b5a67386ba76b4768476b2768276a764))).map Grid.toRows)
private def box30654_9_gram33_run0 : Option (Grid 12) := box30654_9_gram33_run0Rows.map Grid.ofRows
private theorem box30654_9_gram33_run0_eq : (box30654_9_gram31_right.bind (run row30654Orientation.signs 29 0x4321213031203210438732b6847631b5b1942184815484635463b1439143b462b3a964b742b764a74387b5a67386ba76b4768476b2768276a764)) = box30654_9_gram33_run0 := by decide +kernel

private theorem box30654_9_gram33_run : box30654_9_gram31_right.bind (run row30654Orientation.signs 29 0x4321213031203210438732b6847631b5b1942184815484635463b1439143b462b3a964b742b764a74387b5a67386ba76b4768476b2768276a764) = box30654_9_gram33_run0 :=
  box30654_9_gram33_run0_eq

def box30654_9_gram33 : Tree 12 := .close 29 0x4321213031203210438732b6847631b5b1942184815484635463b1439143b462b3a964b742b764a74387b5a67386ba76b4768476b2768276a764
private theorem box30654_9_gram33_checked : box30654_9_gram33.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box30654_9_gram33_run (by decide +kernel)

def box30654_9_gram31 : Tree 12 := .split 6 0x63a853a8a36563b863a8a586 6 7 (103427988558198) box30654_9_gram32 box30654_9_gram33
private theorem box30654_9_gram31_checked : box30654_9_gram31.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram30_left = true :=
  Tree.checkToFrom_split_eq box30654_9_gram31_run box30654_9_gram31_left_eq box30654_9_gram31_right_eq box30654_9_gram32_checked box30654_9_gram33_checked

private def box30654_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram30_right.bind (run row30654Orientation.signs 4 0x63a8a36563a8a586))).map Grid.toRows)
private def box30654_9_gram34_run0 : Option (Grid 12) := box30654_9_gram34_run0Rows.map Grid.ofRows
private theorem box30654_9_gram34_run0_eq : (box30654_9_gram30_right.bind (run row30654Orientation.signs 4 0x63a8a36563a8a586)) = box30654_9_gram34_run0 := by decide +kernel

private theorem box30654_9_gram34_run : box30654_9_gram30_right.bind (run row30654Orientation.signs 4 0x63a8a36563a8a586) = box30654_9_gram34_run0 :=
  box30654_9_gram34_run0_eq

private def box30654_9_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram34_run0 0 0 6 7 (103427988558198) false).map Grid.toRows)
private def box30654_9_gram34_left : Option (Grid 12) := box30654_9_gram34_leftRows.map Grid.ofRows
private theorem box30654_9_gram34_left_eq : splitChild? row30654Orientation.signs box30654_9_gram34_run0 0 0 6 7 (103427988558198) false = box30654_9_gram34_left := by decide +kernel

private def box30654_9_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram34_run0 0 0 6 7 (103427988558198) true).map Grid.toRows)
private def box30654_9_gram34_right : Option (Grid 12) := box30654_9_gram34_rightRows.map Grid.ofRows
private theorem box30654_9_gram34_right_eq : splitChild? row30654Orientation.signs box30654_9_gram34_run0 0 0 6 7 (103427988558198) true = box30654_9_gram34_right := by decide +kernel

private def box30654_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram34_left.bind (run row30654Orientation.signs 10 0x7364a4b9b3a9a2b6ba76a76464b742b7b476b276))).map Grid.toRows)
private def box30654_9_gram35_run0 : Option (Grid 12) := box30654_9_gram35_run0Rows.map Grid.ofRows
private theorem box30654_9_gram35_run0_eq : (box30654_9_gram34_left.bind (run row30654Orientation.signs 10 0x7364a4b9b3a9a2b6ba76a76464b742b7b476b276)) = box30654_9_gram35_run0 := by decide +kernel

private theorem box30654_9_gram35_run : box30654_9_gram34_left.bind (run row30654Orientation.signs 10 0x7364a4b9b3a9a2b6ba76a76464b742b7b476b276) = box30654_9_gram35_run0 :=
  box30654_9_gram35_run0_eq

private def box30654_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram35_run0 0 0 6 8 (-80539250930689) false).map Grid.toRows)
private def box30654_9_gram35_left : Option (Grid 12) := box30654_9_gram35_leftRows.map Grid.ofRows
private theorem box30654_9_gram35_left_eq : splitChild? row30654Orientation.signs box30654_9_gram35_run0 0 0 6 8 (-80539250930689) false = box30654_9_gram35_left := by decide +kernel

private def box30654_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram35_run0 0 0 6 8 (-80539250930689) true).map Grid.toRows)
private def box30654_9_gram35_right : Option (Grid 12) := box30654_9_gram35_rightRows.map Grid.ofRows
private theorem box30654_9_gram35_right_eq : splitChild? row30654Orientation.signs box30654_9_gram35_run0 0 0 6 8 (-80539250930689) true = box30654_9_gram35_right := by decide +kernel

private def box30654_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram35_left.bind (run row30654Orientation.signs 19 0x5431312021a4213032b654a64386a175a165715463b863a853a864a775a654a6a58675868476))).map Grid.toRows)
private def box30654_9_gram36_run0 : Option (Grid 12) := box30654_9_gram36_run0Rows.map Grid.ofRows
private theorem box30654_9_gram36_run0_eq : (box30654_9_gram35_left.bind (run row30654Orientation.signs 19 0x5431312021a4213032b654a64386a175a165715463b863a853a864a775a654a6a58675868476)) = box30654_9_gram36_run0 := by decide +kernel

private theorem box30654_9_gram36_run : box30654_9_gram35_left.bind (run row30654Orientation.signs 19 0x5431312021a4213032b654a64386a175a165715463b863a853a864a775a654a6a58675868476) = box30654_9_gram36_run0 :=
  box30654_9_gram36_run0_eq

def box30654_9_gram36 : Tree 12 := .close 19 0x5431312021a4213032b654a64386a175a165715463b863a853a864a775a654a6a58675868476
private theorem box30654_9_gram36_checked : box30654_9_gram36.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box30654_9_gram36_run (by decide +kernel)

private def box30654_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram35_right.bind (run row30654Orientation.signs 23 0x5341543131203210317571a421a432b654a67586738643868476a175a165715463a864a775a654a6a786a5867586))).map Grid.toRows)
private def box30654_9_gram37_run0 : Option (Grid 12) := box30654_9_gram37_run0Rows.map Grid.ofRows
private theorem box30654_9_gram37_run0_eq : (box30654_9_gram35_right.bind (run row30654Orientation.signs 23 0x5341543131203210317571a421a432b654a67586738643868476a175a165715463a864a775a654a6a786a5867586)) = box30654_9_gram37_run0 := by decide +kernel

private theorem box30654_9_gram37_run : box30654_9_gram35_right.bind (run row30654Orientation.signs 23 0x5341543131203210317571a421a432b654a67586738643868476a175a165715463a864a775a654a6a786a5867586) = box30654_9_gram37_run0 :=
  box30654_9_gram37_run0_eq

def box30654_9_gram37 : Tree 12 := .close 23 0x5341543131203210317571a421a432b654a67586738643868476a175a165715463a864a775a654a6a786a5867586
private theorem box30654_9_gram37_checked : box30654_9_gram37.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box30654_9_gram37_run (by decide +kernel)

def box30654_9_gram35 : Tree 12 := .split 10 0x7364a4b9b3a9a2b6ba76a76464b742b7b476b276 6 8 (-80539250930689) box30654_9_gram36 box30654_9_gram37
private theorem box30654_9_gram35_checked : box30654_9_gram35.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram34_left = true :=
  Tree.checkToFrom_split_eq box30654_9_gram35_run box30654_9_gram35_left_eq box30654_9_gram35_right_eq box30654_9_gram36_checked box30654_9_gram37_checked

private def box30654_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram34_right.bind (run row30654Orientation.signs 23 0x5431312021a4a175a174715432b675a654a64386a4768476a764a4b9b3a964b742b764a7a2b6ba76b476b276a764))).map Grid.toRows)
private def box30654_9_gram38_run0 : Option (Grid 12) := box30654_9_gram38_run0Rows.map Grid.ofRows
private theorem box30654_9_gram38_run0_eq : (box30654_9_gram34_right.bind (run row30654Orientation.signs 23 0x5431312021a4a175a174715432b675a654a64386a4768476a764a4b9b3a964b742b764a7a2b6ba76b476b276a764)) = box30654_9_gram38_run0 := by decide +kernel

private theorem box30654_9_gram38_run : box30654_9_gram34_right.bind (run row30654Orientation.signs 23 0x5431312021a4a175a174715432b675a654a64386a4768476a764a4b9b3a964b742b764a7a2b6ba76b476b276a764) = box30654_9_gram38_run0 :=
  box30654_9_gram38_run0_eq

def box30654_9_gram38 : Tree 12 := .close 23 0x5431312021a4a175a174715432b675a654a64386a4768476a764a4b9b3a964b742b764a7a2b6ba76b476b276a764
private theorem box30654_9_gram38_checked : box30654_9_gram38.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram34_right = true :=
  Tree.checkToFrom_close_eq box30654_9_gram38_run (by decide +kernel)

def box30654_9_gram34 : Tree 12 := .split 4 0x63a8a36563a8a586 6 7 (103427988558198) box30654_9_gram35 box30654_9_gram38
private theorem box30654_9_gram34_checked : box30654_9_gram34.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram30_right = true :=
  Tree.checkToFrom_split_eq box30654_9_gram34_run box30654_9_gram34_left_eq box30654_9_gram34_right_eq box30654_9_gram35_checked box30654_9_gram38_checked

def box30654_9_gram30 : Tree 12 := .split 8 0xba4264b742b764a7ba72b46264b7b276 6 8 (-91983619744444) box30654_9_gram31 box30654_9_gram34
private theorem box30654_9_gram30_checked : box30654_9_gram30.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box30654_9_gram30_run box30654_9_gram30_left_eq box30654_9_gram30_right_eq box30654_9_gram31_checked box30654_9_gram34_checked

def box30654_9_gram10 : Tree 12 := .split 1 0x64a7 6 7 (91983619744443) box30654_9_gram11 box30654_9_gram30
private theorem box30654_9_gram10_checked : box30654_9_gram10.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box30654_9_gram10_run box30654_9_gram10_left_eq box30654_9_gram10_right_eq box30654_9_gram11_checked box30654_9_gram30_checked

def box30654_9_gram8 : Tree 12 := .split 1 0x63b8 6 7 (69094882116933) box30654_9_gram9 box30654_9_gram10
private theorem box30654_9_gram8_checked : box30654_9_gram8.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box30654_9_gram8_run box30654_9_gram8_left_eq box30654_9_gram8_right_eq box30654_9_gram9_checked box30654_9_gram10_checked

private def box30654_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram7_right.bind (run row30654Orientation.signs 11 0xa58686a5a58686a5a58686a5a58686a5a58686a5a586))).map Grid.toRows)
private def box30654_9_gram39_run0 : Option (Grid 12) := box30654_9_gram39_run0Rows.map Grid.ofRows
private theorem box30654_9_gram39_run0_eq : (box30654_9_gram7_right.bind (run row30654Orientation.signs 11 0xa58686a5a58686a5a58686a5a58686a5a58686a5a586)) = box30654_9_gram39_run0 := by decide +kernel

private theorem box30654_9_gram39_run : box30654_9_gram7_right.bind (run row30654Orientation.signs 11 0xa58686a5a58686a5a58686a5a58686a5a58686a5a586) = box30654_9_gram39_run0 :=
  box30654_9_gram39_run0_eq

def box30654_9_gram39 : Tree 12 := .close 11 0xa58686a5a58686a5a58686a5a58686a5a58686a5a586
private theorem box30654_9_gram39_checked : box30654_9_gram39.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box30654_9_gram39_run (by decide +kernel)

def box30654_9_gram7 : Tree 12 := .split 0 0x0 6 8 (-69094882116934) box30654_9_gram8 box30654_9_gram39
private theorem box30654_9_gram7_checked : box30654_9_gram7.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box30654_9_gram7_run box30654_9_gram7_left_eq box30654_9_gram7_right_eq box30654_9_gram8_checked box30654_9_gram39_checked

def box30654_9_gram1 : Tree 12 := .split 0 0x0 6 8 (-114872357371954) box30654_9_gram2 box30654_9_gram7
private theorem box30654_9_gram1_checked : box30654_9_gram1.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box30654_9_gram1_run box30654_9_gram1_left_eq box30654_9_gram1_right_eq box30654_9_gram2_checked box30654_9_gram7_checked

private def box30654_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram0_right.bind (run row30654Orientation.signs 4 0x86b796a764a7a576))).map Grid.toRows)
private def box30654_9_gram40_run0 : Option (Grid 12) := box30654_9_gram40_run0Rows.map Grid.ofRows
private theorem box30654_9_gram40_run0_eq : (box30654_9_gram0_right.bind (run row30654Orientation.signs 4 0x86b796a764a7a576)) = box30654_9_gram40_run0 := by decide +kernel

private theorem box30654_9_gram40_run : box30654_9_gram0_right.bind (run row30654Orientation.signs 4 0x86b796a764a7a576) = box30654_9_gram40_run0 :=
  box30654_9_gram40_run0_eq

private def box30654_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram40_run0 0 0 6 8 (-81572549180309) false).map Grid.toRows)
private def box30654_9_gram40_left : Option (Grid 12) := box30654_9_gram40_leftRows.map Grid.ofRows
private theorem box30654_9_gram40_left_eq : splitChild? row30654Orientation.signs box30654_9_gram40_run0 0 0 6 8 (-81572549180309) false = box30654_9_gram40_left := by decide +kernel

private def box30654_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram40_run0 0 0 6 8 (-81572549180309) true).map Grid.toRows)
private def box30654_9_gram40_right : Option (Grid 12) := box30654_9_gram40_rightRows.map Grid.ofRows
private theorem box30654_9_gram40_right_eq : splitChild? row30654Orientation.signs box30654_9_gram40_run0 0 0 6 8 (-81572549180309) true = box30654_9_gram40_right := by decide +kernel

private def box30654_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram40_left.bind (run row30654Orientation.signs 32 0x97b676a49764a49264b996b792b742b796a764a742a797b6b476a476b27676a4a764976496b764b796a764a797b6a47676a4a764976464b796a776a49764b46264b796a776a49764b46264b776a4b46264b7b473738663a8a36576b863b863a8b286))).map Grid.toRows)
private def box30654_9_gram41_run0 : Option (Grid 12) := box30654_9_gram41_run0Rows.map Grid.ofRows
private theorem box30654_9_gram41_run0_eq : (box30654_9_gram40_left.bind (run row30654Orientation.signs 32 0x97b676a49764a49264b996b792b742b796a764a742a797b6b476a476b27676a4a764976496b764b796a764a797b6a47676a4a764976464b796a776a49764b46264b796a776a49764b46264b776a4b46264b7b473738663a8a36576b863b863a8b286)) = box30654_9_gram41_run0 := by decide +kernel

private def box30654_9_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram41_run0.bind (run row30654Orientation.signs 17 0x97b676a49764a49264b996b792b742b796a764a742a797b6b476a476b27676a4a764))).map Grid.toRows)
private def box30654_9_gram41_run32 : Option (Grid 12) := box30654_9_gram41_run32Rows.map Grid.ofRows
private theorem box30654_9_gram41_run32_eq : (box30654_9_gram41_run0.bind (run row30654Orientation.signs 17 0x97b676a49764a49264b996b792b742b796a764a742a797b6b476a476b27676a4a764)) = box30654_9_gram41_run32 := by decide +kernel

private theorem box30654_9_gram41_run : box30654_9_gram40_left.bind (run row30654Orientation.signs 49 0x97b676a49764a49264b996b792b742b796a764a742a797b6b476a476b27676a4a764976496b764b796a764a797b6a47676a4a764976464b796a776a49764b46264b796a776a49764b46264b776a4b46264b7b473738663a8a36576b863b863a8b286) = box30654_9_gram41_run32 :=
  run_from_eq row30654Orientation.signs 32 17 0x97b676a49764a49264b996b792b742b796a764a742a797b6b476a476b27676a4a764976496b764b796a764a797b6a47676a4a764976464b796a776a49764b46264b796a776a49764b46264b776a4b46264b7b473738663a8a36576b863b863a8b286 box30654_9_gram41_run0_eq (box30654_9_gram41_run32_eq)

def box30654_9_gram41 : Tree 12 := .close 49 0x97b676a49764a49264b996b792b742b796a764a742a797b6b476a476b27676a4a764976496b764b796a764a797b6a47676a4a764976464b796a776a49764b46264b796a776a49764b46264b776a4b46264b7b473738663a8a36576b863b863a8b286
private theorem box30654_9_gram41_checked : box30654_9_gram41.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram40_left = true :=
  Tree.checkToFrom_close_eq box30654_9_gram41_run (by decide +kernel)

private theorem box30654_9_gram42_run : box30654_9_gram40_right.bind (run row30654Orientation.signs 0 0x0) = box30654_9_gram40_right :=
  run_from_zero row30654Orientation.signs 0 box30654_9_gram40_right

private def box30654_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram40_right 0 0 6 7 (160649832626973) false).map Grid.toRows)
private def box30654_9_gram42_left : Option (Grid 12) := box30654_9_gram42_leftRows.map Grid.ofRows
private theorem box30654_9_gram42_left_eq : splitChild? row30654Orientation.signs box30654_9_gram40_right 0 0 6 7 (160649832626973) false = box30654_9_gram42_left := by decide +kernel

private def box30654_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_9_gram40_right 0 0 6 7 (160649832626973) true).map Grid.toRows)
private def box30654_9_gram42_right : Option (Grid 12) := box30654_9_gram42_rightRows.map Grid.ofRows
private theorem box30654_9_gram42_right_eq : splitChild? row30654Orientation.signs box30654_9_gram40_right 0 0 6 7 (160649832626973) true = box30654_9_gram42_right := by decide +kernel

private def box30654_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram42_left.bind (run row30654Orientation.signs 28 0x97b6976476b964b996b796a797b676a4976496b764b796a764a7a47676a4a764976464b796a7a47676a4976464b7b46264b7b49797b6b276))).map Grid.toRows)
private def box30654_9_gram43_run0 : Option (Grid 12) := box30654_9_gram43_run0Rows.map Grid.ofRows
private theorem box30654_9_gram43_run0_eq : (box30654_9_gram42_left.bind (run row30654Orientation.signs 28 0x97b6976476b964b996b796a797b676a4976496b764b796a764a7a47676a4a764976464b796a7a47676a4976464b7b46264b7b49797b6b276)) = box30654_9_gram43_run0 := by decide +kernel

private theorem box30654_9_gram43_run : box30654_9_gram42_left.bind (run row30654Orientation.signs 28 0x97b6976476b964b996b796a797b676a4976496b764b796a764a7a47676a4a764976464b796a7a47676a4976464b7b46264b7b49797b6b276) = box30654_9_gram43_run0 :=
  box30654_9_gram43_run0_eq

def box30654_9_gram43 : Tree 12 := .close 28 0x97b6976476b964b996b796a797b676a4976496b764b796a764a7a47676a4a764976464b796a7a47676a4976464b7b46264b7b49797b6b276
private theorem box30654_9_gram43_checked : box30654_9_gram43.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram42_left = true :=
  Tree.checkToFrom_close_eq box30654_9_gram43_run (by decide +kernel)

private def box30654_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_9_gram42_right.bind (run row30654Orientation.signs 1 0xa576))).map Grid.toRows)
private def box30654_9_gram44_run0 : Option (Grid 12) := box30654_9_gram44_run0Rows.map Grid.ofRows
private theorem box30654_9_gram44_run0_eq : (box30654_9_gram42_right.bind (run row30654Orientation.signs 1 0xa576)) = box30654_9_gram44_run0 := by decide +kernel

private theorem box30654_9_gram44_run : box30654_9_gram42_right.bind (run row30654Orientation.signs 1 0xa576) = box30654_9_gram44_run0 :=
  box30654_9_gram44_run0_eq

def box30654_9_gram44 : Tree 12 := .close 1 0xa576
private theorem box30654_9_gram44_checked : box30654_9_gram44.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram42_right = true :=
  Tree.checkToFrom_close_eq box30654_9_gram44_run (by decide +kernel)

def box30654_9_gram42 : Tree 12 := .split 0 0x0 6 7 (160649832626973) box30654_9_gram43 box30654_9_gram44
private theorem box30654_9_gram42_checked : box30654_9_gram42.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram40_right = true :=
  Tree.checkToFrom_split_eq box30654_9_gram42_run box30654_9_gram42_left_eq box30654_9_gram42_right_eq box30654_9_gram43_checked box30654_9_gram44_checked

def box30654_9_gram40 : Tree 12 := .split 4 0x86b796a764a7a576 6 8 (-81572549180309) box30654_9_gram41 box30654_9_gram42
private theorem box30654_9_gram40_checked : box30654_9_gram40.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box30654_9_gram40_run box30654_9_gram40_left_eq box30654_9_gram40_right_eq box30654_9_gram41_checked box30654_9_gram42_checked

def box30654_9_gram0 : Tree 12 := .split 3 0x53b842a7a384 6 7 (114872357371953) box30654_9_gram1 box30654_9_gram40
private theorem box30654_9_gram0_checked : box30654_9_gram0.checkToFrom row30654Orientation.signs (fun _ => false) box30654_9_start = true :=
  Tree.checkToFrom_split_eq box30654_9_gram0_run box30654_9_gram0_left_eq box30654_9_gram0_right_eq box30654_9_gram1_checked box30654_9_gram40_checked

def box30654_9 : CoherenceTree 12 := .box box30654_9_gram0

theorem box30654_9_checked : box30654_9.withAngles row30654Pattern row30654Orientation.signs row30654Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30654Pattern) (s := row30654Orientation.signs) (cuts := row30654Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box30654_9_gram0)
    box30654_9_start_eq box30654_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
