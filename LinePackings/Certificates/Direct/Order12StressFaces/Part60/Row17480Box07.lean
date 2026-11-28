module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17480Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17480Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17480 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17480_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17480Pattern row17480Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box17480_7_start : Option (Grid 12) := box17480_7_startRows.map Grid.ofRows
private theorem box17480_7_start_eq : (some (angleStart row17480Pattern row17480Cuts (208959985835573, 209329421742506))) = box17480_7_start := by decide +kernel

private def box17480_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_7_start.bind (run row17480Orientation.signs 7 0x438184b5b574b5a7427571b44253))).map Grid.toRows)
private def box17480_7_gram0_run0 : Option (Grid 12) := box17480_7_gram0_run0Rows.map Grid.ofRows
private theorem box17480_7_gram0_run0_eq : (box17480_7_start.bind (run row17480Orientation.signs 7 0x438184b5b574b5a7427571b44253)) = box17480_7_gram0_run0 := by decide +kernel

private theorem box17480_7_gram0_run : box17480_7_start.bind (run row17480Orientation.signs 7 0x438184b5b574b5a7427571b44253) = box17480_7_gram0_run0 :=
  box17480_7_gram0_run0_eq

private def box17480_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_7_gram0_run0 0 0 2 4 (106803952245907) false).map Grid.toRows)
private def box17480_7_gram0_left : Option (Grid 12) := box17480_7_gram0_leftRows.map Grid.ofRows
private theorem box17480_7_gram0_left_eq : splitChild? row17480Orientation.signs box17480_7_gram0_run0 0 0 2 4 (106803952245907) false = box17480_7_gram0_left := by decide +kernel

private def box17480_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_7_gram0_run0 0 0 2 4 (106803952245907) true).map Grid.toRows)
private def box17480_7_gram0_right : Option (Grid 12) := box17480_7_gram0_rightRows.map Grid.ofRows
private theorem box17480_7_gram0_right_eq : splitChild? row17480Orientation.signs box17480_7_gram0_run0 0 0 2 4 (106803952245907) true = box17480_7_gram0_right := by decide +kernel

private def box17480_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_7_gram0_left.bind (run row17480Orientation.signs 1 0x4031))).map Grid.toRows)
private def box17480_7_gram1_run0 : Option (Grid 12) := box17480_7_gram1_run0Rows.map Grid.ofRows
private theorem box17480_7_gram1_run0_eq : (box17480_7_gram0_left.bind (run row17480Orientation.signs 1 0x4031)) = box17480_7_gram1_run0 := by decide +kernel

private theorem box17480_7_gram1_run : box17480_7_gram0_left.bind (run row17480Orientation.signs 1 0x4031) = box17480_7_gram1_run0 :=
  box17480_7_gram1_run0_eq

private def box17480_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_7_gram1_run0 0 0 2 4 (76818071499441) false).map Grid.toRows)
private def box17480_7_gram1_left : Option (Grid 12) := box17480_7_gram1_leftRows.map Grid.ofRows
private theorem box17480_7_gram1_left_eq : splitChild? row17480Orientation.signs box17480_7_gram1_run0 0 0 2 4 (76818071499441) false = box17480_7_gram1_left := by decide +kernel

private def box17480_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_7_gram1_run0 0 0 2 4 (76818071499441) true).map Grid.toRows)
private def box17480_7_gram1_right : Option (Grid 12) := box17480_7_gram1_rightRows.map Grid.ofRows
private theorem box17480_7_gram1_right_eq : splitChild? row17480Orientation.signs box17480_7_gram1_run0 0 0 2 4 (76818071499441) true = box17480_7_gram1_right := by decide +kernel

private def box17480_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_7_gram1_left.bind (run row17480Orientation.signs 6 0xa74242baa2b7a2b4b274b254))).map Grid.toRows)
private def box17480_7_gram2_run0 : Option (Grid 12) := box17480_7_gram2_run0Rows.map Grid.ofRows
private theorem box17480_7_gram2_run0_eq : (box17480_7_gram1_left.bind (run row17480Orientation.signs 6 0xa74242baa2b7a2b4b274b254)) = box17480_7_gram2_run0 := by decide +kernel

private theorem box17480_7_gram2_run : box17480_7_gram1_left.bind (run row17480Orientation.signs 6 0xa74242baa2b7a2b4b274b254) = box17480_7_gram2_run0 :=
  box17480_7_gram2_run0_eq

def box17480_7_gram2 : Tree 12 := .close 6 0xa74242baa2b7a2b4b274b254
private theorem box17480_7_gram2_checked : box17480_7_gram2.checkToFrom row17480Orientation.signs (fun _ => false) box17480_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box17480_7_gram2_run (by decide +kernel)

private def box17480_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_7_gram1_right.bind (run row17480Orientation.signs 32 0xa690a62060a9a2b7b2a7a096a685a8b2a072604240314321213021b9a2b7b2a792b6a5b4a27432404310a2b78265a2b4b274b2544031431086b5b57440727562407676b4b67470647642b685b5747652645286427542))).map Grid.toRows)
private def box17480_7_gram3_run0 : Option (Grid 12) := box17480_7_gram3_run0Rows.map Grid.ofRows
private theorem box17480_7_gram3_run0_eq : (box17480_7_gram1_right.bind (run row17480Orientation.signs 32 0xa690a62060a9a2b7b2a7a096a685a8b2a072604240314321213021b9a2b7b2a792b6a5b4a27432404310a2b78265a2b4b274b2544031431086b5b57440727562407676b4b67470647642b685b5747652645286427542)) = box17480_7_gram3_run0 := by decide +kernel

private def box17480_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_7_gram3_run0.bind (run row17480Orientation.signs 11 0xa690a62060a9a2b7b2a7a096a685a8b2a07260424031))).map Grid.toRows)
private def box17480_7_gram3_run32 : Option (Grid 12) := box17480_7_gram3_run32Rows.map Grid.ofRows
private theorem box17480_7_gram3_run32_eq : (box17480_7_gram3_run0.bind (run row17480Orientation.signs 11 0xa690a62060a9a2b7b2a7a096a685a8b2a07260424031)) = box17480_7_gram3_run32 := by decide +kernel

private theorem box17480_7_gram3_run : box17480_7_gram1_right.bind (run row17480Orientation.signs 43 0xa690a62060a9a2b7b2a7a096a685a8b2a072604240314321213021b9a2b7b2a792b6a5b4a27432404310a2b78265a2b4b274b2544031431086b5b57440727562407676b4b67470647642b685b5747652645286427542) = box17480_7_gram3_run32 :=
  run_from_eq row17480Orientation.signs 32 11 0xa690a62060a9a2b7b2a7a096a685a8b2a072604240314321213021b9a2b7b2a792b6a5b4a27432404310a2b78265a2b4b274b2544031431086b5b57440727562407676b4b67470647642b685b5747652645286427542 box17480_7_gram3_run0_eq (box17480_7_gram3_run32_eq)

def box17480_7_gram3 : Tree 12 := .close 43 0xa690a62060a9a2b7b2a7a096a685a8b2a072604240314321213021b9a2b7b2a792b6a5b4a27432404310a2b78265a2b4b274b2544031431086b5b57440727562407676b4b67470647642b685b5747652645286427542
private theorem box17480_7_gram3_checked : box17480_7_gram3.checkToFrom row17480Orientation.signs (fun _ => false) box17480_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box17480_7_gram3_run (by decide +kernel)

def box17480_7_gram1 : Tree 12 := .split 1 0x4031 2 4 (76818071499441) box17480_7_gram2 box17480_7_gram3
private theorem box17480_7_gram1_checked : box17480_7_gram1.checkToFrom row17480Orientation.signs (fun _ => false) box17480_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box17480_7_gram1_run box17480_7_gram1_left_eq box17480_7_gram1_right_eq box17480_7_gram2_checked box17480_7_gram3_checked

private def box17480_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_7_gram0_right.bind (run row17480Orientation.signs 17 0xa1b261522130324121304320517471423241403121304320321021b4a274b2544031))).map Grid.toRows)
private def box17480_7_gram4_run0 : Option (Grid 12) := box17480_7_gram4_run0Rows.map Grid.ofRows
private theorem box17480_7_gram4_run0_eq : (box17480_7_gram0_right.bind (run row17480Orientation.signs 17 0xa1b261522130324121304320517471423241403121304320321021b4a274b2544031)) = box17480_7_gram4_run0 := by decide +kernel

private theorem box17480_7_gram4_run : box17480_7_gram0_right.bind (run row17480Orientation.signs 17 0xa1b261522130324121304320517471423241403121304320321021b4a274b2544031) = box17480_7_gram4_run0 :=
  box17480_7_gram4_run0_eq

private def box17480_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_7_gram4_run0 0 0 2 4 (136789832992372) false).map Grid.toRows)
private def box17480_7_gram4_left : Option (Grid 12) := box17480_7_gram4_leftRows.map Grid.ofRows
private theorem box17480_7_gram4_left_eq : splitChild? row17480Orientation.signs box17480_7_gram4_run0 0 0 2 4 (136789832992372) false = box17480_7_gram4_left := by decide +kernel

private def box17480_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_7_gram4_run0 0 0 2 4 (136789832992372) true).map Grid.toRows)
private def box17480_7_gram4_right : Option (Grid 12) := box17480_7_gram4_rightRows.map Grid.ofRows
private theorem box17480_7_gram4_right_eq : splitChild? row17480Orientation.signs box17480_7_gram4_run0 0 0 2 4 (136789832992372) true = box17480_7_gram4_right := by decide +kernel

private def box17480_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_7_gram4_left.bind (run row17480Orientation.signs 32 0x50424031402121304320a1747142324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140314320a041403140212130432095b46452324140319460))).map Grid.toRows)
private def box17480_7_gram5_run0 : Option (Grid 12) := box17480_7_gram5_run0Rows.map Grid.ofRows
private theorem box17480_7_gram5_run0_eq : (box17480_7_gram4_left.bind (run row17480Orientation.signs 32 0x50424031402121304320a1747142324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140314320a041403140212130432095b46452324140319460)) = box17480_7_gram5_run0 := by decide +kernel

private def box17480_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_7_gram5_run0.bind (run row17480Orientation.signs 12 0x50424031402121304320a174714232414031213043203241))).map Grid.toRows)
private def box17480_7_gram5_run32 : Option (Grid 12) := box17480_7_gram5_run32Rows.map Grid.ofRows
private theorem box17480_7_gram5_run32_eq : (box17480_7_gram5_run0.bind (run row17480Orientation.signs 12 0x50424031402121304320a174714232414031213043203241)) = box17480_7_gram5_run32 := by decide +kernel

private theorem box17480_7_gram5_run : box17480_7_gram4_left.bind (run row17480Orientation.signs 44 0x50424031402121304320a1747142324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140314320a041403140212130432095b46452324140319460) = box17480_7_gram5_run32 :=
  run_from_eq row17480Orientation.signs 32 12 0x50424031402121304320a1747142324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140314320a041403140212130432095b46452324140319460 box17480_7_gram5_run0_eq (box17480_7_gram5_run32_eq)

private def box17480_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_7_gram5_run32 0 0 2 4 (121796892619139) false).map Grid.toRows)
private def box17480_7_gram5_left : Option (Grid 12) := box17480_7_gram5_leftRows.map Grid.ofRows
private theorem box17480_7_gram5_left_eq : splitChild? row17480Orientation.signs box17480_7_gram5_run32 0 0 2 4 (121796892619139) false = box17480_7_gram5_left := by decide +kernel

private def box17480_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17480Orientation.signs box17480_7_gram5_run32 0 0 2 4 (121796892619139) true).map Grid.toRows)
private def box17480_7_gram5_right : Option (Grid 12) := box17480_7_gram5_rightRows.map Grid.ofRows
private theorem box17480_7_gram5_right_eq : splitChild? row17480Orientation.signs box17480_7_gram5_run32 0 0 2 4 (121796892619139) true = box17480_7_gram5_right := by decide +kernel

private def box17480_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_7_gram5_left.bind (run row17480Orientation.signs 32 0x926595a2956292312130321092a6a275a6b4a5b4b674b57421647562b6427642a69061b961a9a095a075a6b4a5b4b1a491a4b674b574a2747064b654765264527642754260425042a0314031956094604320))).map Grid.toRows)
private def box17480_7_gram6_run0 : Option (Grid 12) := box17480_7_gram6_run0Rows.map Grid.ofRows
private theorem box17480_7_gram6_run0_eq : (box17480_7_gram5_left.bind (run row17480Orientation.signs 32 0x926595a2956292312130321092a6a275a6b4a5b4b674b57421647562b6427642a69061b961a9a095a075a6b4a5b4b1a491a4b674b574a2747064b654765264527642754260425042a0314031956094604320)) = box17480_7_gram6_run0 := by decide +kernel

private def box17480_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_7_gram6_run0.bind (run row17480Orientation.signs 9 0x926595a2956292312130321092a6a275a6b4))).map Grid.toRows)
private def box17480_7_gram6_run32 : Option (Grid 12) := box17480_7_gram6_run32Rows.map Grid.ofRows
private theorem box17480_7_gram6_run32_eq : (box17480_7_gram6_run0.bind (run row17480Orientation.signs 9 0x926595a2956292312130321092a6a275a6b4)) = box17480_7_gram6_run32 := by decide +kernel

private theorem box17480_7_gram6_run : box17480_7_gram5_left.bind (run row17480Orientation.signs 41 0x926595a2956292312130321092a6a275a6b4a5b4b674b57421647562b6427642a69061b961a9a095a075a6b4a5b4b1a491a4b674b574a2747064b654765264527642754260425042a0314031956094604320) = box17480_7_gram6_run32 :=
  run_from_eq row17480Orientation.signs 32 9 0x926595a2956292312130321092a6a275a6b4a5b4b674b57421647562b6427642a69061b961a9a095a075a6b4a5b4b1a491a4b674b574a2747064b654765264527642754260425042a0314031956094604320 box17480_7_gram6_run0_eq (box17480_7_gram6_run32_eq)

def box17480_7_gram6 : Tree 12 := .close 41 0x926595a2956292312130321092a6a275a6b4a5b4b674b57421647562b6427642a69061b961a9a095a075a6b4a5b4b1a491a4b674b574a2747064b654765264527642754260425042a0314031956094604320
private theorem box17480_7_gram6_checked : box17480_7_gram6.checkToFrom row17480Orientation.signs (fun _ => false) box17480_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box17480_7_gram6_run (by decide +kernel)

private def box17480_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_7_gram5_right.bind (run row17480Orientation.signs 11 0x42612130321061b991b6b6742174b654645276426142))).map Grid.toRows)
private def box17480_7_gram7_run0 : Option (Grid 12) := box17480_7_gram7_run0Rows.map Grid.ofRows
private theorem box17480_7_gram7_run0_eq : (box17480_7_gram5_right.bind (run row17480Orientation.signs 11 0x42612130321061b991b6b6742174b654645276426142)) = box17480_7_gram7_run0 := by decide +kernel

private theorem box17480_7_gram7_run : box17480_7_gram5_right.bind (run row17480Orientation.signs 11 0x42612130321061b991b6b6742174b654645276426142) = box17480_7_gram7_run0 :=
  box17480_7_gram7_run0_eq

def box17480_7_gram7 : Tree 12 := .close 11 0x42612130321061b991b6b6742174b654645276426142
private theorem box17480_7_gram7_checked : box17480_7_gram7.checkToFrom row17480Orientation.signs (fun _ => false) box17480_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box17480_7_gram7_run (by decide +kernel)

def box17480_7_gram5 : Tree 12 := .split 44 0x50424031402121304320a1747142324140312130432032414031213043203241403121304320324140312130432032414031213043203241403121304320324140314320a041403140212130432095b46452324140319460 2 4 (121796892619139) box17480_7_gram6 box17480_7_gram7
private theorem box17480_7_gram5_checked : box17480_7_gram5.checkToFrom row17480Orientation.signs (fun _ => false) box17480_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box17480_7_gram5_run box17480_7_gram5_left_eq box17480_7_gram5_right_eq box17480_7_gram6_checked box17480_7_gram7_checked

private def box17480_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17480_7_gram4_right.bind (run row17480Orientation.signs 1 0x7042))).map Grid.toRows)
private def box17480_7_gram8_run0 : Option (Grid 12) := box17480_7_gram8_run0Rows.map Grid.ofRows
private theorem box17480_7_gram8_run0_eq : (box17480_7_gram4_right.bind (run row17480Orientation.signs 1 0x7042)) = box17480_7_gram8_run0 := by decide +kernel

private theorem box17480_7_gram8_run : box17480_7_gram4_right.bind (run row17480Orientation.signs 1 0x7042) = box17480_7_gram8_run0 :=
  box17480_7_gram8_run0_eq

def box17480_7_gram8 : Tree 12 := .close 1 0x7042
private theorem box17480_7_gram8_checked : box17480_7_gram8.checkToFrom row17480Orientation.signs (fun _ => false) box17480_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box17480_7_gram8_run (by decide +kernel)

def box17480_7_gram4 : Tree 12 := .split 17 0xa1b261522130324121304320517471423241403121304320321021b4a274b2544031 2 4 (136789832992372) box17480_7_gram5 box17480_7_gram8
private theorem box17480_7_gram4_checked : box17480_7_gram4.checkToFrom row17480Orientation.signs (fun _ => false) box17480_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box17480_7_gram4_run box17480_7_gram4_left_eq box17480_7_gram4_right_eq box17480_7_gram5_checked box17480_7_gram8_checked

def box17480_7_gram0 : Tree 12 := .split 7 0x438184b5b574b5a7427571b44253 2 4 (106803952245907) box17480_7_gram1 box17480_7_gram4
private theorem box17480_7_gram0_checked : box17480_7_gram0.checkToFrom row17480Orientation.signs (fun _ => false) box17480_7_start = true :=
  Tree.checkToFrom_split_eq box17480_7_gram0_run box17480_7_gram0_left_eq box17480_7_gram0_right_eq box17480_7_gram1_checked box17480_7_gram4_checked

def box17480_7 : CoherenceTree 12 := .box box17480_7_gram0

theorem box17480_7_checked : box17480_7.withAngles row17480Pattern row17480Orientation.signs row17480Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17480Pattern) (s := row17480Orientation.signs) (cuts := row17480Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box17480_7_gram0)
    box17480_7_start_eq box17480_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
