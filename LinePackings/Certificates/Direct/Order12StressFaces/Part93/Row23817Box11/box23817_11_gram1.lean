module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box11.Bounds

/-! # Gram checks for row 23817 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23817_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram0_left.bind (run row23817Orientation.signs 5 0x70323210213032102160))).map Grid.toRows)
private def box23817_11_gram1_run0 : Option (Grid 12) := box23817_11_gram1_run0Rows.map Grid.ofRows
private theorem box23817_11_gram1_run0_eq : (box23817_11_gram0_left.bind (run row23817Orientation.signs 5 0x70323210213032102160)) = box23817_11_gram1_run0 := by decide +kernel

private theorem box23817_11_gram1_run : box23817_11_gram0_left.bind (run row23817Orientation.signs 5 0x70323210213032102160) = box23817_11_gram1_run0 :=
  box23817_11_gram1_run0_eq

private def box23817_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram1_run0 0 0 0 7 (98582338360768) false).map Grid.toRows)
private def box23817_11_gram1_left : Option (Grid 12) := box23817_11_gram1_leftRows.map Grid.ofRows
private theorem box23817_11_gram1_left_eq : splitChild? row23817Orientation.signs box23817_11_gram1_run0 0 0 0 7 (98582338360768) false = box23817_11_gram1_left := by decide +kernel

private def box23817_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram1_run0 0 0 0 7 (98582338360768) true).map Grid.toRows)
private def box23817_11_gram1_right : Option (Grid 12) := box23817_11_gram1_rightRows.map Grid.ofRows
private theorem box23817_11_gram1_right_eq : splitChild? row23817Orientation.signs box23817_11_gram1_run0 0 0 0 7 (98582338360768) true = box23817_11_gram1_right := by decide +kernel

private def box23817_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320))).map Grid.toRows)
private def box23817_11_gram2_run0 : Option (Grid 12) := box23817_11_gram2_run0Rows.map Grid.ofRows
private theorem box23817_11_gram2_run0_eq : (box23817_11_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320)) = box23817_11_gram2_run0 := by decide +kernel

private theorem box23817_11_gram2_run : box23817_11_gram1_left.bind (run row23817Orientation.signs 4 0x7531537071307320) = box23817_11_gram2_run0 :=
  box23817_11_gram2_run0_eq

def box23817_11_gram2 : Tree 12 := .close 4 0x7531537071307320
private theorem box23817_11_gram2_checked : box23817_11_gram2.checkToFrom row23817Orientation.signs (fun _ => false) box23817_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box23817_11_gram2_run (by decide +kernel)

private def box23817_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram1_right.bind (run row23817Orientation.signs 3 0x213032102130))).map Grid.toRows)
private def box23817_11_gram3_run0 : Option (Grid 12) := box23817_11_gram3_run0Rows.map Grid.ofRows
private theorem box23817_11_gram3_run0_eq : (box23817_11_gram1_right.bind (run row23817Orientation.signs 3 0x213032102130)) = box23817_11_gram3_run0 := by decide +kernel

private theorem box23817_11_gram3_run : box23817_11_gram1_right.bind (run row23817Orientation.signs 3 0x213032102130) = box23817_11_gram3_run0 :=
  box23817_11_gram3_run0_eq

private def box23817_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram3_run0 0 0 1 2 (86271913251365) false).map Grid.toRows)
private def box23817_11_gram3_left : Option (Grid 12) := box23817_11_gram3_leftRows.map Grid.ofRows
private theorem box23817_11_gram3_left_eq : splitChild? row23817Orientation.signs box23817_11_gram3_run0 0 0 1 2 (86271913251365) false = box23817_11_gram3_left := by decide +kernel

private def box23817_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram3_run0 0 0 1 2 (86271913251365) true).map Grid.toRows)
private def box23817_11_gram3_right : Option (Grid 12) := box23817_11_gram3_rightRows.map Grid.ofRows
private theorem box23817_11_gram3_right_eq : splitChild? row23817Orientation.signs box23817_11_gram3_run0 0 0 1 2 (86271913251365) true = box23817_11_gram3_right := by decide +kernel

private def box23817_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram3_left.bind (run row23817Orientation.signs 4 0x3210216060525021))).map Grid.toRows)
private def box23817_11_gram4_run0 : Option (Grid 12) := box23817_11_gram4_run0Rows.map Grid.ofRows
private theorem box23817_11_gram4_run0_eq : (box23817_11_gram3_left.bind (run row23817Orientation.signs 4 0x3210216060525021)) = box23817_11_gram4_run0 := by decide +kernel

private theorem box23817_11_gram4_run : box23817_11_gram3_left.bind (run row23817Orientation.signs 4 0x3210216060525021) = box23817_11_gram4_run0 :=
  box23817_11_gram4_run0_eq

private def box23817_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram4_run0 0 0 0 7 (116855431523682) false).map Grid.toRows)
private def box23817_11_gram4_left : Option (Grid 12) := box23817_11_gram4_leftRows.map Grid.ofRows
private theorem box23817_11_gram4_left_eq : splitChild? row23817Orientation.signs box23817_11_gram4_run0 0 0 0 7 (116855431523682) false = box23817_11_gram4_left := by decide +kernel

private def box23817_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram4_run0 0 0 0 7 (116855431523682) true).map Grid.toRows)
private def box23817_11_gram4_right : Option (Grid 12) := box23817_11_gram4_rightRows.map Grid.ofRows
private theorem box23817_11_gram4_right_eq : splitChild? row23817Orientation.signs box23817_11_gram4_run0 0 0 0 7 (116855431523682) true = box23817_11_gram4_right := by decide +kernel

private def box23817_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram4_left.bind (run row23817Orientation.signs 4 0x7531537071307320))).map Grid.toRows)
private def box23817_11_gram5_run0 : Option (Grid 12) := box23817_11_gram5_run0Rows.map Grid.ofRows
private theorem box23817_11_gram5_run0_eq : (box23817_11_gram4_left.bind (run row23817Orientation.signs 4 0x7531537071307320)) = box23817_11_gram5_run0 := by decide +kernel

private theorem box23817_11_gram5_run : box23817_11_gram4_left.bind (run row23817Orientation.signs 4 0x7531537071307320) = box23817_11_gram5_run0 :=
  box23817_11_gram5_run0_eq

def box23817_11_gram5 : Tree 12 := .close 4 0x7531537071307320
private theorem box23817_11_gram5_checked : box23817_11_gram5.checkToFrom row23817Orientation.signs (fun _ => false) box23817_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box23817_11_gram5_run (by decide +kernel)

private theorem box23817_11_gram6_run : box23817_11_gram4_right.bind (run row23817Orientation.signs 0 0x0) = box23817_11_gram4_right :=
  run_from_zero row23817Orientation.signs 0 box23817_11_gram4_right

private def box23817_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram4_right 0 0 1 2 (73166056354966) false).map Grid.toRows)
private def box23817_11_gram6_left : Option (Grid 12) := box23817_11_gram6_leftRows.map Grid.ofRows
private theorem box23817_11_gram6_left_eq : splitChild? row23817Orientation.signs box23817_11_gram4_right 0 0 1 2 (73166056354966) false = box23817_11_gram6_left := by decide +kernel

private def box23817_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_11_gram4_right 0 0 1 2 (73166056354966) true).map Grid.toRows)
private def box23817_11_gram6_right : Option (Grid 12) := box23817_11_gram6_rightRows.map Grid.ofRows
private theorem box23817_11_gram6_right_eq : splitChild? row23817Orientation.signs box23817_11_gram4_right 0 0 1 2 (73166056354966) true = box23817_11_gram6_right := by decide +kernel

private def box23817_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram6_left.bind (run row23817Orientation.signs 32 0x60a7a697a096a07697539562605276327532a671a6419231903176215021716021607620732063105310a17691639153635260527632713270323251a64176216321532150219160732071206120))).map Grid.toRows)
private def box23817_11_gram7_run0 : Option (Grid 12) := box23817_11_gram7_run0Rows.map Grid.ofRows
private theorem box23817_11_gram7_run0_eq : (box23817_11_gram6_left.bind (run row23817Orientation.signs 32 0x60a7a697a096a07697539562605276327532a671a6419231903176215021716021607620732063105310a17691639153635260527632713270323251a64176216321532150219160732071206120)) = box23817_11_gram7_run0 := by decide +kernel

private def box23817_11_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram7_run0.bind (run row23817Orientation.signs 7 0x60a7a697a096a076975395626052))).map Grid.toRows)
private def box23817_11_gram7_run32 : Option (Grid 12) := box23817_11_gram7_run32Rows.map Grid.ofRows
private theorem box23817_11_gram7_run32_eq : (box23817_11_gram7_run0.bind (run row23817Orientation.signs 7 0x60a7a697a096a076975395626052)) = box23817_11_gram7_run32 := by decide +kernel

private theorem box23817_11_gram7_run : box23817_11_gram6_left.bind (run row23817Orientation.signs 39 0x60a7a697a096a07697539562605276327532a671a6419231903176215021716021607620732063105310a17691639153635260527632713270323251a64176216321532150219160732071206120) = box23817_11_gram7_run32 :=
  run_from_eq row23817Orientation.signs 32 7 0x60a7a697a096a07697539562605276327532a671a6419231903176215021716021607620732063105310a17691639153635260527632713270323251a64176216321532150219160732071206120 box23817_11_gram7_run0_eq (box23817_11_gram7_run32_eq)

def box23817_11_gram7 : Tree 12 := .close 39 0x60a7a697a096a07697539562605276327532a671a6419231903176215021716021607620732063105310a17691639153635260527632713270323251a64176216321532150219160732071206120
private theorem box23817_11_gram7_checked : box23817_11_gram7.checkToFrom row23817Orientation.signs (fun _ => false) box23817_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box23817_11_gram7_run (by decide +kernel)

private def box23817_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram6_right.bind (run row23817Orientation.signs 32 0xa076a04376a143a0a690a396a096a176a076a690a076a693a372a0724321a296a6714261425192317621916076209153635261526052713253215021732071203210))).map Grid.toRows)
private def box23817_11_gram8_run0 : Option (Grid 12) := box23817_11_gram8_run0Rows.map Grid.ofRows
private theorem box23817_11_gram8_run0_eq : (box23817_11_gram6_right.bind (run row23817Orientation.signs 32 0xa076a04376a143a0a690a396a096a176a076a690a076a693a372a0724321a296a6714261425192317621916076209153635261526052713253215021732071203210)) = box23817_11_gram8_run0 := by decide +kernel

private def box23817_11_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram8_run0.bind (run row23817Orientation.signs 1 0xa076))).map Grid.toRows)
private def box23817_11_gram8_run32 : Option (Grid 12) := box23817_11_gram8_run32Rows.map Grid.ofRows
private theorem box23817_11_gram8_run32_eq : (box23817_11_gram8_run0.bind (run row23817Orientation.signs 1 0xa076)) = box23817_11_gram8_run32 := by decide +kernel

private theorem box23817_11_gram8_run : box23817_11_gram6_right.bind (run row23817Orientation.signs 33 0xa076a04376a143a0a690a396a096a176a076a690a076a693a372a0724321a296a6714261425192317621916076209153635261526052713253215021732071203210) = box23817_11_gram8_run32 :=
  run_from_eq row23817Orientation.signs 32 1 0xa076a04376a143a0a690a396a096a176a076a690a076a693a372a0724321a296a6714261425192317621916076209153635261526052713253215021732071203210 box23817_11_gram8_run0_eq (box23817_11_gram8_run32_eq)

def box23817_11_gram8 : Tree 12 := .close 33 0xa076a04376a143a0a690a396a096a176a076a690a076a693a372a0724321a296a6714261425192317621916076209153635261526052713253215021732071203210
private theorem box23817_11_gram8_checked : box23817_11_gram8.checkToFrom row23817Orientation.signs (fun _ => false) box23817_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box23817_11_gram8_run (by decide +kernel)

def box23817_11_gram6 : Tree 12 := .split 0 0x0 1 2 (73166056354966) box23817_11_gram7 box23817_11_gram8
private theorem box23817_11_gram6_checked : box23817_11_gram6.checkToFrom row23817Orientation.signs (fun _ => false) box23817_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box23817_11_gram6_run box23817_11_gram6_left_eq box23817_11_gram6_right_eq box23817_11_gram7_checked box23817_11_gram8_checked

def box23817_11_gram4 : Tree 12 := .split 4 0x3210216060525021 0 7 (116855431523682) box23817_11_gram5 box23817_11_gram6
private theorem box23817_11_gram4_checked : box23817_11_gram4.checkToFrom row23817Orientation.signs (fun _ => false) box23817_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box23817_11_gram4_run box23817_11_gram4_left_eq box23817_11_gram4_right_eq box23817_11_gram5_checked box23817_11_gram6_checked

private def box23817_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_11_gram3_right.bind (run row23817Orientation.signs 12 0x731071327031732171302130732032107132703221303210))).map Grid.toRows)
private def box23817_11_gram9_run0 : Option (Grid 12) := box23817_11_gram9_run0Rows.map Grid.ofRows
private theorem box23817_11_gram9_run0_eq : (box23817_11_gram3_right.bind (run row23817Orientation.signs 12 0x731071327031732171302130732032107132703221303210)) = box23817_11_gram9_run0 := by decide +kernel

private theorem box23817_11_gram9_run : box23817_11_gram3_right.bind (run row23817Orientation.signs 12 0x731071327031732171302130732032107132703221303210) = box23817_11_gram9_run0 :=
  box23817_11_gram9_run0_eq

def box23817_11_gram9 : Tree 12 := .close 12 0x731071327031732171302130732032107132703221303210
private theorem box23817_11_gram9_checked : box23817_11_gram9.checkToFrom row23817Orientation.signs (fun _ => false) box23817_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box23817_11_gram9_run (by decide +kernel)

def box23817_11_gram3 : Tree 12 := .split 3 0x213032102130 1 2 (86271913251365) box23817_11_gram4 box23817_11_gram9
private theorem box23817_11_gram3_checked : box23817_11_gram3.checkToFrom row23817Orientation.signs (fun _ => false) box23817_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box23817_11_gram3_run box23817_11_gram3_left_eq box23817_11_gram3_right_eq box23817_11_gram4_checked box23817_11_gram9_checked

def box23817_11_gram1 : Tree 12 := .split 5 0x70323210213032102160 0 7 (98582338360768) box23817_11_gram2 box23817_11_gram3
theorem box23817_11_gram1_checked : box23817_11_gram1.checkToFrom row23817Orientation.signs (fun _ => false) box23817_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box23817_11_gram1_run box23817_11_gram1_left_eq box23817_11_gram1_right_eq box23817_11_gram2_checked box23817_11_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
