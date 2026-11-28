module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23071Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23071Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23071 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23071_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23071Pattern row23071Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box23071_5_start : Option (Grid 12) := box23071_5_startRows.map Grid.ofRows
private theorem box23071_5_start_eq : (some (angleStart row23071Pattern row23071Cuts (207112806300908, 207482242207841))) = box23071_5_start := by decide +kernel

private def box23071_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_5_start.bind (run row23071Orientation.signs 20 0xa2532153805150212130321073852153548121303210a5b785b7a587a0642153a062649021303210))).map Grid.toRows)
private def box23071_5_gram0_run0 : Option (Grid 12) := box23071_5_gram0_run0Rows.map Grid.ofRows
private theorem box23071_5_gram0_run0_eq : (box23071_5_start.bind (run row23071Orientation.signs 20 0xa2532153805150212130321073852153548121303210a5b785b7a587a0642153a062649021303210)) = box23071_5_gram0_run0 := by decide +kernel

private theorem box23071_5_gram0_run : box23071_5_start.bind (run row23071Orientation.signs 20 0xa2532153805150212130321073852153548121303210a5b785b7a587a0642153a062649021303210) = box23071_5_gram0_run0 :=
  box23071_5_gram0_run0_eq

private def box23071_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_5_gram0_run0 0 0 2 11 (97770937823863) false).map Grid.toRows)
private def box23071_5_gram0_left : Option (Grid 12) := box23071_5_gram0_leftRows.map Grid.ofRows
private theorem box23071_5_gram0_left_eq : splitChild? row23071Orientation.signs box23071_5_gram0_run0 0 0 2 11 (97770937823863) false = box23071_5_gram0_left := by decide +kernel

private def box23071_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_5_gram0_run0 0 0 2 11 (97770937823863) true).map Grid.toRows)
private def box23071_5_gram0_right : Option (Grid 12) := box23071_5_gram0_rightRows.map Grid.ofRows
private theorem box23071_5_gram0_right_eq : splitChild? row23071Orientation.signs box23071_5_gram0_run0 0 0 2 11 (97770937823863) true = box23071_5_gram0_right := by decide +kernel

private def box23071_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_5_gram0_left.bind (run row23071Orientation.signs 17 0x82a7a28782b7b28782baa2b782a7b28782baa2b782a7a273321073b8b37221303210))).map Grid.toRows)
private def box23071_5_gram1_run0 : Option (Grid 12) := box23071_5_gram1_run0Rows.map Grid.ofRows
private theorem box23071_5_gram1_run0_eq : (box23071_5_gram0_left.bind (run row23071Orientation.signs 17 0x82a7a28782b7b28782baa2b782a7b28782baa2b782a7a273321073b8b37221303210)) = box23071_5_gram1_run0 := by decide +kernel

private theorem box23071_5_gram1_run : box23071_5_gram0_left.bind (run row23071Orientation.signs 17 0x82a7a28782b7b28782baa2b782a7b28782baa2b782a7a273321073b8b37221303210) = box23071_5_gram1_run0 :=
  box23071_5_gram1_run0_eq

def box23071_5_gram1 : Tree 12 := .close 17 0x82a7a28782b7b28782baa2b782a7b28782baa2b782a7a273321073b8b37221303210
private theorem box23071_5_gram1_checked : box23071_5_gram1.checkToFrom row23071Orientation.signs (fun _ => false) box23071_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box23071_5_gram1_run (by decide +kernel)

private def box23071_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_5_gram0_right.bind (run row23071Orientation.signs 3 0xb05282b7a2b5))).map Grid.toRows)
private def box23071_5_gram2_run0 : Option (Grid 12) := box23071_5_gram2_run0Rows.map Grid.ofRows
private theorem box23071_5_gram2_run0_eq : (box23071_5_gram0_right.bind (run row23071Orientation.signs 3 0xb05282b7a2b5)) = box23071_5_gram2_run0 := by decide +kernel

private theorem box23071_5_gram2_run : box23071_5_gram0_right.bind (run row23071Orientation.signs 3 0xb05282b7a2b5) = box23071_5_gram2_run0 :=
  box23071_5_gram2_run0_eq

private def box23071_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_5_gram2_run0 0 0 0 7 (136707184566037) false).map Grid.toRows)
private def box23071_5_gram2_left : Option (Grid 12) := box23071_5_gram2_leftRows.map Grid.ofRows
private theorem box23071_5_gram2_left_eq : splitChild? row23071Orientation.signs box23071_5_gram2_run0 0 0 0 7 (136707184566037) false = box23071_5_gram2_left := by decide +kernel

private def box23071_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_5_gram2_run0 0 0 0 7 (136707184566037) true).map Grid.toRows)
private def box23071_5_gram2_right : Option (Grid 12) := box23071_5_gram2_rightRows.map Grid.ofRows
private theorem box23071_5_gram2_right_eq : splitChild? row23071Orientation.signs box23071_5_gram2_run0 0 0 0 7 (136707184566037) true = box23071_5_gram2_right := by decide +kernel

private def box23071_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_5_gram2_left.bind (run row23071Orientation.signs 6 0xb0a7a08770a3b072a0728072))).map Grid.toRows)
private def box23071_5_gram3_run0 : Option (Grid 12) := box23071_5_gram3_run0Rows.map Grid.ofRows
private theorem box23071_5_gram3_run0_eq : (box23071_5_gram2_left.bind (run row23071Orientation.signs 6 0xb0a7a08770a3b072a0728072)) = box23071_5_gram3_run0 := by decide +kernel

private theorem box23071_5_gram3_run : box23071_5_gram2_left.bind (run row23071Orientation.signs 6 0xb0a7a08770a3b072a0728072) = box23071_5_gram3_run0 :=
  box23071_5_gram3_run0_eq

def box23071_5_gram3 : Tree 12 := .close 6 0xb0a7a08770a3b072a0728072
private theorem box23071_5_gram3_checked : box23071_5_gram3.checkToFrom row23071Orientation.signs (fun _ => false) box23071_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box23071_5_gram3_run (by decide +kernel)

private theorem box23071_5_gram4_run : box23071_5_gram2_right.bind (run row23071Orientation.signs 0 0x0) = box23071_5_gram2_right :=
  run_from_zero row23071Orientation.signs 0 box23071_5_gram2_right

private def box23071_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_5_gram2_right 0 0 2 11 (134997703304837) false).map Grid.toRows)
private def box23071_5_gram4_left : Option (Grid 12) := box23071_5_gram4_leftRows.map Grid.ofRows
private theorem box23071_5_gram4_left_eq : splitChild? row23071Orientation.signs box23071_5_gram2_right 0 0 2 11 (134997703304837) false = box23071_5_gram4_left := by decide +kernel

private def box23071_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_5_gram2_right 0 0 2 11 (134997703304837) true).map Grid.toRows)
private def box23071_5_gram4_right : Option (Grid 12) := box23071_5_gram4_rightRows.map Grid.ofRows
private theorem box23071_5_gram4_right_eq : splitChild? row23071Orientation.signs box23071_5_gram2_right 0 0 2 11 (134997703304837) true = box23071_5_gram4_right := by decide +kernel

private def box23071_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_5_gram4_left.bind (run row23071Orientation.signs 8 0xb1a542a6a06464906052a2b565b2b052))).map Grid.toRows)
private def box23071_5_gram5_run0 : Option (Grid 12) := box23071_5_gram5_run0Rows.map Grid.ofRows
private theorem box23071_5_gram5_run0_eq : (box23071_5_gram4_left.bind (run row23071Orientation.signs 8 0xb1a542a6a06464906052a2b565b2b052)) = box23071_5_gram5_run0 := by decide +kernel

private theorem box23071_5_gram5_run : box23071_5_gram4_left.bind (run row23071Orientation.signs 8 0xb1a542a6a06464906052a2b565b2b052) = box23071_5_gram5_run0 :=
  box23071_5_gram5_run0_eq

private def box23071_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_5_gram5_run0 0 0 0 7 (172094713386939) false).map Grid.toRows)
private def box23071_5_gram5_left : Option (Grid 12) := box23071_5_gram5_leftRows.map Grid.ofRows
private theorem box23071_5_gram5_left_eq : splitChild? row23071Orientation.signs box23071_5_gram5_run0 0 0 0 7 (172094713386939) false = box23071_5_gram5_left := by decide +kernel

private def box23071_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_5_gram5_run0 0 0 0 7 (172094713386939) true).map Grid.toRows)
private def box23071_5_gram5_right : Option (Grid 12) := box23071_5_gram5_rightRows.map Grid.ofRows
private theorem box23071_5_gram5_right_eq : splitChild? row23071Orientation.signs box23071_5_gram5_run0 0 0 0 7 (172094713386939) true = box23071_5_gram5_right := by decide +kernel

private def box23071_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_5_gram5_left.bind (run row23071Orientation.signs 12 0xb2644281b4a064a0b490b960823080baa0b7b0a7a087b072))).map Grid.toRows)
private def box23071_5_gram6_run0 : Option (Grid 12) := box23071_5_gram6_run0Rows.map Grid.ofRows
private theorem box23071_5_gram6_run0_eq : (box23071_5_gram5_left.bind (run row23071Orientation.signs 12 0xb2644281b4a064a0b490b960823080baa0b7b0a7a087b072)) = box23071_5_gram6_run0 := by decide +kernel

private theorem box23071_5_gram6_run : box23071_5_gram5_left.bind (run row23071Orientation.signs 12 0xb2644281b4a064a0b490b960823080baa0b7b0a7a087b072) = box23071_5_gram6_run0 :=
  box23071_5_gram6_run0_eq

def box23071_5_gram6 : Tree 12 := .close 12 0xb2644281b4a064a0b490b960823080baa0b7b0a7a087b072
private theorem box23071_5_gram6_checked : box23071_5_gram6.checkToFrom row23071Orientation.signs (fun _ => false) box23071_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box23071_5_gram6_run (by decide +kernel)

private def box23071_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_5_gram5_right.bind (run row23071Orientation.signs 32 0x71bab175a16461b271bab175a16461b271bab175a16461b271bab175a16461b271bab175a16461b271bab175a16461b271bab175a16461b271bab175a16461b271bab17571bab4a5b175a1645462615242812130712061a4215332a0a130a087))).map Grid.toRows)
private def box23071_5_gram7_run0 : Option (Grid 12) := box23071_5_gram7_run0Rows.map Grid.ofRows
private theorem box23071_5_gram7_run0_eq : (box23071_5_gram5_right.bind (run row23071Orientation.signs 32 0x71bab175a16461b271bab175a16461b271bab175a16461b271bab175a16461b271bab175a16461b271bab175a16461b271bab175a16461b271bab175a16461b271bab17571bab4a5b175a1645462615242812130712061a4215332a0a130a087)) = box23071_5_gram7_run0 := by decide +kernel

private def box23071_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_5_gram7_run0.bind (run row23071Orientation.signs 16 0x71bab175a16461b271bab175a16461b271bab175a16461b271bab175a16461b2))).map Grid.toRows)
private def box23071_5_gram7_run32 : Option (Grid 12) := box23071_5_gram7_run32Rows.map Grid.ofRows
private theorem box23071_5_gram7_run32_eq : (box23071_5_gram7_run0.bind (run row23071Orientation.signs 16 0x71bab175a16461b271bab175a16461b271bab175a16461b271bab175a16461b2)) = box23071_5_gram7_run32 := by decide +kernel

private theorem box23071_5_gram7_run : box23071_5_gram5_right.bind (run row23071Orientation.signs 48 0x71bab175a16461b271bab175a16461b271bab175a16461b271bab175a16461b271bab175a16461b271bab175a16461b271bab175a16461b271bab175a16461b271bab17571bab4a5b175a1645462615242812130712061a4215332a0a130a087) = box23071_5_gram7_run32 :=
  run_from_eq row23071Orientation.signs 32 16 0x71bab175a16461b271bab175a16461b271bab175a16461b271bab175a16461b271bab175a16461b271bab175a16461b271bab175a16461b271bab175a16461b271bab17571bab4a5b175a1645462615242812130712061a4215332a0a130a087 box23071_5_gram7_run0_eq (box23071_5_gram7_run32_eq)

private def box23071_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_5_gram7_run32 0 0 2 11 (116384320564350) false).map Grid.toRows)
private def box23071_5_gram7_left : Option (Grid 12) := box23071_5_gram7_leftRows.map Grid.ofRows
private theorem box23071_5_gram7_left_eq : splitChild? row23071Orientation.signs box23071_5_gram7_run32 0 0 2 11 (116384320564350) false = box23071_5_gram7_left := by decide +kernel

private def box23071_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23071Orientation.signs box23071_5_gram7_run32 0 0 2 11 (116384320564350) true).map Grid.toRows)
private def box23071_5_gram7_right : Option (Grid 12) := box23071_5_gram7_rightRows.map Grid.ofRows
private theorem box23071_5_gram7_right_eq : splitChild? row23071Orientation.signs box23071_5_gram7_run32 0 0 2 11 (116384320564350) true = box23071_5_gram7_right := by decide +kernel

private def box23071_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_5_gram7_left.bind (run row23071Orientation.signs 25 0x42b642b5b475b462548142812130321074ba54ba81baa1b8b1a8a5b785b7b4a742a6a2b521b57485b175a16475b261b2b462))).map Grid.toRows)
private def box23071_5_gram8_run0 : Option (Grid 12) := box23071_5_gram8_run0Rows.map Grid.ofRows
private theorem box23071_5_gram8_run0_eq : (box23071_5_gram7_left.bind (run row23071Orientation.signs 25 0x42b642b5b475b462548142812130321074ba54ba81baa1b8b1a8a5b785b7b4a742a6a2b521b57485b175a16475b261b2b462)) = box23071_5_gram8_run0 := by decide +kernel

private theorem box23071_5_gram8_run : box23071_5_gram7_left.bind (run row23071Orientation.signs 25 0x42b642b5b475b462548142812130321074ba54ba81baa1b8b1a8a5b785b7b4a742a6a2b521b57485b175a16475b261b2b462) = box23071_5_gram8_run0 :=
  box23071_5_gram8_run0_eq

def box23071_5_gram8 : Tree 12 := .close 25 0x42b642b5b475b462548142812130321074ba54ba81baa1b8b1a8a5b785b7b4a742a6a2b521b57485b175a16475b261b2b462
private theorem box23071_5_gram8_checked : box23071_5_gram8.checkToFrom row23071Orientation.signs (fun _ => false) box23071_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box23071_5_gram8_run (by decide +kernel)

private def box23071_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_5_gram7_right.bind (run row23071Orientation.signs 14 0xb1a881b7a187b175a16461527532713273b871a8a16465b261b2b352))).map Grid.toRows)
private def box23071_5_gram9_run0 : Option (Grid 12) := box23071_5_gram9_run0Rows.map Grid.ofRows
private theorem box23071_5_gram9_run0_eq : (box23071_5_gram7_right.bind (run row23071Orientation.signs 14 0xb1a881b7a187b175a16461527532713273b871a8a16465b261b2b352)) = box23071_5_gram9_run0 := by decide +kernel

private theorem box23071_5_gram9_run : box23071_5_gram7_right.bind (run row23071Orientation.signs 14 0xb1a881b7a187b175a16461527532713273b871a8a16465b261b2b352) = box23071_5_gram9_run0 :=
  box23071_5_gram9_run0_eq

def box23071_5_gram9 : Tree 12 := .close 14 0xb1a881b7a187b175a16461527532713273b871a8a16465b261b2b352
private theorem box23071_5_gram9_checked : box23071_5_gram9.checkToFrom row23071Orientation.signs (fun _ => false) box23071_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box23071_5_gram9_run (by decide +kernel)

def box23071_5_gram7 : Tree 12 := .split 48 0x71bab175a16461b271bab175a16461b271bab175a16461b271bab175a16461b271bab175a16461b271bab175a16461b271bab175a16461b271bab175a16461b271bab17571bab4a5b175a1645462615242812130712061a4215332a0a130a087 2 11 (116384320564350) box23071_5_gram8 box23071_5_gram9
private theorem box23071_5_gram7_checked : box23071_5_gram7.checkToFrom row23071Orientation.signs (fun _ => false) box23071_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box23071_5_gram7_run box23071_5_gram7_left_eq box23071_5_gram7_right_eq box23071_5_gram8_checked box23071_5_gram9_checked

def box23071_5_gram5 : Tree 12 := .split 8 0xb1a542a6a06464906052a2b565b2b052 0 7 (172094713386939) box23071_5_gram6 box23071_5_gram7
private theorem box23071_5_gram5_checked : box23071_5_gram5.checkToFrom row23071Orientation.signs (fun _ => false) box23071_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box23071_5_gram5_run box23071_5_gram5_left_eq box23071_5_gram5_right_eq box23071_5_gram6_checked box23071_5_gram7_checked

private def box23071_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23071_5_gram4_right.bind (run row23071Orientation.signs 1 0xb072))).map Grid.toRows)
private def box23071_5_gram10_run0 : Option (Grid 12) := box23071_5_gram10_run0Rows.map Grid.ofRows
private theorem box23071_5_gram10_run0_eq : (box23071_5_gram4_right.bind (run row23071Orientation.signs 1 0xb072)) = box23071_5_gram10_run0 := by decide +kernel

private theorem box23071_5_gram10_run : box23071_5_gram4_right.bind (run row23071Orientation.signs 1 0xb072) = box23071_5_gram10_run0 :=
  box23071_5_gram10_run0_eq

def box23071_5_gram10 : Tree 12 := .close 1 0xb072
private theorem box23071_5_gram10_checked : box23071_5_gram10.checkToFrom row23071Orientation.signs (fun _ => false) box23071_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box23071_5_gram10_run (by decide +kernel)

def box23071_5_gram4 : Tree 12 := .split 0 0x0 2 11 (134997703304837) box23071_5_gram5 box23071_5_gram10
private theorem box23071_5_gram4_checked : box23071_5_gram4.checkToFrom row23071Orientation.signs (fun _ => false) box23071_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box23071_5_gram4_run box23071_5_gram4_left_eq box23071_5_gram4_right_eq box23071_5_gram5_checked box23071_5_gram10_checked

def box23071_5_gram2 : Tree 12 := .split 3 0xb05282b7a2b5 0 7 (136707184566037) box23071_5_gram3 box23071_5_gram4
private theorem box23071_5_gram2_checked : box23071_5_gram2.checkToFrom row23071Orientation.signs (fun _ => false) box23071_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box23071_5_gram2_run box23071_5_gram2_left_eq box23071_5_gram2_right_eq box23071_5_gram3_checked box23071_5_gram4_checked

def box23071_5_gram0 : Tree 12 := .split 20 0xa2532153805150212130321073852153548121303210a5b785b7a587a0642153a062649021303210 2 11 (97770937823863) box23071_5_gram1 box23071_5_gram2
private theorem box23071_5_gram0_checked : box23071_5_gram0.checkToFrom row23071Orientation.signs (fun _ => false) box23071_5_start = true :=
  Tree.checkToFrom_split_eq box23071_5_gram0_run box23071_5_gram0_left_eq box23071_5_gram0_right_eq box23071_5_gram1_checked box23071_5_gram2_checked

def box23071_5 : CoherenceTree 12 := .box box23071_5_gram0

theorem box23071_5_checked : box23071_5.withAngles row23071Pattern row23071Orientation.signs row23071Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23071Pattern) (s := row23071Orientation.signs) (cuts := row23071Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box23071_5_gram0)
    box23071_5_start_eq box23071_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
