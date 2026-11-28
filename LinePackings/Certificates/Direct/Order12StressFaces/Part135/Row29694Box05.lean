module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29694Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29694Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29694 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29694_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29694Pattern row29694Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box29694_5_start : Option (Grid 12) := box29694_5_startRows.map Grid.ofRows
private theorem box29694_5_start_eq : (some (angleStart row29694Pattern row29694Cuts (207851678114774, 208221114021707))) = box29694_5_start := by decide +kernel

private def box29694_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_5_start.bind (run row29694Orientation.signs 11 0x2130321061b5b1952130321042a750a7a47021303210))).map Grid.toRows)
private def box29694_5_gram0_run0 : Option (Grid 12) := box29694_5_gram0_run0Rows.map Grid.ofRows
private theorem box29694_5_gram0_run0_eq : (box29694_5_start.bind (run row29694Orientation.signs 11 0x2130321061b5b1952130321042a750a7a47021303210)) = box29694_5_gram0_run0 := by decide +kernel

private theorem box29694_5_gram0_run : box29694_5_start.bind (run row29694Orientation.signs 11 0x2130321061b5b1952130321042a750a7a47021303210) = box29694_5_gram0_run0 :=
  box29694_5_gram0_run0_eq

private def box29694_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_5_gram0_run0 0 0 1 2 (89969324970444) false).map Grid.toRows)
private def box29694_5_gram0_left : Option (Grid 12) := box29694_5_gram0_leftRows.map Grid.ofRows
private theorem box29694_5_gram0_left_eq : splitChild? row29694Orientation.signs box29694_5_gram0_run0 0 0 1 2 (89969324970444) false = box29694_5_gram0_left := by decide +kernel

private def box29694_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_5_gram0_run0 0 0 1 2 (89969324970444) true).map Grid.toRows)
private def box29694_5_gram0_right : Option (Grid 12) := box29694_5_gram0_rightRows.map Grid.ofRows
private theorem box29694_5_gram0_right_eq : splitChild? row29694Orientation.signs box29694_5_gram0_run0 0 0 1 2 (89969324970444) true = box29694_5_gram0_right := by decide +kernel

private def box29694_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_5_gram0_left.bind (run row29694Orientation.signs 1 0x3210))).map Grid.toRows)
private def box29694_5_gram1_run0 : Option (Grid 12) := box29694_5_gram1_run0Rows.map Grid.ofRows
private theorem box29694_5_gram1_run0_eq : (box29694_5_gram0_left.bind (run row29694Orientation.signs 1 0x3210)) = box29694_5_gram1_run0 := by decide +kernel

private theorem box29694_5_gram1_run : box29694_5_gram0_left.bind (run row29694Orientation.signs 1 0x3210) = box29694_5_gram1_run0 :=
  box29694_5_gram1_run0_eq

private def box29694_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_5_gram1_run0 0 0 1 6 (87882093610214) false).map Grid.toRows)
private def box29694_5_gram1_left : Option (Grid 12) := box29694_5_gram1_leftRows.map Grid.ofRows
private theorem box29694_5_gram1_left_eq : splitChild? row29694Orientation.signs box29694_5_gram1_run0 0 0 1 6 (87882093610214) false = box29694_5_gram1_left := by decide +kernel

private def box29694_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_5_gram1_run0 0 0 1 6 (87882093610214) true).map Grid.toRows)
private def box29694_5_gram1_right : Option (Grid 12) := box29694_5_gram1_rightRows.map Grid.ofRows
private theorem box29694_5_gram1_right_eq : splitChild? row29694Orientation.signs box29694_5_gram1_run0 0 0 1 6 (87882093610214) true = box29694_5_gram1_right := by decide +kernel

private def box29694_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_5_gram1_left.bind (run row29694Orientation.signs 1 0x6351))).map Grid.toRows)
private def box29694_5_gram2_run0 : Option (Grid 12) := box29694_5_gram2_run0Rows.map Grid.ofRows
private theorem box29694_5_gram2_run0_eq : (box29694_5_gram1_left.bind (run row29694Orientation.signs 1 0x6351)) = box29694_5_gram2_run0 := by decide +kernel

private theorem box29694_5_gram2_run : box29694_5_gram1_left.bind (run row29694Orientation.signs 1 0x6351) = box29694_5_gram2_run0 :=
  box29694_5_gram2_run0_eq

private def box29694_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_5_gram2_run0 0 0 1 2 (57732647687771) false).map Grid.toRows)
private def box29694_5_gram2_left : Option (Grid 12) := box29694_5_gram2_leftRows.map Grid.ofRows
private theorem box29694_5_gram2_left_eq : splitChild? row29694Orientation.signs box29694_5_gram2_run0 0 0 1 2 (57732647687771) false = box29694_5_gram2_left := by decide +kernel

private def box29694_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_5_gram2_run0 0 0 1 2 (57732647687771) true).map Grid.toRows)
private def box29694_5_gram2_right : Option (Grid 12) := box29694_5_gram2_rightRows.map Grid.ofRows
private theorem box29694_5_gram2_right_eq : splitChild? row29694Orientation.signs box29694_5_gram2_run0 0 0 1 2 (57732647687771) true = box29694_5_gram2_right := by decide +kernel

private def box29694_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_5_gram2_left.bind (run row29694Orientation.signs 1 0x3210))).map Grid.toRows)
private def box29694_5_gram3_run0 : Option (Grid 12) := box29694_5_gram3_run0Rows.map Grid.ofRows
private theorem box29694_5_gram3_run0_eq : (box29694_5_gram2_left.bind (run row29694Orientation.signs 1 0x3210)) = box29694_5_gram3_run0 := by decide +kernel

private theorem box29694_5_gram3_run : box29694_5_gram2_left.bind (run row29694Orientation.signs 1 0x3210) = box29694_5_gram3_run0 :=
  box29694_5_gram3_run0_eq

private def box29694_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_5_gram3_run0 0 0 1 6 (56689032007656) false).map Grid.toRows)
private def box29694_5_gram3_left : Option (Grid 12) := box29694_5_gram3_leftRows.map Grid.ofRows
private theorem box29694_5_gram3_left_eq : splitChild? row29694Orientation.signs box29694_5_gram3_run0 0 0 1 6 (56689032007656) false = box29694_5_gram3_left := by decide +kernel

private def box29694_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29694Orientation.signs box29694_5_gram3_run0 0 0 1 6 (56689032007656) true).map Grid.toRows)
private def box29694_5_gram3_right : Option (Grid 12) := box29694_5_gram3_rightRows.map Grid.ofRows
private theorem box29694_5_gram3_right_eq : splitChild? row29694Orientation.signs box29694_5_gram3_run0 0 0 1 6 (56689032007656) true = box29694_5_gram3_right := by decide +kernel

private def box29694_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_5_gram3_left.bind (run row29694Orientation.signs 16 0x32102198817487628742869187414298819632a5816471629461926152614261))).map Grid.toRows)
private def box29694_5_gram4_run0 : Option (Grid 12) := box29694_5_gram4_run0Rows.map Grid.ofRows
private theorem box29694_5_gram4_run0_eq : (box29694_5_gram3_left.bind (run row29694Orientation.signs 16 0x32102198817487628742869187414298819632a5816471629461926152614261)) = box29694_5_gram4_run0 := by decide +kernel

private theorem box29694_5_gram4_run : box29694_5_gram3_left.bind (run row29694Orientation.signs 16 0x32102198817487628742869187414298819632a5816471629461926152614261) = box29694_5_gram4_run0 :=
  box29694_5_gram4_run0_eq

def box29694_5_gram4 : Tree 12 := .close 16 0x32102198817487628742869187414298819632a5816471629461926152614261
private theorem box29694_5_gram4_checked : box29694_5_gram4.checkToFrom row29694Orientation.signs (fun _ => false) box29694_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box29694_5_gram4_run (by decide +kernel)

private def box29694_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_5_gram3_right.bind (run row29694Orientation.signs 26 0x321032ba2198817491a38763a1b27162a9b1b3216321213032ba839673a5a1b2736296b192b1b261b321632132a5b16583615261))).map Grid.toRows)
private def box29694_5_gram5_run0 : Option (Grid 12) := box29694_5_gram5_run0Rows.map Grid.ofRows
private theorem box29694_5_gram5_run0_eq : (box29694_5_gram3_right.bind (run row29694Orientation.signs 26 0x321032ba2198817491a38763a1b27162a9b1b3216321213032ba839673a5a1b2736296b192b1b261b321632132a5b16583615261)) = box29694_5_gram5_run0 := by decide +kernel

private theorem box29694_5_gram5_run : box29694_5_gram3_right.bind (run row29694Orientation.signs 26 0x321032ba2198817491a38763a1b27162a9b1b3216321213032ba839673a5a1b2736296b192b1b261b321632132a5b16583615261) = box29694_5_gram5_run0 :=
  box29694_5_gram5_run0_eq

def box29694_5_gram5 : Tree 12 := .close 26 0x321032ba2198817491a38763a1b27162a9b1b3216321213032ba839673a5a1b2736296b192b1b261b321632132a5b16583615261
private theorem box29694_5_gram5_checked : box29694_5_gram5.checkToFrom row29694Orientation.signs (fun _ => false) box29694_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box29694_5_gram5_run (by decide +kernel)

def box29694_5_gram3 : Tree 12 := .split 1 0x3210 1 6 (56689032007656) box29694_5_gram4 box29694_5_gram5
private theorem box29694_5_gram3_checked : box29694_5_gram3.checkToFrom row29694Orientation.signs (fun _ => false) box29694_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box29694_5_gram3_run box29694_5_gram3_left_eq box29694_5_gram3_right_eq box29694_5_gram4_checked box29694_5_gram5_checked

private def box29694_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_5_gram2_right.bind (run row29694Orientation.signs 6 0x52a3a25353a2a53252103210))).map Grid.toRows)
private def box29694_5_gram6_run0 : Option (Grid 12) := box29694_5_gram6_run0Rows.map Grid.ofRows
private theorem box29694_5_gram6_run0_eq : (box29694_5_gram2_right.bind (run row29694Orientation.signs 6 0x52a3a25353a2a53252103210)) = box29694_5_gram6_run0 := by decide +kernel

private theorem box29694_5_gram6_run : box29694_5_gram2_right.bind (run row29694Orientation.signs 6 0x52a3a25353a2a53252103210) = box29694_5_gram6_run0 :=
  box29694_5_gram6_run0_eq

def box29694_5_gram6 : Tree 12 := .close 6 0x52a3a25353a2a53252103210
private theorem box29694_5_gram6_checked : box29694_5_gram6.checkToFrom row29694Orientation.signs (fun _ => false) box29694_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box29694_5_gram6_run (by decide +kernel)

def box29694_5_gram2 : Tree 12 := .split 1 0x6351 1 2 (57732647687771) box29694_5_gram3 box29694_5_gram6
private theorem box29694_5_gram2_checked : box29694_5_gram2.checkToFrom row29694Orientation.signs (fun _ => false) box29694_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box29694_5_gram2_run box29694_5_gram2_left_eq box29694_5_gram2_right_eq box29694_5_gram3_checked box29694_5_gram6_checked

private def box29694_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_5_gram1_right.bind (run row29694Orientation.signs 28 0x32baa27575a3a5b27352b2615261a231b3212130321032ba61b5b165a1b2b261b3212130321061b532a5b1655261213061b532a5b1655261))).map Grid.toRows)
private def box29694_5_gram7_run0 : Option (Grid 12) := box29694_5_gram7_run0Rows.map Grid.ofRows
private theorem box29694_5_gram7_run0_eq : (box29694_5_gram1_right.bind (run row29694Orientation.signs 28 0x32baa27575a3a5b27352b2615261a231b3212130321032ba61b5b165a1b2b261b3212130321061b532a5b1655261213061b532a5b1655261)) = box29694_5_gram7_run0 := by decide +kernel

private theorem box29694_5_gram7_run : box29694_5_gram1_right.bind (run row29694Orientation.signs 28 0x32baa27575a3a5b27352b2615261a231b3212130321032ba61b5b165a1b2b261b3212130321061b532a5b1655261213061b532a5b1655261) = box29694_5_gram7_run0 :=
  box29694_5_gram7_run0_eq

def box29694_5_gram7 : Tree 12 := .close 28 0x32baa27575a3a5b27352b2615261a231b3212130321032ba61b5b165a1b2b261b3212130321061b532a5b1655261213061b532a5b1655261
private theorem box29694_5_gram7_checked : box29694_5_gram7.checkToFrom row29694Orientation.signs (fun _ => false) box29694_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box29694_5_gram7_run (by decide +kernel)

def box29694_5_gram1 : Tree 12 := .split 1 0x3210 1 6 (87882093610214) box29694_5_gram2 box29694_5_gram7
private theorem box29694_5_gram1_checked : box29694_5_gram1.checkToFrom row29694Orientation.signs (fun _ => false) box29694_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box29694_5_gram1_run box29694_5_gram1_left_eq box29694_5_gram1_right_eq box29694_5_gram2_checked box29694_5_gram7_checked

private def box29694_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29694_5_gram0_right.bind (run row29694Orientation.signs 9 0xa43243a1a431a231423143212130a1203210))).map Grid.toRows)
private def box29694_5_gram8_run0 : Option (Grid 12) := box29694_5_gram8_run0Rows.map Grid.ofRows
private theorem box29694_5_gram8_run0_eq : (box29694_5_gram0_right.bind (run row29694Orientation.signs 9 0xa43243a1a431a231423143212130a1203210)) = box29694_5_gram8_run0 := by decide +kernel

private theorem box29694_5_gram8_run : box29694_5_gram0_right.bind (run row29694Orientation.signs 9 0xa43243a1a431a231423143212130a1203210) = box29694_5_gram8_run0 :=
  box29694_5_gram8_run0_eq

def box29694_5_gram8 : Tree 12 := .close 9 0xa43243a1a431a231423143212130a1203210
private theorem box29694_5_gram8_checked : box29694_5_gram8.checkToFrom row29694Orientation.signs (fun _ => false) box29694_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box29694_5_gram8_run (by decide +kernel)

def box29694_5_gram0 : Tree 12 := .split 11 0x2130321061b5b1952130321042a750a7a47021303210 1 2 (89969324970444) box29694_5_gram1 box29694_5_gram8
private theorem box29694_5_gram0_checked : box29694_5_gram0.checkToFrom row29694Orientation.signs (fun _ => false) box29694_5_start = true :=
  Tree.checkToFrom_split_eq box29694_5_gram0_run box29694_5_gram0_left_eq box29694_5_gram0_right_eq box29694_5_gram1_checked box29694_5_gram8_checked

def box29694_5 : CoherenceTree 12 := .box box29694_5_gram0

theorem box29694_5_checked : box29694_5.withAngles row29694Pattern row29694Orientation.signs row29694Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29694Pattern) (s := row29694Orientation.signs) (cuts := row29694Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box29694_5_gram0)
    box29694_5_start_eq box29694_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
