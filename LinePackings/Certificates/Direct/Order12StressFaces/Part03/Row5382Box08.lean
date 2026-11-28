module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5382Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part03.Row5382Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5382 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5382_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5382Pattern row5382Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box5382_8_start : Option (Grid 12) := box5382_8_startRows.map Grid.ofRows
private theorem box5382_8_start_eq : (some (angleStart row5382Pattern row5382Cuts (206743370393976, 207112806300908))) = box5382_8_start := by decide +kernel

private def box5382_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_start.bind (run row5382Orientation.signs 8 0x326121303210a2953261213051636572326121303210))).map Grid.toRows)
private def box5382_8_gram0_run0 : Option (Grid 12) := box5382_8_gram0_run0Rows.map Grid.ofRows
private theorem box5382_8_gram0_run0_eq : (box5382_8_start.bind (run row5382Orientation.signs 8 0x326121303210a2953261213051636572326121303210)) = box5382_8_gram0_run0 := by decide +kernel

private def box5382_8_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram0_run0.bind (run row5382Orientation.signs 3 0x326121303210))).map Grid.toRows)
private def box5382_8_gram0_run8 : Option (Grid 12) := box5382_8_gram0_run8Rows.map Grid.ofRows
private theorem box5382_8_gram0_run8_eq : (box5382_8_gram0_run0.bind (run row5382Orientation.signs 3 0x326121303210)) = box5382_8_gram0_run8 := by decide +kernel

private theorem box5382_8_gram0_run : box5382_8_start.bind (run row5382Orientation.signs 11 0x326121303210a2953261213051636572326121303210) = box5382_8_gram0_run8 :=
  run_from_eq row5382Orientation.signs 8 3 0x326121303210a2953261213051636572326121303210 box5382_8_gram0_run0_eq (box5382_8_gram0_run8_eq)

private def box5382_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_8_gram0_run8 0 0 5 6 (113305408813951) false).map Grid.toRows)
private def box5382_8_gram0_left : Option (Grid 12) := box5382_8_gram0_leftRows.map Grid.ofRows
private theorem box5382_8_gram0_left_eq : splitChild? row5382Orientation.signs box5382_8_gram0_run8 0 0 5 6 (113305408813951) false = box5382_8_gram0_left := by decide +kernel

private def box5382_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_8_gram0_run8 0 0 5 6 (113305408813951) true).map Grid.toRows)
private def box5382_8_gram0_right : Option (Grid 12) := box5382_8_gram0_rightRows.map Grid.ofRows
private theorem box5382_8_gram0_right_eq : splitChild? row5382Orientation.signs box5382_8_gram0_run8 0 0 5 6 (113305408813951) true = box5382_8_gram0_right := by decide +kernel

private def box5382_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram0_left.bind (run row5382Orientation.signs 8 0x9362603232102130321032612130321032612130321076b5326121303210))).map Grid.toRows)
private def box5382_8_gram1_run0 : Option (Grid 12) := box5382_8_gram1_run0Rows.map Grid.ofRows
private theorem box5382_8_gram1_run0_eq : (box5382_8_gram0_left.bind (run row5382Orientation.signs 8 0x9362603232102130321032612130321032612130321076b5326121303210)) = box5382_8_gram1_run0 := by decide +kernel

private def box5382_8_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram1_run0.bind (run row5382Orientation.signs 7 0x9362603232102130321032612130))).map Grid.toRows)
private def box5382_8_gram1_run8 : Option (Grid 12) := box5382_8_gram1_run8Rows.map Grid.ofRows
private theorem box5382_8_gram1_run8_eq : (box5382_8_gram1_run0.bind (run row5382Orientation.signs 7 0x9362603232102130321032612130)) = box5382_8_gram1_run8 := by decide +kernel

private theorem box5382_8_gram1_run : box5382_8_gram0_left.bind (run row5382Orientation.signs 15 0x9362603232102130321032612130321032612130321076b5326121303210) = box5382_8_gram1_run8 :=
  run_from_eq row5382Orientation.signs 8 7 0x9362603232102130321032612130321032612130321076b5326121303210 box5382_8_gram1_run0_eq (box5382_8_gram1_run8_eq)

private def box5382_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_8_gram1_run8 0 0 6 7 (104998797968979) false).map Grid.toRows)
private def box5382_8_gram1_left : Option (Grid 12) := box5382_8_gram1_leftRows.map Grid.ofRows
private theorem box5382_8_gram1_left_eq : splitChild? row5382Orientation.signs box5382_8_gram1_run8 0 0 6 7 (104998797968979) false = box5382_8_gram1_left := by decide +kernel

private def box5382_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_8_gram1_run8 0 0 6 7 (104998797968979) true).map Grid.toRows)
private def box5382_8_gram1_right : Option (Grid 12) := box5382_8_gram1_rightRows.map Grid.ofRows
private theorem box5382_8_gram1_right_eq : splitChild? row5382Orientation.signs box5382_8_gram1_run8 0 0 6 7 (104998797968979) true = box5382_8_gram1_right := by decide +kernel

private theorem box5382_8_gram2_run : box5382_8_gram1_left.bind (run row5382Orientation.signs 0 0x0) = box5382_8_gram1_left :=
  run_from_zero row5382Orientation.signs 0 box5382_8_gram1_left

private def box5382_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_8_gram1_left 0 0 5 6 (67768221606021) false).map Grid.toRows)
private def box5382_8_gram2_left : Option (Grid 12) := box5382_8_gram2_leftRows.map Grid.ofRows
private theorem box5382_8_gram2_left_eq : splitChild? row5382Orientation.signs box5382_8_gram1_left 0 0 5 6 (67768221606021) false = box5382_8_gram2_left := by decide +kernel

private def box5382_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_8_gram1_left 0 0 5 6 (67768221606021) true).map Grid.toRows)
private def box5382_8_gram2_right : Option (Grid 12) := box5382_8_gram2_rightRows.map Grid.ofRows
private theorem box5382_8_gram2_right_eq : splitChild? row5382Orientation.signs box5382_8_gram1_left 0 0 5 6 (67768221606021) true = box5382_8_gram2_right := by decide +kernel

private def box5382_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram2_left.bind (run row5382Orientation.signs 3 0xa2b5b265b675))).map Grid.toRows)
private def box5382_8_gram3_run0 : Option (Grid 12) := box5382_8_gram3_run0Rows.map Grid.ofRows
private theorem box5382_8_gram3_run0_eq : (box5382_8_gram2_left.bind (run row5382Orientation.signs 3 0xa2b5b265b675)) = box5382_8_gram3_run0 := by decide +kernel

private theorem box5382_8_gram3_run : box5382_8_gram2_left.bind (run row5382Orientation.signs 3 0xa2b5b265b675) = box5382_8_gram3_run0 :=
  box5382_8_gram3_run0_eq

private def box5382_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_8_gram3_run0 0 0 6 7 (65776518783450) false).map Grid.toRows)
private def box5382_8_gram3_left : Option (Grid 12) := box5382_8_gram3_leftRows.map Grid.ofRows
private theorem box5382_8_gram3_left_eq : splitChild? row5382Orientation.signs box5382_8_gram3_run0 0 0 6 7 (65776518783450) false = box5382_8_gram3_left := by decide +kernel

private def box5382_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_8_gram3_run0 0 0 6 7 (65776518783450) true).map Grid.toRows)
private def box5382_8_gram3_right : Option (Grid 12) := box5382_8_gram3_rightRows.map Grid.ofRows
private theorem box5382_8_gram3_right_eq : splitChild? row5382Orientation.signs box5382_8_gram3_run0 0 0 6 7 (65776518783450) true = box5382_8_gram3_right := by decide +kernel

private def box5382_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram3_left.bind (run row5382Orientation.signs 2 0x20636072))).map Grid.toRows)
private def box5382_8_gram4_run0 : Option (Grid 12) := box5382_8_gram4_run0Rows.map Grid.ofRows
private theorem box5382_8_gram4_run0_eq : (box5382_8_gram3_left.bind (run row5382Orientation.signs 2 0x20636072)) = box5382_8_gram4_run0 := by decide +kernel

private theorem box5382_8_gram4_run : box5382_8_gram3_left.bind (run row5382Orientation.signs 2 0x20636072) = box5382_8_gram4_run0 :=
  box5382_8_gram4_run0_eq

def box5382_8_gram4 : Tree 12 := .close 2 0x20636072
private theorem box5382_8_gram4_checked : box5382_8_gram4.checkToFrom row5382Orientation.signs (fun _ => false) box5382_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box5382_8_gram4_run (by decide +kernel)

private def box5382_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram3_right.bind (run row5382Orientation.signs 8 0x973272317130213032103297937697a2936271627062603221303210a2b5b27572633261613021303210b2a7a2757263603232616130213032106032326021303210603232602130603232606072))).map Grid.toRows)
private def box5382_8_gram5_run0 : Option (Grid 12) := box5382_8_gram5_run0Rows.map Grid.ofRows
private theorem box5382_8_gram5_run0_eq : (box5382_8_gram3_right.bind (run row5382Orientation.signs 8 0x973272317130213032103297937697a2936271627062603221303210a2b5b27572633261613021303210b2a7a2757263603232616130213032106032326021303210603232602130603232606072)) = box5382_8_gram5_run0 := by decide +kernel

private def box5382_8_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram5_run0.bind (run row5382Orientation.signs 8 0x973272317130213032103297937697a2936271627062603221303210a2b5b27572633261613021303210b2a7a27572636032326161302130321060323260))).map Grid.toRows)
private def box5382_8_gram5_run8 : Option (Grid 12) := box5382_8_gram5_run8Rows.map Grid.ofRows
private theorem box5382_8_gram5_run8_eq : (box5382_8_gram5_run0.bind (run row5382Orientation.signs 8 0x973272317130213032103297937697a2936271627062603221303210a2b5b27572633261613021303210b2a7a27572636032326161302130321060323260)) = box5382_8_gram5_run8 := by decide +kernel

private def box5382_8_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram5_run8.bind (run row5382Orientation.signs 8 0x973272317130213032103297937697a2936271627062603221303210a2b5b27572633261613021303210b2a7a275))).map Grid.toRows)
private def box5382_8_gram5_run16 : Option (Grid 12) := box5382_8_gram5_run16Rows.map Grid.ofRows
private theorem box5382_8_gram5_run16_eq : (box5382_8_gram5_run8.bind (run row5382Orientation.signs 8 0x973272317130213032103297937697a2936271627062603221303210a2b5b27572633261613021303210b2a7a275)) = box5382_8_gram5_run16 := by decide +kernel

private def box5382_8_gram5_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram5_run16.bind (run row5382Orientation.signs 8 0x973272317130213032103297937697a2936271627062603221303210a2b5))).map Grid.toRows)
private def box5382_8_gram5_run24 : Option (Grid 12) := box5382_8_gram5_run24Rows.map Grid.ofRows
private theorem box5382_8_gram5_run24_eq : (box5382_8_gram5_run16.bind (run row5382Orientation.signs 8 0x973272317130213032103297937697a2936271627062603221303210a2b5)) = box5382_8_gram5_run24 := by decide +kernel

private def box5382_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram5_run24.bind (run row5382Orientation.signs 7 0x9732723171302130321032979376))).map Grid.toRows)
private def box5382_8_gram5_run32 : Option (Grid 12) := box5382_8_gram5_run32Rows.map Grid.ofRows
private theorem box5382_8_gram5_run32_eq : (box5382_8_gram5_run24.bind (run row5382Orientation.signs 7 0x9732723171302130321032979376)) = box5382_8_gram5_run32 := by decide +kernel

private theorem box5382_8_gram5_run : box5382_8_gram3_right.bind (run row5382Orientation.signs 39 0x973272317130213032103297937697a2936271627062603221303210a2b5b27572633261613021303210b2a7a2757263603232616130213032106032326021303210603232602130603232606072) = box5382_8_gram5_run32 :=
  run_from_eq row5382Orientation.signs 8 31 0x973272317130213032103297937697a2936271627062603221303210a2b5b27572633261613021303210b2a7a2757263603232616130213032106032326021303210603232602130603232606072 box5382_8_gram5_run0_eq (run_from_eq row5382Orientation.signs 8 23 0x973272317130213032103297937697a2936271627062603221303210a2b5b27572633261613021303210b2a7a27572636032326161302130321060323260 box5382_8_gram5_run8_eq (run_from_eq row5382Orientation.signs 8 15 0x973272317130213032103297937697a2936271627062603221303210a2b5b27572633261613021303210b2a7a275 box5382_8_gram5_run16_eq (run_from_eq row5382Orientation.signs 8 7 0x973272317130213032103297937697a2936271627062603221303210a2b5 box5382_8_gram5_run24_eq (box5382_8_gram5_run32_eq))))

def box5382_8_gram5 : Tree 12 := .close 39 0x973272317130213032103297937697a2936271627062603221303210a2b5b27572633261613021303210b2a7a2757263603232616130213032106032326021303210603232602130603232606072
private theorem box5382_8_gram5_checked : box5382_8_gram5.checkToFrom row5382Orientation.signs (fun _ => false) box5382_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box5382_8_gram5_run (by decide +kernel)

def box5382_8_gram3 : Tree 12 := .split 3 0xa2b5b265b675 6 7 (65776518783450) box5382_8_gram4 box5382_8_gram5
private theorem box5382_8_gram3_checked : box5382_8_gram3.checkToFrom row5382Orientation.signs (fun _ => false) box5382_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box5382_8_gram3_run box5382_8_gram3_left_eq box5382_8_gram3_right_eq box5382_8_gram4_checked box5382_8_gram5_checked

private def box5382_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram2_right.bind (run row5382Orientation.signs 1 0x5162))).map Grid.toRows)
private def box5382_8_gram6_run0 : Option (Grid 12) := box5382_8_gram6_run0Rows.map Grid.ofRows
private theorem box5382_8_gram6_run0_eq : (box5382_8_gram2_right.bind (run row5382Orientation.signs 1 0x5162)) = box5382_8_gram6_run0 := by decide +kernel

private theorem box5382_8_gram6_run : box5382_8_gram2_right.bind (run row5382Orientation.signs 1 0x5162) = box5382_8_gram6_run0 :=
  box5382_8_gram6_run0_eq

private def box5382_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_8_gram6_run0 0 0 6 7 (65776518783450) false).map Grid.toRows)
private def box5382_8_gram6_left : Option (Grid 12) := box5382_8_gram6_leftRows.map Grid.ofRows
private theorem box5382_8_gram6_left_eq : splitChild? row5382Orientation.signs box5382_8_gram6_run0 0 0 6 7 (65776518783450) false = box5382_8_gram6_left := by decide +kernel

private def box5382_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_8_gram6_run0 0 0 6 7 (65776518783450) true).map Grid.toRows)
private def box5382_8_gram6_right : Option (Grid 12) := box5382_8_gram6_rightRows.map Grid.ofRows
private theorem box5382_8_gram6_right_eq : splitChild? row5382Orientation.signs box5382_8_gram6_run0 0 0 6 7 (65776518783450) true = box5382_8_gram6_right := by decide +kernel

private def box5382_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram6_left.bind (run row5382Orientation.signs 2 0x20636072))).map Grid.toRows)
private def box5382_8_gram7_run0 : Option (Grid 12) := box5382_8_gram7_run0Rows.map Grid.ofRows
private theorem box5382_8_gram7_run0_eq : (box5382_8_gram6_left.bind (run row5382Orientation.signs 2 0x20636072)) = box5382_8_gram7_run0 := by decide +kernel

private theorem box5382_8_gram7_run : box5382_8_gram6_left.bind (run row5382Orientation.signs 2 0x20636072) = box5382_8_gram7_run0 :=
  box5382_8_gram7_run0_eq

def box5382_8_gram7 : Tree 12 := .close 2 0x20636072
private theorem box5382_8_gram7_checked : box5382_8_gram7.checkToFrom row5382Orientation.signs (fun _ => false) box5382_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box5382_8_gram7_run (by decide +kernel)

private def box5382_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram6_right.bind (run row5382Orientation.signs 8 0xb031b370b130b120b075b0625062603232102130b2a5a295b26595613260b387b6756072))).map Grid.toRows)
private def box5382_8_gram8_run0 : Option (Grid 12) := box5382_8_gram8_run0Rows.map Grid.ofRows
private theorem box5382_8_gram8_run0_eq : (box5382_8_gram6_right.bind (run row5382Orientation.signs 8 0xb031b370b130b120b075b0625062603232102130b2a5a295b26595613260b387b6756072)) = box5382_8_gram8_run0 := by decide +kernel

private def box5382_8_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram8_run0.bind (run row5382Orientation.signs 8 0xb031b370b130b120b075b0625062603232102130))).map Grid.toRows)
private def box5382_8_gram8_run8 : Option (Grid 12) := box5382_8_gram8_run8Rows.map Grid.ofRows
private theorem box5382_8_gram8_run8_eq : (box5382_8_gram8_run0.bind (run row5382Orientation.signs 8 0xb031b370b130b120b075b0625062603232102130)) = box5382_8_gram8_run8 := by decide +kernel

private def box5382_8_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram8_run8.bind (run row5382Orientation.signs 2 0xb031b370))).map Grid.toRows)
private def box5382_8_gram8_run16 : Option (Grid 12) := box5382_8_gram8_run16Rows.map Grid.ofRows
private theorem box5382_8_gram8_run16_eq : (box5382_8_gram8_run8.bind (run row5382Orientation.signs 2 0xb031b370)) = box5382_8_gram8_run16 := by decide +kernel

private theorem box5382_8_gram8_run : box5382_8_gram6_right.bind (run row5382Orientation.signs 18 0xb031b370b130b120b075b0625062603232102130b2a5a295b26595613260b387b6756072) = box5382_8_gram8_run16 :=
  run_from_eq row5382Orientation.signs 8 10 0xb031b370b130b120b075b0625062603232102130b2a5a295b26595613260b387b6756072 box5382_8_gram8_run0_eq (run_from_eq row5382Orientation.signs 8 2 0xb031b370b130b120b075b0625062603232102130 box5382_8_gram8_run8_eq (box5382_8_gram8_run16_eq))

def box5382_8_gram8 : Tree 12 := .close 18 0xb031b370b130b120b075b0625062603232102130b2a5a295b26595613260b387b6756072
private theorem box5382_8_gram8_checked : box5382_8_gram8.checkToFrom row5382Orientation.signs (fun _ => false) box5382_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box5382_8_gram8_run (by decide +kernel)

def box5382_8_gram6 : Tree 12 := .split 1 0x5162 6 7 (65776518783450) box5382_8_gram7 box5382_8_gram8
private theorem box5382_8_gram6_checked : box5382_8_gram6.checkToFrom row5382Orientation.signs (fun _ => false) box5382_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box5382_8_gram6_run box5382_8_gram6_left_eq box5382_8_gram6_right_eq box5382_8_gram7_checked box5382_8_gram8_checked

def box5382_8_gram2 : Tree 12 := .split 0 0x0 5 6 (67768221606021) box5382_8_gram3 box5382_8_gram6
private theorem box5382_8_gram2_checked : box5382_8_gram2.checkToFrom row5382Orientation.signs (fun _ => false) box5382_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box5382_8_gram2_run box5382_8_gram2_left_eq box5382_8_gram2_right_eq box5382_8_gram3_checked box5382_8_gram6_checked

private def box5382_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram1_right.bind (run row5382Orientation.signs 6 0xa673a3b7b6a7b38797638762))).map Grid.toRows)
private def box5382_8_gram9_run0 : Option (Grid 12) := box5382_8_gram9_run0Rows.map Grid.ofRows
private theorem box5382_8_gram9_run0_eq : (box5382_8_gram1_right.bind (run row5382Orientation.signs 6 0xa673a3b7b6a7b38797638762)) = box5382_8_gram9_run0 := by decide +kernel

private theorem box5382_8_gram9_run : box5382_8_gram1_right.bind (run row5382Orientation.signs 6 0xa673a3b7b6a7b38797638762) = box5382_8_gram9_run0 :=
  box5382_8_gram9_run0_eq

private def box5382_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_8_gram9_run0 0 0 5 6 (67712863985569) false).map Grid.toRows)
private def box5382_8_gram9_left : Option (Grid 12) := box5382_8_gram9_leftRows.map Grid.ofRows
private theorem box5382_8_gram9_left_eq : splitChild? row5382Orientation.signs box5382_8_gram9_run0 0 0 5 6 (67712863985569) false = box5382_8_gram9_left := by decide +kernel

private def box5382_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_8_gram9_run0 0 0 5 6 (67712863985569) true).map Grid.toRows)
private def box5382_8_gram9_right : Option (Grid 12) := box5382_8_gram9_rightRows.map Grid.ofRows
private theorem box5382_8_gram9_right_eq : splitChild? row5382Orientation.signs box5382_8_gram9_run0 0 0 5 6 (67712863985569) true = box5382_8_gram9_right := by decide +kernel

private def box5382_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram9_left.bind (run row5382Orientation.signs 7 0x95a797a595a797a595a776b55063))).map Grid.toRows)
private def box5382_8_gram10_run0 : Option (Grid 12) := box5382_8_gram10_run0Rows.map Grid.ofRows
private theorem box5382_8_gram10_run0_eq : (box5382_8_gram9_left.bind (run row5382Orientation.signs 7 0x95a797a595a797a595a776b55063)) = box5382_8_gram10_run0 := by decide +kernel

private theorem box5382_8_gram10_run : box5382_8_gram9_left.bind (run row5382Orientation.signs 7 0x95a797a595a797a595a776b55063) = box5382_8_gram10_run0 :=
  box5382_8_gram10_run0_eq

private def box5382_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_8_gram10_run0 0 0 6 7 (137040068575546) false).map Grid.toRows)
private def box5382_8_gram10_left : Option (Grid 12) := box5382_8_gram10_leftRows.map Grid.ofRows
private theorem box5382_8_gram10_left_eq : splitChild? row5382Orientation.signs box5382_8_gram10_run0 0 0 6 7 (137040068575546) false = box5382_8_gram10_left := by decide +kernel

private def box5382_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_8_gram10_run0 0 0 6 7 (137040068575546) true).map Grid.toRows)
private def box5382_8_gram10_right : Option (Grid 12) := box5382_8_gram10_rightRows.map Grid.ofRows
private theorem box5382_8_gram10_right_eq : splitChild? row5382Orientation.signs box5382_8_gram10_run0 0 0 6 7 (137040068575546) true = box5382_8_gram10_right := by decide +kernel

private def box5382_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram10_left.bind (run row5382Orientation.signs 3 0x97a595a797a5))).map Grid.toRows)
private def box5382_8_gram11_run0 : Option (Grid 12) := box5382_8_gram11_run0Rows.map Grid.ofRows
private theorem box5382_8_gram11_run0_eq : (box5382_8_gram10_left.bind (run row5382Orientation.signs 3 0x97a595a797a5)) = box5382_8_gram11_run0 := by decide +kernel

private theorem box5382_8_gram11_run : box5382_8_gram10_left.bind (run row5382Orientation.signs 3 0x97a595a797a5) = box5382_8_gram11_run0 :=
  box5382_8_gram11_run0_eq

private def box5382_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_8_gram11_run0 0 0 5 6 (44971949191830) false).map Grid.toRows)
private def box5382_8_gram11_left : Option (Grid 12) := box5382_8_gram11_leftRows.map Grid.ofRows
private theorem box5382_8_gram11_left_eq : splitChild? row5382Orientation.signs box5382_8_gram11_run0 0 0 5 6 (44971949191830) false = box5382_8_gram11_left := by decide +kernel

private def box5382_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_8_gram11_run0 0 0 5 6 (44971949191830) true).map Grid.toRows)
private def box5382_8_gram11_right : Option (Grid 12) := box5382_8_gram11_rightRows.map Grid.ofRows
private theorem box5382_8_gram11_right_eq : splitChild? row5382Orientation.signs box5382_8_gram11_run0 0 0 5 6 (44971949191830) true = box5382_8_gram11_right := by decide +kernel

private def box5382_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram11_left.bind (run row5382Orientation.signs 2 0xa2b5b265))).map Grid.toRows)
private def box5382_8_gram12_run0 : Option (Grid 12) := box5382_8_gram12_run0Rows.map Grid.ofRows
private theorem box5382_8_gram12_run0_eq : (box5382_8_gram11_left.bind (run row5382Orientation.signs 2 0xa2b5b265)) = box5382_8_gram12_run0 := by decide +kernel

private theorem box5382_8_gram12_run : box5382_8_gram11_left.bind (run row5382Orientation.signs 2 0xa2b5b265) = box5382_8_gram12_run0 :=
  box5382_8_gram12_run0_eq

private def box5382_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_8_gram12_run0 0 0 6 7 (121019433272262) false).map Grid.toRows)
private def box5382_8_gram12_left : Option (Grid 12) := box5382_8_gram12_leftRows.map Grid.ofRows
private theorem box5382_8_gram12_left_eq : splitChild? row5382Orientation.signs box5382_8_gram12_run0 0 0 6 7 (121019433272262) false = box5382_8_gram12_left := by decide +kernel

private def box5382_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5382Orientation.signs box5382_8_gram12_run0 0 0 6 7 (121019433272262) true).map Grid.toRows)
private def box5382_8_gram12_right : Option (Grid 12) := box5382_8_gram12_rightRows.map Grid.ofRows
private theorem box5382_8_gram12_right_eq : splitChild? row5382Orientation.signs box5382_8_gram12_run0 0 0 6 7 (121019433272262) true = box5382_8_gram12_right := by decide +kernel

private def box5382_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram12_left.bind (run row5382Orientation.signs 8 0x957397a25392935297329532321095ba93ba92baa2b9b3a9b2a9a3b795a7b38787963296b9869376a2b5b975b26597a2b9529832213095a797a63296a376937653768276b675a675))).map Grid.toRows)
private def box5382_8_gram13_run0 : Option (Grid 12) := box5382_8_gram13_run0Rows.map Grid.ofRows
private theorem box5382_8_gram13_run0_eq : (box5382_8_gram12_left.bind (run row5382Orientation.signs 8 0x957397a25392935297329532321095ba93ba92baa2b9b3a9b2a9a3b795a7b38787963296b9869376a2b5b975b26597a2b9529832213095a797a63296a376937653768276b675a675)) = box5382_8_gram13_run0 := by decide +kernel

private def box5382_8_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram13_run0.bind (run row5382Orientation.signs 8 0x957397a25392935297329532321095ba93ba92baa2b9b3a9b2a9a3b795a7b38787963296b9869376a2b5b975b26597a2b9529832213095a7))).map Grid.toRows)
private def box5382_8_gram13_run8 : Option (Grid 12) := box5382_8_gram13_run8Rows.map Grid.ofRows
private theorem box5382_8_gram13_run8_eq : (box5382_8_gram13_run0.bind (run row5382Orientation.signs 8 0x957397a25392935297329532321095ba93ba92baa2b9b3a9b2a9a3b795a7b38787963296b9869376a2b5b975b26597a2b9529832213095a7)) = box5382_8_gram13_run8 := by decide +kernel

private def box5382_8_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram13_run8.bind (run row5382Orientation.signs 8 0x957397a25392935297329532321095ba93ba92baa2b9b3a9b2a9a3b795a7b38787963296b9869376))).map Grid.toRows)
private def box5382_8_gram13_run16 : Option (Grid 12) := box5382_8_gram13_run16Rows.map Grid.ofRows
private theorem box5382_8_gram13_run16_eq : (box5382_8_gram13_run8.bind (run row5382Orientation.signs 8 0x957397a25392935297329532321095ba93ba92baa2b9b3a9b2a9a3b795a7b38787963296b9869376)) = box5382_8_gram13_run16 := by decide +kernel

private def box5382_8_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram13_run16.bind (run row5382Orientation.signs 8 0x957397a25392935297329532321095ba93ba92baa2b9b3a9))).map Grid.toRows)
private def box5382_8_gram13_run24 : Option (Grid 12) := box5382_8_gram13_run24Rows.map Grid.ofRows
private theorem box5382_8_gram13_run24_eq : (box5382_8_gram13_run16.bind (run row5382Orientation.signs 8 0x957397a25392935297329532321095ba93ba92baa2b9b3a9)) = box5382_8_gram13_run24 := by decide +kernel

private def box5382_8_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram13_run24.bind (run row5382Orientation.signs 4 0x957397a253929352))).map Grid.toRows)
private def box5382_8_gram13_run32 : Option (Grid 12) := box5382_8_gram13_run32Rows.map Grid.ofRows
private theorem box5382_8_gram13_run32_eq : (box5382_8_gram13_run24.bind (run row5382Orientation.signs 4 0x957397a253929352)) = box5382_8_gram13_run32 := by decide +kernel

private theorem box5382_8_gram13_run : box5382_8_gram12_left.bind (run row5382Orientation.signs 36 0x957397a25392935297329532321095ba93ba92baa2b9b3a9b2a9a3b795a7b38787963296b9869376a2b5b975b26597a2b9529832213095a797a63296a376937653768276b675a675) = box5382_8_gram13_run32 :=
  run_from_eq row5382Orientation.signs 8 28 0x957397a25392935297329532321095ba93ba92baa2b9b3a9b2a9a3b795a7b38787963296b9869376a2b5b975b26597a2b9529832213095a797a63296a376937653768276b675a675 box5382_8_gram13_run0_eq (run_from_eq row5382Orientation.signs 8 20 0x957397a25392935297329532321095ba93ba92baa2b9b3a9b2a9a3b795a7b38787963296b9869376a2b5b975b26597a2b9529832213095a7 box5382_8_gram13_run8_eq (run_from_eq row5382Orientation.signs 8 12 0x957397a25392935297329532321095ba93ba92baa2b9b3a9b2a9a3b795a7b38787963296b9869376 box5382_8_gram13_run16_eq (run_from_eq row5382Orientation.signs 8 4 0x957397a25392935297329532321095ba93ba92baa2b9b3a9 box5382_8_gram13_run24_eq (box5382_8_gram13_run32_eq))))

def box5382_8_gram13 : Tree 12 := .close 36 0x957397a25392935297329532321095ba93ba92baa2b9b3a9b2a9a3b795a7b38787963296b9869376a2b5b975b26597a2b9529832213095a797a63296a376937653768276b675a675
private theorem box5382_8_gram13_checked : box5382_8_gram13.checkToFrom row5382Orientation.signs (fun _ => false) box5382_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box5382_8_gram13_run (by decide +kernel)

private def box5382_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram12_right.bind (run row5382Orientation.signs 8 0xa153a392a1925192a1729132713293212130321095a73296937697a59184a173816298327130213095a73296a37693768276a67597637063))).map Grid.toRows)
private def box5382_8_gram14_run0 : Option (Grid 12) := box5382_8_gram14_run0Rows.map Grid.ofRows
private theorem box5382_8_gram14_run0_eq : (box5382_8_gram12_right.bind (run row5382Orientation.signs 8 0xa153a392a1925192a1729132713293212130321095a73296937697a59184a173816298327130213095a73296a37693768276a67597637063)) = box5382_8_gram14_run0 := by decide +kernel

private def box5382_8_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram14_run0.bind (run row5382Orientation.signs 8 0xa153a392a1925192a1729132713293212130321095a73296937697a59184a1738162983271302130))).map Grid.toRows)
private def box5382_8_gram14_run8 : Option (Grid 12) := box5382_8_gram14_run8Rows.map Grid.ofRows
private theorem box5382_8_gram14_run8_eq : (box5382_8_gram14_run0.bind (run row5382Orientation.signs 8 0xa153a392a1925192a1729132713293212130321095a73296937697a59184a1738162983271302130)) = box5382_8_gram14_run8 := by decide +kernel

private def box5382_8_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram14_run8.bind (run row5382Orientation.signs 8 0xa153a392a1925192a1729132713293212130321095a73296))).map Grid.toRows)
private def box5382_8_gram14_run16 : Option (Grid 12) := box5382_8_gram14_run16Rows.map Grid.ofRows
private theorem box5382_8_gram14_run16_eq : (box5382_8_gram14_run8.bind (run row5382Orientation.signs 8 0xa153a392a1925192a1729132713293212130321095a73296)) = box5382_8_gram14_run16 := by decide +kernel

private def box5382_8_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram14_run16.bind (run row5382Orientation.signs 4 0xa153a392a1925192))).map Grid.toRows)
private def box5382_8_gram14_run24 : Option (Grid 12) := box5382_8_gram14_run24Rows.map Grid.ofRows
private theorem box5382_8_gram14_run24_eq : (box5382_8_gram14_run16.bind (run row5382Orientation.signs 4 0xa153a392a1925192)) = box5382_8_gram14_run24 := by decide +kernel

private theorem box5382_8_gram14_run : box5382_8_gram12_right.bind (run row5382Orientation.signs 28 0xa153a392a1925192a1729132713293212130321095a73296937697a59184a173816298327130213095a73296a37693768276a67597637063) = box5382_8_gram14_run24 :=
  run_from_eq row5382Orientation.signs 8 20 0xa153a392a1925192a1729132713293212130321095a73296937697a59184a173816298327130213095a73296a37693768276a67597637063 box5382_8_gram14_run0_eq (run_from_eq row5382Orientation.signs 8 12 0xa153a392a1925192a1729132713293212130321095a73296937697a59184a1738162983271302130 box5382_8_gram14_run8_eq (run_from_eq row5382Orientation.signs 8 4 0xa153a392a1925192a1729132713293212130321095a73296 box5382_8_gram14_run16_eq (box5382_8_gram14_run24_eq)))

def box5382_8_gram14 : Tree 12 := .close 28 0xa153a392a1925192a1729132713293212130321095a73296937697a59184a173816298327130213095a73296a37693768276a67597637063
private theorem box5382_8_gram14_checked : box5382_8_gram14.checkToFrom row5382Orientation.signs (fun _ => false) box5382_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box5382_8_gram14_run (by decide +kernel)

def box5382_8_gram12 : Tree 12 := .split 2 0xa2b5b265 6 7 (121019433272262) box5382_8_gram13 box5382_8_gram14
private theorem box5382_8_gram12_checked : box5382_8_gram12.checkToFrom row5382Orientation.signs (fun _ => false) box5382_8_gram11_left = true :=
  Tree.checkToFrom_split_eq box5382_8_gram12_run box5382_8_gram12_left_eq box5382_8_gram12_right_eq box5382_8_gram13_checked box5382_8_gram14_checked

private def box5382_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram11_right.bind (run row5382Orientation.signs 8 0xb031b370b130b075b365b1655062b152b05251605120b675b265b07351637063506360535062))).map Grid.toRows)
private def box5382_8_gram15_run0 : Option (Grid 12) := box5382_8_gram15_run0Rows.map Grid.ofRows
private theorem box5382_8_gram15_run0_eq : (box5382_8_gram11_right.bind (run row5382Orientation.signs 8 0xb031b370b130b075b365b1655062b152b05251605120b675b265b07351637063506360535062)) = box5382_8_gram15_run0 := by decide +kernel

private def box5382_8_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram15_run0.bind (run row5382Orientation.signs 8 0xb031b370b130b075b365b1655062b152b05251605120))).map Grid.toRows)
private def box5382_8_gram15_run8 : Option (Grid 12) := box5382_8_gram15_run8Rows.map Grid.ofRows
private theorem box5382_8_gram15_run8_eq : (box5382_8_gram15_run0.bind (run row5382Orientation.signs 8 0xb031b370b130b075b365b1655062b152b05251605120)) = box5382_8_gram15_run8 := by decide +kernel

private def box5382_8_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram15_run8.bind (run row5382Orientation.signs 3 0xb031b370b130))).map Grid.toRows)
private def box5382_8_gram15_run16 : Option (Grid 12) := box5382_8_gram15_run16Rows.map Grid.ofRows
private theorem box5382_8_gram15_run16_eq : (box5382_8_gram15_run8.bind (run row5382Orientation.signs 3 0xb031b370b130)) = box5382_8_gram15_run16 := by decide +kernel

private theorem box5382_8_gram15_run : box5382_8_gram11_right.bind (run row5382Orientation.signs 19 0xb031b370b130b075b365b1655062b152b05251605120b675b265b07351637063506360535062) = box5382_8_gram15_run16 :=
  run_from_eq row5382Orientation.signs 8 11 0xb031b370b130b075b365b1655062b152b05251605120b675b265b07351637063506360535062 box5382_8_gram15_run0_eq (run_from_eq row5382Orientation.signs 8 3 0xb031b370b130b075b365b1655062b152b05251605120 box5382_8_gram15_run8_eq (box5382_8_gram15_run16_eq))

def box5382_8_gram15 : Tree 12 := .close 19 0xb031b370b130b075b365b1655062b152b05251605120b675b265b07351637063506360535062
private theorem box5382_8_gram15_checked : box5382_8_gram15.checkToFrom row5382Orientation.signs (fun _ => false) box5382_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box5382_8_gram15_run (by decide +kernel)

def box5382_8_gram11 : Tree 12 := .split 3 0x97a595a797a5 5 6 (44971949191830) box5382_8_gram12 box5382_8_gram15
private theorem box5382_8_gram11_checked : box5382_8_gram11.checkToFrom row5382Orientation.signs (fun _ => false) box5382_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box5382_8_gram11_run box5382_8_gram11_left_eq box5382_8_gram11_right_eq box5382_8_gram12_checked box5382_8_gram15_checked

private def box5382_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram10_right.bind (run row5382Orientation.signs 8 0x9321213032103296937676b597a5918481629832213095a765a797a6329693768276a6b597a5b675a6739763))).map Grid.toRows)
private def box5382_8_gram16_run0 : Option (Grid 12) := box5382_8_gram16_run0Rows.map Grid.ofRows
private theorem box5382_8_gram16_run0_eq : (box5382_8_gram10_right.bind (run row5382Orientation.signs 8 0x9321213032103296937676b597a5918481629832213095a765a797a6329693768276a6b597a5b675a6739763)) = box5382_8_gram16_run0 := by decide +kernel

private def box5382_8_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram16_run0.bind (run row5382Orientation.signs 8 0x9321213032103296937676b597a5918481629832213095a765a797a6))).map Grid.toRows)
private def box5382_8_gram16_run8 : Option (Grid 12) := box5382_8_gram16_run8Rows.map Grid.ofRows
private theorem box5382_8_gram16_run8_eq : (box5382_8_gram16_run0.bind (run row5382Orientation.signs 8 0x9321213032103296937676b597a5918481629832213095a765a797a6)) = box5382_8_gram16_run8 := by decide +kernel

private def box5382_8_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram16_run8.bind (run row5382Orientation.signs 6 0x9321213032103296937676b5))).map Grid.toRows)
private def box5382_8_gram16_run16 : Option (Grid 12) := box5382_8_gram16_run16Rows.map Grid.ofRows
private theorem box5382_8_gram16_run16_eq : (box5382_8_gram16_run8.bind (run row5382Orientation.signs 6 0x9321213032103296937676b5)) = box5382_8_gram16_run16 := by decide +kernel

private theorem box5382_8_gram16_run : box5382_8_gram10_right.bind (run row5382Orientation.signs 22 0x9321213032103296937676b597a5918481629832213095a765a797a6329693768276a6b597a5b675a6739763) = box5382_8_gram16_run16 :=
  run_from_eq row5382Orientation.signs 8 14 0x9321213032103296937676b597a5918481629832213095a765a797a6329693768276a6b597a5b675a6739763 box5382_8_gram16_run0_eq (run_from_eq row5382Orientation.signs 8 6 0x9321213032103296937676b597a5918481629832213095a765a797a6 box5382_8_gram16_run8_eq (box5382_8_gram16_run16_eq))

def box5382_8_gram16 : Tree 12 := .close 22 0x9321213032103296937676b597a5918481629832213095a765a797a6329693768276a6b597a5b675a6739763
private theorem box5382_8_gram16_checked : box5382_8_gram16.checkToFrom row5382Orientation.signs (fun _ => false) box5382_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box5382_8_gram16_run (by decide +kernel)

def box5382_8_gram10 : Tree 12 := .split 7 0x95a797a595a797a595a776b55063 6 7 (137040068575546) box5382_8_gram11 box5382_8_gram16
private theorem box5382_8_gram10_checked : box5382_8_gram10.checkToFrom row5382Orientation.signs (fun _ => false) box5382_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box5382_8_gram10_run box5382_8_gram10_left_eq box5382_8_gram10_right_eq box5382_8_gram11_checked box5382_8_gram16_checked

private def box5382_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram9_right.bind (run row5382Orientation.signs 8 0x70b5b075b07370636053b05265a776b5b2655062))).map Grid.toRows)
private def box5382_8_gram17_run0 : Option (Grid 12) := box5382_8_gram17_run0Rows.map Grid.ofRows
private theorem box5382_8_gram17_run0_eq : (box5382_8_gram9_right.bind (run row5382Orientation.signs 8 0x70b5b075b07370636053b05265a776b5b2655062)) = box5382_8_gram17_run0 := by decide +kernel

private def box5382_8_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram17_run0.bind (run row5382Orientation.signs 2 0x70b5b075))).map Grid.toRows)
private def box5382_8_gram17_run8 : Option (Grid 12) := box5382_8_gram17_run8Rows.map Grid.ofRows
private theorem box5382_8_gram17_run8_eq : (box5382_8_gram17_run0.bind (run row5382Orientation.signs 2 0x70b5b075)) = box5382_8_gram17_run8 := by decide +kernel

private theorem box5382_8_gram17_run : box5382_8_gram9_right.bind (run row5382Orientation.signs 10 0x70b5b075b07370636053b05265a776b5b2655062) = box5382_8_gram17_run8 :=
  run_from_eq row5382Orientation.signs 8 2 0x70b5b075b07370636053b05265a776b5b2655062 box5382_8_gram17_run0_eq (box5382_8_gram17_run8_eq)

def box5382_8_gram17 : Tree 12 := .close 10 0x70b5b075b07370636053b05265a776b5b2655062
private theorem box5382_8_gram17_checked : box5382_8_gram17.checkToFrom row5382Orientation.signs (fun _ => false) box5382_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box5382_8_gram17_run (by decide +kernel)

def box5382_8_gram9 : Tree 12 := .split 6 0xa673a3b7b6a7b38797638762 5 6 (67712863985569) box5382_8_gram10 box5382_8_gram17
private theorem box5382_8_gram9_checked : box5382_8_gram9.checkToFrom row5382Orientation.signs (fun _ => false) box5382_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box5382_8_gram9_run box5382_8_gram9_left_eq box5382_8_gram9_right_eq box5382_8_gram10_checked box5382_8_gram17_checked

def box5382_8_gram1 : Tree 12 := .split 15 0x9362603232102130321032612130321032612130321076b5326121303210 6 7 (104998797968979) box5382_8_gram2 box5382_8_gram9
private theorem box5382_8_gram1_checked : box5382_8_gram1.checkToFrom row5382Orientation.signs (fun _ => false) box5382_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box5382_8_gram1_run box5382_8_gram1_left_eq box5382_8_gram1_right_eq box5382_8_gram2_checked box5382_8_gram9_checked

private def box5382_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram0_right.bind (run row5382Orientation.signs 8 0xa095a0759075976590635062a05260329561321065a776b597a5a29593659563516250626052603221303210))).map Grid.toRows)
private def box5382_8_gram18_run0 : Option (Grid 12) := box5382_8_gram18_run0Rows.map Grid.ofRows
private theorem box5382_8_gram18_run0_eq : (box5382_8_gram0_right.bind (run row5382Orientation.signs 8 0xa095a0759075976590635062a05260329561321065a776b597a5a29593659563516250626052603221303210)) = box5382_8_gram18_run0 := by decide +kernel

private def box5382_8_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram18_run0.bind (run row5382Orientation.signs 8 0xa095a0759075976590635062a05260329561321065a776b597a5a295))).map Grid.toRows)
private def box5382_8_gram18_run8 : Option (Grid 12) := box5382_8_gram18_run8Rows.map Grid.ofRows
private theorem box5382_8_gram18_run8_eq : (box5382_8_gram18_run0.bind (run row5382Orientation.signs 8 0xa095a0759075976590635062a05260329561321065a776b597a5a295)) = box5382_8_gram18_run8 := by decide +kernel

private def box5382_8_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5382_8_gram18_run8.bind (run row5382Orientation.signs 6 0xa095a0759075976590635062))).map Grid.toRows)
private def box5382_8_gram18_run16 : Option (Grid 12) := box5382_8_gram18_run16Rows.map Grid.ofRows
private theorem box5382_8_gram18_run16_eq : (box5382_8_gram18_run8.bind (run row5382Orientation.signs 6 0xa095a0759075976590635062)) = box5382_8_gram18_run16 := by decide +kernel

private theorem box5382_8_gram18_run : box5382_8_gram0_right.bind (run row5382Orientation.signs 22 0xa095a0759075976590635062a05260329561321065a776b597a5a29593659563516250626052603221303210) = box5382_8_gram18_run16 :=
  run_from_eq row5382Orientation.signs 8 14 0xa095a0759075976590635062a05260329561321065a776b597a5a29593659563516250626052603221303210 box5382_8_gram18_run0_eq (run_from_eq row5382Orientation.signs 8 6 0xa095a0759075976590635062a05260329561321065a776b597a5a295 box5382_8_gram18_run8_eq (box5382_8_gram18_run16_eq))

def box5382_8_gram18 : Tree 12 := .close 22 0xa095a0759075976590635062a05260329561321065a776b597a5a29593659563516250626052603221303210
private theorem box5382_8_gram18_checked : box5382_8_gram18.checkToFrom row5382Orientation.signs (fun _ => false) box5382_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box5382_8_gram18_run (by decide +kernel)

def box5382_8_gram0 : Tree 12 := .split 11 0x326121303210a2953261213051636572326121303210 5 6 (113305408813951) box5382_8_gram1 box5382_8_gram18
private theorem box5382_8_gram0_checked : box5382_8_gram0.checkToFrom row5382Orientation.signs (fun _ => false) box5382_8_start = true :=
  Tree.checkToFrom_split_eq box5382_8_gram0_run box5382_8_gram0_left_eq box5382_8_gram0_right_eq box5382_8_gram1_checked box5382_8_gram18_checked

def box5382_8 : CoherenceTree 12 := .box box5382_8_gram0

theorem box5382_8_checked : box5382_8.withAngles row5382Pattern row5382Orientation.signs row5382Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5382Pattern) (s := row5382Orientation.signs) (cuts := row5382Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box5382_8_gram0)
    box5382_8_start_eq box5382_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
