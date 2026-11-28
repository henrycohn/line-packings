module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11157 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11157_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11157Pattern row11157Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box11157_5_start : Option (Grid 12) := box11157_5_startRows.map Grid.ofRows
private theorem box11157_5_start_eq : (some (angleStart row11157Pattern row11157Cuts (206373934487043, 206743370393976))) = box11157_5_start := by decide +kernel

private def box11157_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_5_start.bind (run row11157Orientation.signs 6 0x95a895baa7b984a9b9a8a385))).map Grid.toRows)
private def box11157_5_gram0_run0 : Option (Grid 12) := box11157_5_gram0_run0Rows.map Grid.ofRows
private theorem box11157_5_gram0_run0_eq : (box11157_5_start.bind (run row11157Orientation.signs 6 0x95a895baa7b984a9b9a8a385)) = box11157_5_gram0_run0 := by decide +kernel

private theorem box11157_5_gram0_run : box11157_5_start.bind (run row11157Orientation.signs 6 0x95a895baa7b984a9b9a8a385) = box11157_5_gram0_run0 :=
  box11157_5_gram0_run0_eq

private def box11157_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_5_gram0_run0 0 0 4 8 (97716260934052) false).map Grid.toRows)
private def box11157_5_gram0_left : Option (Grid 12) := box11157_5_gram0_leftRows.map Grid.ofRows
private theorem box11157_5_gram0_left_eq : splitChild? row11157Orientation.signs box11157_5_gram0_run0 0 0 4 8 (97716260934052) false = box11157_5_gram0_left := by decide +kernel

private def box11157_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_5_gram0_run0 0 0 4 8 (97716260934052) true).map Grid.toRows)
private def box11157_5_gram0_right : Option (Grid 12) := box11157_5_gram0_rightRows.map Grid.ofRows
private theorem box11157_5_gram0_right_eq : splitChild? row11157Orientation.signs box11157_5_gram0_run0 0 0 4 8 (97716260934052) true = box11157_5_gram0_right := by decide +kernel

private theorem box11157_5_gram1_run : box11157_5_gram0_left.bind (run row11157Orientation.signs 0 0x0) = box11157_5_gram0_left :=
  run_from_zero row11157Orientation.signs 0 box11157_5_gram0_left

private def box11157_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_5_gram0_left 0 0 4 8 (59431431203416) false).map Grid.toRows)
private def box11157_5_gram1_left : Option (Grid 12) := box11157_5_gram1_leftRows.map Grid.ofRows
private theorem box11157_5_gram1_left_eq : splitChild? row11157Orientation.signs box11157_5_gram0_left 0 0 4 8 (59431431203416) false = box11157_5_gram1_left := by decide +kernel

private def box11157_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_5_gram0_left 0 0 4 8 (59431431203416) true).map Grid.toRows)
private def box11157_5_gram1_right : Option (Grid 12) := box11157_5_gram1_rightRows.map Grid.ofRows
private theorem box11157_5_gram1_right_eq : splitChild? row11157Orientation.signs box11157_5_gram0_left 0 0 4 8 (59431431203416) true = box11157_5_gram1_right := by decide +kernel

private def box11157_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_5_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498))).map Grid.toRows)
private def box11157_5_gram2_run0 : Option (Grid 12) := box11157_5_gram2_run0Rows.map Grid.ofRows
private theorem box11157_5_gram2_run0_eq : (box11157_5_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498)) = box11157_5_gram2_run0 := by decide +kernel

private theorem box11157_5_gram2_run : box11157_5_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498) = box11157_5_gram2_run0 :=
  box11157_5_gram2_run0_eq

def box11157_5_gram2 : Tree 12 := .close 5 0xb4a8b4a5b48554a85498
private theorem box11157_5_gram2_checked : box11157_5_gram2.checkToFrom row11157Orientation.signs (fun _ => false) box11157_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box11157_5_gram2_run (by decide +kernel)

private def box11157_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_5_gram1_right.bind (run row11157Orientation.signs 15 0xb64161b7b176b1a4b694b142b6a8b4a8a197b4a5b485a68454a854988694))).map Grid.toRows)
private def box11157_5_gram3_run0 : Option (Grid 12) := box11157_5_gram3_run0Rows.map Grid.ofRows
private theorem box11157_5_gram3_run0_eq : (box11157_5_gram1_right.bind (run row11157Orientation.signs 15 0xb64161b7b176b1a4b694b142b6a8b4a8a197b4a5b485a68454a854988694)) = box11157_5_gram3_run0 := by decide +kernel

private theorem box11157_5_gram3_run : box11157_5_gram1_right.bind (run row11157Orientation.signs 15 0xb64161b7b176b1a4b694b142b6a8b4a8a197b4a5b485a68454a854988694) = box11157_5_gram3_run0 :=
  box11157_5_gram3_run0_eq

def box11157_5_gram3 : Tree 12 := .close 15 0xb64161b7b176b1a4b694b142b6a8b4a8a197b4a5b485a68454a854988694
private theorem box11157_5_gram3_checked : box11157_5_gram3.checkToFrom row11157Orientation.signs (fun _ => false) box11157_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box11157_5_gram3_run (by decide +kernel)

def box11157_5_gram1 : Tree 12 := .split 0 0x0 4 8 (59431431203416) box11157_5_gram2 box11157_5_gram3
private theorem box11157_5_gram1_checked : box11157_5_gram1.checkToFrom row11157Orientation.signs (fun _ => false) box11157_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box11157_5_gram1_run box11157_5_gram1_left_eq box11157_5_gram1_right_eq box11157_5_gram2_checked box11157_5_gram3_checked

private def box11157_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_5_gram0_right.bind (run row11157Orientation.signs 32 0x21baa1b921b9b1a9b9a891a7b186b176b2a5b685a285b1a461a48694a984a68465849284a1849184a25482548163214054a8a19781a68496a68563758694a98465849184402163a88496548642868694849686948254))).map Grid.toRows)
private def box11157_5_gram4_run0 : Option (Grid 12) := box11157_5_gram4_run0Rows.map Grid.ofRows
private theorem box11157_5_gram4_run0_eq : (box11157_5_gram0_right.bind (run row11157Orientation.signs 32 0x21baa1b921b9b1a9b9a891a7b186b176b2a5b685a285b1a461a48694a984a68465849284a1849184a25482548163214054a8a19781a68496a68563758694a98465849184402163a88496548642868694849686948254)) = box11157_5_gram4_run0 := by decide +kernel

private def box11157_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_5_gram4_run0.bind (run row11157Orientation.signs 11 0x21baa1b921b9b1a9b9a891a7b186b176b2a5b685a285))).map Grid.toRows)
private def box11157_5_gram4_run32 : Option (Grid 12) := box11157_5_gram4_run32Rows.map Grid.ofRows
private theorem box11157_5_gram4_run32_eq : (box11157_5_gram4_run0.bind (run row11157Orientation.signs 11 0x21baa1b921b9b1a9b9a891a7b186b176b2a5b685a285)) = box11157_5_gram4_run32 := by decide +kernel

private theorem box11157_5_gram4_run : box11157_5_gram0_right.bind (run row11157Orientation.signs 43 0x21baa1b921b9b1a9b9a891a7b186b176b2a5b685a285b1a461a48694a984a68465849284a1849184a25482548163214054a8a19781a68496a68563758694a98465849184402163a88496548642868694849686948254) = box11157_5_gram4_run32 :=
  run_from_eq row11157Orientation.signs 32 11 0x21baa1b921b9b1a9b9a891a7b186b176b2a5b685a285b1a461a48694a984a68465849284a1849184a25482548163214054a8a19781a68496a68563758694a98465849184402163a88496548642868694849686948254 box11157_5_gram4_run0_eq (box11157_5_gram4_run32_eq)

def box11157_5_gram4 : Tree 12 := .close 43 0x21baa1b921b9b1a9b9a891a7b186b176b2a5b685a285b1a461a48694a984a68465849284a1849184a25482548163214054a8a19781a68496a68563758694a98465849184402163a88496548642868694849686948254
private theorem box11157_5_gram4_checked : box11157_5_gram4.checkToFrom row11157Orientation.signs (fun _ => false) box11157_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box11157_5_gram4_run (by decide +kernel)

def box11157_5_gram0 : Tree 12 := .split 6 0x95a895baa7b984a9b9a8a385 4 8 (97716260934052) box11157_5_gram1 box11157_5_gram4
private theorem box11157_5_gram0_checked : box11157_5_gram0.checkToFrom row11157Orientation.signs (fun _ => false) box11157_5_start = true :=
  Tree.checkToFrom_split_eq box11157_5_gram0_run box11157_5_gram0_left_eq box11157_5_gram0_right_eq box11157_5_gram1_checked box11157_5_gram4_checked

def box11157_5 : CoherenceTree 12 := .box box11157_5_gram0

theorem box11157_5_checked : box11157_5.withAngles row11157Pattern row11157Orientation.signs row11157Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11157Pattern) (s := row11157Orientation.signs) (cuts := row11157Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box11157_5_gram0)
    box11157_5_start_eq box11157_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
