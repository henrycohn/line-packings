module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11157Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11157 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11157_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11157Pattern row11157Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box11157_9_start : Option (Grid 12) := box11157_9_startRows.map Grid.ofRows
private theorem box11157_9_start_eq : (some (angleStart row11157Pattern row11157Cuts (207851678114774, 208221114021707))) = box11157_9_start := by decide +kernel

private def box11157_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_9_start.bind (run row11157Orientation.signs 6 0x95a895baa7b984a9b9a8a385))).map Grid.toRows)
private def box11157_9_gram0_run0 : Option (Grid 12) := box11157_9_gram0_run0Rows.map Grid.ofRows
private theorem box11157_9_gram0_run0_eq : (box11157_9_start.bind (run row11157Orientation.signs 6 0x95a895baa7b984a9b9a8a385)) = box11157_9_gram0_run0 := by decide +kernel

private theorem box11157_9_gram0_run : box11157_9_start.bind (run row11157Orientation.signs 6 0x95a895baa7b984a9b9a8a385) = box11157_9_gram0_run0 :=
  box11157_9_gram0_run0_eq

private def box11157_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_9_gram0_run0 0 0 4 8 (97796830076667) false).map Grid.toRows)
private def box11157_9_gram0_left : Option (Grid 12) := box11157_9_gram0_leftRows.map Grid.ofRows
private theorem box11157_9_gram0_left_eq : splitChild? row11157Orientation.signs box11157_9_gram0_run0 0 0 4 8 (97796830076667) false = box11157_9_gram0_left := by decide +kernel

private def box11157_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_9_gram0_run0 0 0 4 8 (97796830076667) true).map Grid.toRows)
private def box11157_9_gram0_right : Option (Grid 12) := box11157_9_gram0_rightRows.map Grid.ofRows
private theorem box11157_9_gram0_right_eq : splitChild? row11157Orientation.signs box11157_9_gram0_run0 0 0 4 8 (97796830076667) true = box11157_9_gram0_right := by decide +kernel

private theorem box11157_9_gram1_run : box11157_9_gram0_left.bind (run row11157Orientation.signs 0 0x0) = box11157_9_gram0_left :=
  run_from_zero row11157Orientation.signs 0 box11157_9_gram0_left

private def box11157_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_9_gram0_left 0 0 4 8 (61646400240882) false).map Grid.toRows)
private def box11157_9_gram1_left : Option (Grid 12) := box11157_9_gram1_leftRows.map Grid.ofRows
private theorem box11157_9_gram1_left_eq : splitChild? row11157Orientation.signs box11157_9_gram0_left 0 0 4 8 (61646400240882) false = box11157_9_gram1_left := by decide +kernel

private def box11157_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_9_gram0_left 0 0 4 8 (61646400240882) true).map Grid.toRows)
private def box11157_9_gram1_right : Option (Grid 12) := box11157_9_gram1_rightRows.map Grid.ofRows
private theorem box11157_9_gram1_right_eq : splitChild? row11157Orientation.signs box11157_9_gram0_left 0 0 4 8 (61646400240882) true = box11157_9_gram1_right := by decide +kernel

private def box11157_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_9_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498))).map Grid.toRows)
private def box11157_9_gram2_run0 : Option (Grid 12) := box11157_9_gram2_run0Rows.map Grid.ofRows
private theorem box11157_9_gram2_run0_eq : (box11157_9_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498)) = box11157_9_gram2_run0 := by decide +kernel

private theorem box11157_9_gram2_run : box11157_9_gram1_left.bind (run row11157Orientation.signs 5 0xb4a8b4a5b48554a85498) = box11157_9_gram2_run0 :=
  box11157_9_gram2_run0_eq

def box11157_9_gram2 : Tree 12 := .close 5 0xb4a8b4a5b48554a85498
private theorem box11157_9_gram2_checked : box11157_9_gram2.checkToFrom row11157Orientation.signs (fun _ => false) box11157_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box11157_9_gram2_run (by decide +kernel)

private def box11157_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_9_gram1_right.bind (run row11157Orientation.signs 3 0xb6a8a6848694))).map Grid.toRows)
private def box11157_9_gram3_run0 : Option (Grid 12) := box11157_9_gram3_run0Rows.map Grid.ofRows
private theorem box11157_9_gram3_run0_eq : (box11157_9_gram1_right.bind (run row11157Orientation.signs 3 0xb6a8a6848694)) = box11157_9_gram3_run0 := by decide +kernel

private theorem box11157_9_gram3_run : box11157_9_gram1_right.bind (run row11157Orientation.signs 3 0xb6a8a6848694) = box11157_9_gram3_run0 :=
  box11157_9_gram3_run0_eq

private def box11157_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_9_gram3_run0 0 0 4 8 (79721615158774) false).map Grid.toRows)
private def box11157_9_gram3_left : Option (Grid 12) := box11157_9_gram3_leftRows.map Grid.ofRows
private theorem box11157_9_gram3_left_eq : splitChild? row11157Orientation.signs box11157_9_gram3_run0 0 0 4 8 (79721615158774) false = box11157_9_gram3_left := by decide +kernel

private def box11157_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11157Orientation.signs box11157_9_gram3_run0 0 0 4 8 (79721615158774) true).map Grid.toRows)
private def box11157_9_gram3_right : Option (Grid 12) := box11157_9_gram3_rightRows.map Grid.ofRows
private theorem box11157_9_gram3_right_eq : splitChild? row11157Orientation.signs box11157_9_gram3_run0 0 0 4 8 (79721615158774) true = box11157_9_gram3_right := by decide +kernel

private def box11157_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_9_gram3_left.bind (run row11157Orientation.signs 5 0xb5a454bab4a8b4a6a684))).map Grid.toRows)
private def box11157_9_gram4_run0 : Option (Grid 12) := box11157_9_gram4_run0Rows.map Grid.ofRows
private theorem box11157_9_gram4_run0_eq : (box11157_9_gram3_left.bind (run row11157Orientation.signs 5 0xb5a454bab4a8b4a6a684)) = box11157_9_gram4_run0 := by decide +kernel

private theorem box11157_9_gram4_run : box11157_9_gram3_left.bind (run row11157Orientation.signs 5 0xb5a454bab4a8b4a6a684) = box11157_9_gram4_run0 :=
  box11157_9_gram4_run0_eq

def box11157_9_gram4 : Tree 12 := .close 5 0xb5a454bab4a8b4a6a684
private theorem box11157_9_gram4_checked : box11157_9_gram4.checkToFrom row11157Orientation.signs (fun _ => false) box11157_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box11157_9_gram4_run (by decide +kernel)

private def box11157_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_9_gram3_right.bind (run row11157Orientation.signs 24 0xb176b1a461a4b694a684a17484baa7b974b9b4a897a6a176b4a5b4857465a6846584a7b9b9a865a854a854868694a984))).map Grid.toRows)
private def box11157_9_gram5_run0 : Option (Grid 12) := box11157_9_gram5_run0Rows.map Grid.ofRows
private theorem box11157_9_gram5_run0_eq : (box11157_9_gram3_right.bind (run row11157Orientation.signs 24 0xb176b1a461a4b694a684a17484baa7b974b9b4a897a6a176b4a5b4857465a6846584a7b9b9a865a854a854868694a984)) = box11157_9_gram5_run0 := by decide +kernel

private theorem box11157_9_gram5_run : box11157_9_gram3_right.bind (run row11157Orientation.signs 24 0xb176b1a461a4b694a684a17484baa7b974b9b4a897a6a176b4a5b4857465a6846584a7b9b9a865a854a854868694a984) = box11157_9_gram5_run0 :=
  box11157_9_gram5_run0_eq

def box11157_9_gram5 : Tree 12 := .close 24 0xb176b1a461a4b694a684a17484baa7b974b9b4a897a6a176b4a5b4857465a6846584a7b9b9a865a854a854868694a984
private theorem box11157_9_gram5_checked : box11157_9_gram5.checkToFrom row11157Orientation.signs (fun _ => false) box11157_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box11157_9_gram5_run (by decide +kernel)

def box11157_9_gram3 : Tree 12 := .split 3 0xb6a8a6848694 4 8 (79721615158774) box11157_9_gram4 box11157_9_gram5
private theorem box11157_9_gram3_checked : box11157_9_gram3.checkToFrom row11157Orientation.signs (fun _ => false) box11157_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box11157_9_gram3_run box11157_9_gram3_left_eq box11157_9_gram3_right_eq box11157_9_gram4_checked box11157_9_gram5_checked

def box11157_9_gram1 : Tree 12 := .split 0 0x0 4 8 (61646400240882) box11157_9_gram2 box11157_9_gram3
private theorem box11157_9_gram1_checked : box11157_9_gram1.checkToFrom row11157Orientation.signs (fun _ => false) box11157_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box11157_9_gram1_run box11157_9_gram1_left_eq box11157_9_gram1_right_eq box11157_9_gram2_checked box11157_9_gram3_checked

private def box11157_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_9_gram0_right.bind (run row11157Orientation.signs 32 0x312021b932b8b9a8b3a8a386b176b3a5b685b2856375b1a48694b194a984a684658491849264826482548163a3414310b4a8a19784964386b4856375869465849184403154a88496548643864286637543658694658463a8849686948496928586948254))).map Grid.toRows)
private def box11157_9_gram6_run0 : Option (Grid 12) := box11157_9_gram6_run0Rows.map Grid.ofRows
private theorem box11157_9_gram6_run0_eq : (box11157_9_gram0_right.bind (run row11157Orientation.signs 32 0x312021b932b8b9a8b3a8a386b176b3a5b685b2856375b1a48694b194a984a684658491849264826482548163a3414310b4a8a19784964386b4856375869465849184403154a88496548643864286637543658694658463a8849686948496928586948254)) = box11157_9_gram6_run0 := by decide +kernel

private def box11157_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11157_9_gram6_run0.bind (run row11157Orientation.signs 18 0x312021b932b8b9a8b3a8a386b176b3a5b685b2856375b1a48694b194a984a68465849184))).map Grid.toRows)
private def box11157_9_gram6_run32 : Option (Grid 12) := box11157_9_gram6_run32Rows.map Grid.ofRows
private theorem box11157_9_gram6_run32_eq : (box11157_9_gram6_run0.bind (run row11157Orientation.signs 18 0x312021b932b8b9a8b3a8a386b176b3a5b685b2856375b1a48694b194a984a68465849184)) = box11157_9_gram6_run32 := by decide +kernel

private theorem box11157_9_gram6_run : box11157_9_gram0_right.bind (run row11157Orientation.signs 50 0x312021b932b8b9a8b3a8a386b176b3a5b685b2856375b1a48694b194a984a684658491849264826482548163a3414310b4a8a19784964386b4856375869465849184403154a88496548643864286637543658694658463a8849686948496928586948254) = box11157_9_gram6_run32 :=
  run_from_eq row11157Orientation.signs 32 18 0x312021b932b8b9a8b3a8a386b176b3a5b685b2856375b1a48694b194a984a684658491849264826482548163a3414310b4a8a19784964386b4856375869465849184403154a88496548643864286637543658694658463a8849686948496928586948254 box11157_9_gram6_run0_eq (box11157_9_gram6_run32_eq)

def box11157_9_gram6 : Tree 12 := .close 50 0x312021b932b8b9a8b3a8a386b176b3a5b685b2856375b1a48694b194a984a684658491849264826482548163a3414310b4a8a19784964386b4856375869465849184403154a88496548643864286637543658694658463a8849686948496928586948254
private theorem box11157_9_gram6_checked : box11157_9_gram6.checkToFrom row11157Orientation.signs (fun _ => false) box11157_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box11157_9_gram6_run (by decide +kernel)

def box11157_9_gram0 : Tree 12 := .split 6 0x95a895baa7b984a9b9a8a385 4 8 (97796830076667) box11157_9_gram1 box11157_9_gram6
private theorem box11157_9_gram0_checked : box11157_9_gram0.checkToFrom row11157Orientation.signs (fun _ => false) box11157_9_start = true :=
  Tree.checkToFrom_split_eq box11157_9_gram0_run box11157_9_gram0_left_eq box11157_9_gram0_right_eq box11157_9_gram1_checked box11157_9_gram6_checked

def box11157_9 : CoherenceTree 12 := .box box11157_9_gram0

theorem box11157_9_checked : box11157_9.withAngles row11157Pattern row11157Orientation.signs row11157Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11157Pattern) (s := row11157Orientation.signs) (cuts := row11157Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box11157_9_gram0)
    box11157_9_start_eq box11157_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
