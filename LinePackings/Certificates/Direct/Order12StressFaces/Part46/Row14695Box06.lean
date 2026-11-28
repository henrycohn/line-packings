module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part46.Row14695Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part46.Row14695Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14695 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14695_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14695Pattern row14695Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box14695_6_start : Option (Grid 12) := box14695_6_startRows.map Grid.ofRows
private theorem box14695_6_start_eq : (some (angleStart row14695Pattern row14695Cuts (206004498580110, 206373934487043))) = box14695_6_start := by decide +kernel

private def box14695_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_6_start.bind (run row14695Orientation.signs 7 0xa584a69784a54253403132607230))).map Grid.toRows)
private def box14695_6_gram0_run0 : Option (Grid 12) := box14695_6_gram0_run0Rows.map Grid.ofRows
private theorem box14695_6_gram0_run0_eq : (box14695_6_start.bind (run row14695Orientation.signs 7 0xa584a69784a54253403132607230)) = box14695_6_gram0_run0 := by decide +kernel

private theorem box14695_6_gram0_run : box14695_6_start.bind (run row14695Orientation.signs 7 0xa584a69784a54253403132607230) = box14695_6_gram0_run0 :=
  box14695_6_gram0_run0_eq

private def box14695_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_6_gram0_run0 0 0 2 9 (-113219021286511) false).map Grid.toRows)
private def box14695_6_gram0_left : Option (Grid 12) := box14695_6_gram0_leftRows.map Grid.ofRows
private theorem box14695_6_gram0_left_eq : splitChild? row14695Orientation.signs box14695_6_gram0_run0 0 0 2 9 (-113219021286511) false = box14695_6_gram0_left := by decide +kernel

private def box14695_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_6_gram0_run0 0 0 2 9 (-113219021286511) true).map Grid.toRows)
private def box14695_6_gram0_right : Option (Grid 12) := box14695_6_gram0_rightRows.map Grid.ofRows
private theorem box14695_6_gram0_right_eq : splitChild? row14695Orientation.signs box14695_6_gram0_run0 0 0 2 9 (-113219021286511) true = box14695_6_gram0_right := by decide +kernel

private def box14695_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_6_gram0_left.bind (run row14695Orientation.signs 2 0xa2973290))).map Grid.toRows)
private def box14695_6_gram1_run0 : Option (Grid 12) := box14695_6_gram1_run0Rows.map Grid.ofRows
private theorem box14695_6_gram1_run0_eq : (box14695_6_gram0_left.bind (run row14695Orientation.signs 2 0xa2973290)) = box14695_6_gram1_run0 := by decide +kernel

private theorem box14695_6_gram1_run : box14695_6_gram0_left.bind (run row14695Orientation.signs 2 0xa2973290) = box14695_6_gram1_run0 :=
  box14695_6_gram1_run0_eq

private def box14695_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_6_gram1_run0 0 0 2 3 (76303220445738) false).map Grid.toRows)
private def box14695_6_gram1_left : Option (Grid 12) := box14695_6_gram1_leftRows.map Grid.ofRows
private theorem box14695_6_gram1_left_eq : splitChild? row14695Orientation.signs box14695_6_gram1_run0 0 0 2 3 (76303220445738) false = box14695_6_gram1_left := by decide +kernel

private def box14695_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_6_gram1_run0 0 0 2 3 (76303220445738) true).map Grid.toRows)
private def box14695_6_gram1_right : Option (Grid 12) := box14695_6_gram1_rightRows.map Grid.ofRows
private theorem box14695_6_gram1_right_eq : splitChild? row14695Orientation.signs box14695_6_gram1_run0 0 0 2 3 (76303220445738) true = box14695_6_gram1_right := by decide +kernel

private theorem box14695_6_gram2_run : box14695_6_gram1_left.bind (run row14695Orientation.signs 0 0x0) = box14695_6_gram1_left :=
  run_from_zero row14695Orientation.signs 0 box14695_6_gram1_left

private def box14695_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_6_gram1_left 0 0 2 9 (-159796477886777) false).map Grid.toRows)
private def box14695_6_gram2_left : Option (Grid 12) := box14695_6_gram2_leftRows.map Grid.ofRows
private theorem box14695_6_gram2_left_eq : splitChild? row14695Orientation.signs box14695_6_gram1_left 0 0 2 9 (-159796477886777) false = box14695_6_gram2_left := by decide +kernel

private def box14695_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_6_gram1_left 0 0 2 9 (-159796477886777) true).map Grid.toRows)
private def box14695_6_gram2_right : Option (Grid 12) := box14695_6_gram2_rightRows.map Grid.ofRows
private theorem box14695_6_gram2_right_eq : splitChild? row14695Orientation.signs box14695_6_gram1_left 0 0 2 9 (-159796477886777) true = box14695_6_gram2_right := by decide +kernel

private def box14695_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_6_gram2_left.bind (run row14695Orientation.signs 11 0xa180a092a296a0546130759850986032759372939532))).map Grid.toRows)
private def box14695_6_gram3_run0 : Option (Grid 12) := box14695_6_gram3_run0Rows.map Grid.ofRows
private theorem box14695_6_gram3_run0_eq : (box14695_6_gram2_left.bind (run row14695Orientation.signs 11 0xa180a092a296a0546130759850986032759372939532)) = box14695_6_gram3_run0 := by decide +kernel

private theorem box14695_6_gram3_run : box14695_6_gram2_left.bind (run row14695Orientation.signs 11 0xa180a092a296a0546130759850986032759372939532) = box14695_6_gram3_run0 :=
  box14695_6_gram3_run0_eq

private def box14695_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_6_gram3_run0 0 0 2 3 (48166566152117) false).map Grid.toRows)
private def box14695_6_gram3_left : Option (Grid 12) := box14695_6_gram3_leftRows.map Grid.ofRows
private theorem box14695_6_gram3_left_eq : splitChild? row14695Orientation.signs box14695_6_gram3_run0 0 0 2 3 (48166566152117) false = box14695_6_gram3_left := by decide +kernel

private def box14695_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_6_gram3_run0 0 0 2 3 (48166566152117) true).map Grid.toRows)
private def box14695_6_gram3_right : Option (Grid 12) := box14695_6_gram3_rightRows.map Grid.ofRows
private theorem box14695_6_gram3_right_eq : splitChild? row14695Orientation.signs box14695_6_gram3_run0 0 0 2 3 (48166566152117) true = box14695_6_gram3_right := by decide +kernel

private def box14695_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_6_gram3_left.bind (run row14695Orientation.signs 32 0x82969286827386a28692a862863286a0a890a290a6803298a29682968692a632a08186a082a0a890a290a680a180a392a092a081a397a296a793a193a392a681a296a1866132618061a9a697869782737653653260322130))).map Grid.toRows)
private def box14695_6_gram4_run0 : Option (Grid 12) := box14695_6_gram4_run0Rows.map Grid.ofRows
private theorem box14695_6_gram4_run0_eq : (box14695_6_gram3_left.bind (run row14695Orientation.signs 32 0x82969286827386a28692a862863286a0a890a290a6803298a29682968692a632a08186a082a0a890a290a680a180a392a092a081a397a296a793a193a392a681a296a1866132618061a9a697869782737653653260322130)) = box14695_6_gram4_run0 := by decide +kernel

private def box14695_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_6_gram4_run0.bind (run row14695Orientation.signs 12 0x82969286827386a28692a862863286a0a890a290a6803298))).map Grid.toRows)
private def box14695_6_gram4_run32 : Option (Grid 12) := box14695_6_gram4_run32Rows.map Grid.ofRows
private theorem box14695_6_gram4_run32_eq : (box14695_6_gram4_run0.bind (run row14695Orientation.signs 12 0x82969286827386a28692a862863286a0a890a290a6803298)) = box14695_6_gram4_run32 := by decide +kernel

private theorem box14695_6_gram4_run : box14695_6_gram3_left.bind (run row14695Orientation.signs 44 0x82969286827386a28692a862863286a0a890a290a6803298a29682968692a632a08186a082a0a890a290a680a180a392a092a081a397a296a793a193a392a681a296a1866132618061a9a697869782737653653260322130) = box14695_6_gram4_run32 :=
  run_from_eq row14695Orientation.signs 32 12 0x82969286827386a28692a862863286a0a890a290a6803298a29682968692a632a08186a082a0a890a290a680a180a392a092a081a397a296a793a193a392a681a296a1866132618061a9a697869782737653653260322130 box14695_6_gram4_run0_eq (box14695_6_gram4_run32_eq)

def box14695_6_gram4 : Tree 12 := .close 44 0x82969286827386a28692a862863286a0a890a290a6803298a29682968692a632a08186a082a0a890a290a680a180a392a092a081a397a296a793a193a392a681a296a1866132618061a9a697869782737653653260322130
private theorem box14695_6_gram4_checked : box14695_6_gram4.checkToFrom row14695Orientation.signs (fun _ => false) box14695_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box14695_6_gram4_run (by decide +kernel)

private def box14695_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_6_gram3_right.bind (run row14695Orientation.signs 1 0x9032))).map Grid.toRows)
private def box14695_6_gram5_run0 : Option (Grid 12) := box14695_6_gram5_run0Rows.map Grid.ofRows
private theorem box14695_6_gram5_run0_eq : (box14695_6_gram3_right.bind (run row14695Orientation.signs 1 0x9032)) = box14695_6_gram5_run0 := by decide +kernel

private theorem box14695_6_gram5_run : box14695_6_gram3_right.bind (run row14695Orientation.signs 1 0x9032) = box14695_6_gram5_run0 :=
  box14695_6_gram5_run0_eq

def box14695_6_gram5 : Tree 12 := .close 1 0x9032
private theorem box14695_6_gram5_checked : box14695_6_gram5.checkToFrom row14695Orientation.signs (fun _ => false) box14695_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box14695_6_gram5_run (by decide +kernel)

def box14695_6_gram3 : Tree 12 := .split 11 0xa180a092a296a0546130759850986032759372939532 2 3 (48166566152117) box14695_6_gram4 box14695_6_gram5
private theorem box14695_6_gram3_checked : box14695_6_gram3.checkToFrom row14695Orientation.signs (fun _ => false) box14695_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box14695_6_gram3_run box14695_6_gram3_left_eq box14695_6_gram3_right_eq box14695_6_gram4_checked box14695_6_gram5_checked

private def box14695_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_6_gram2_right.bind (run row14695Orientation.signs 1 0xa296))).map Grid.toRows)
private def box14695_6_gram6_run0 : Option (Grid 12) := box14695_6_gram6_run0Rows.map Grid.ofRows
private theorem box14695_6_gram6_run0_eq : (box14695_6_gram2_right.bind (run row14695Orientation.signs 1 0xa296)) = box14695_6_gram6_run0 := by decide +kernel

private theorem box14695_6_gram6_run : box14695_6_gram2_right.bind (run row14695Orientation.signs 1 0xa296) = box14695_6_gram6_run0 :=
  box14695_6_gram6_run0_eq

private def box14695_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_6_gram6_run0 0 0 2 3 (48183664265858) false).map Grid.toRows)
private def box14695_6_gram6_left : Option (Grid 12) := box14695_6_gram6_leftRows.map Grid.ofRows
private theorem box14695_6_gram6_left_eq : splitChild? row14695Orientation.signs box14695_6_gram6_run0 0 0 2 3 (48183664265858) false = box14695_6_gram6_left := by decide +kernel

private def box14695_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_6_gram6_run0 0 0 2 3 (48183664265858) true).map Grid.toRows)
private def box14695_6_gram6_right : Option (Grid 12) := box14695_6_gram6_rightRows.map Grid.ofRows
private theorem box14695_6_gram6_right_eq : splitChild? row14695Orientation.signs box14695_6_gram6_run0 0 0 2 3 (48183664265858) true = box14695_6_gram6_right := by decide +kernel

private def box14695_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_6_gram6_left.bind (run row14695Orientation.signs 4 0x6130827360322130))).map Grid.toRows)
private def box14695_6_gram7_run0 : Option (Grid 12) := box14695_6_gram7_run0Rows.map Grid.ofRows
private theorem box14695_6_gram7_run0_eq : (box14695_6_gram6_left.bind (run row14695Orientation.signs 4 0x6130827360322130)) = box14695_6_gram7_run0 := by decide +kernel

private theorem box14695_6_gram7_run : box14695_6_gram6_left.bind (run row14695Orientation.signs 4 0x6130827360322130) = box14695_6_gram7_run0 :=
  box14695_6_gram7_run0_eq

private def box14695_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_6_gram7_run0 0 0 2 9 (-136507749586644) false).map Grid.toRows)
private def box14695_6_gram7_left : Option (Grid 12) := box14695_6_gram7_leftRows.map Grid.ofRows
private theorem box14695_6_gram7_left_eq : splitChild? row14695Orientation.signs box14695_6_gram7_run0 0 0 2 9 (-136507749586644) false = box14695_6_gram7_left := by decide +kernel

private def box14695_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_6_gram7_run0 0 0 2 9 (-136507749586644) true).map Grid.toRows)
private def box14695_6_gram7_right : Option (Grid 12) := box14695_6_gram7_rightRows.map Grid.ofRows
private theorem box14695_6_gram7_right_eq : splitChild? row14695Orientation.signs box14695_6_gram7_run0 0 0 2 9 (-136507749586644) true = box14695_6_gram7_right := by decide +kernel

private def box14695_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_6_gram7_left.bind (run row14695Orientation.signs 32 0xa062a231a031a321a680a1802130321060a921a8a397a296a793a6928692a392a092a081a031a821a2968273a632a132a281a397a297a2968296a79382937293a193a392))).map Grid.toRows)
private def box14695_6_gram8_run0 : Option (Grid 12) := box14695_6_gram8_run0Rows.map Grid.ofRows
private theorem box14695_6_gram8_run0_eq : (box14695_6_gram7_left.bind (run row14695Orientation.signs 32 0xa062a231a031a321a680a1802130321060a921a8a397a296a793a6928692a392a092a081a031a821a2968273a632a132a281a397a297a2968296a79382937293a193a392)) = box14695_6_gram8_run0 := by decide +kernel

private def box14695_6_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_6_gram8_run0.bind (run row14695Orientation.signs 2 0xa062a231))).map Grid.toRows)
private def box14695_6_gram8_run32 : Option (Grid 12) := box14695_6_gram8_run32Rows.map Grid.ofRows
private theorem box14695_6_gram8_run32_eq : (box14695_6_gram8_run0.bind (run row14695Orientation.signs 2 0xa062a231)) = box14695_6_gram8_run32 := by decide +kernel

private theorem box14695_6_gram8_run : box14695_6_gram7_left.bind (run row14695Orientation.signs 34 0xa062a231a031a321a680a1802130321060a921a8a397a296a793a6928692a392a092a081a031a821a2968273a632a132a281a397a297a2968296a79382937293a193a392) = box14695_6_gram8_run32 :=
  run_from_eq row14695Orientation.signs 32 2 0xa062a231a031a321a680a1802130321060a921a8a397a296a793a6928692a392a092a081a031a821a2968273a632a132a281a397a297a2968296a79382937293a193a392 box14695_6_gram8_run0_eq (box14695_6_gram8_run32_eq)

def box14695_6_gram8 : Tree 12 := .close 34 0xa062a231a031a321a680a1802130321060a921a8a397a296a793a6928692a392a092a081a031a821a2968273a632a132a281a397a297a2968296a79382937293a193a392
private theorem box14695_6_gram8_checked : box14695_6_gram8.checkToFrom row14695Orientation.signs (fun _ => false) box14695_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box14695_6_gram8_run (by decide +kernel)

private def box14695_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_6_gram7_right.bind (run row14695Orientation.signs 32 0xa154a5325132a321a290a18021a8a397a297a792a092a081a031a72121a8a397a296a193a792a392a681a29682736132a681618061a9a2977293a1938692a3927298a29682939132))).map Grid.toRows)
private def box14695_6_gram9_run0 : Option (Grid 12) := box14695_6_gram9_run0Rows.map Grid.ofRows
private theorem box14695_6_gram9_run0_eq : (box14695_6_gram7_right.bind (run row14695Orientation.signs 32 0xa154a5325132a321a290a18021a8a397a297a792a092a081a031a72121a8a397a296a193a792a392a681a29682736132a681618061a9a2977293a1938692a3927298a29682939132)) = box14695_6_gram9_run0 := by decide +kernel

private def box14695_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_6_gram9_run0.bind (run row14695Orientation.signs 4 0xa154a5325132a321))).map Grid.toRows)
private def box14695_6_gram9_run32 : Option (Grid 12) := box14695_6_gram9_run32Rows.map Grid.ofRows
private theorem box14695_6_gram9_run32_eq : (box14695_6_gram9_run0.bind (run row14695Orientation.signs 4 0xa154a5325132a321)) = box14695_6_gram9_run32 := by decide +kernel

private theorem box14695_6_gram9_run : box14695_6_gram7_right.bind (run row14695Orientation.signs 36 0xa154a5325132a321a290a18021a8a397a297a792a092a081a031a72121a8a397a296a193a792a392a681a29682736132a681618061a9a2977293a1938692a3927298a29682939132) = box14695_6_gram9_run32 :=
  run_from_eq row14695Orientation.signs 32 4 0xa154a5325132a321a290a18021a8a397a297a792a092a081a031a72121a8a397a296a193a792a392a681a29682736132a681618061a9a2977293a1938692a3927298a29682939132 box14695_6_gram9_run0_eq (box14695_6_gram9_run32_eq)

def box14695_6_gram9 : Tree 12 := .close 36 0xa154a5325132a321a290a18021a8a397a297a792a092a081a031a72121a8a397a296a193a792a392a681a29682736132a681618061a9a2977293a1938692a3927298a29682939132
private theorem box14695_6_gram9_checked : box14695_6_gram9.checkToFrom row14695Orientation.signs (fun _ => false) box14695_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box14695_6_gram9_run (by decide +kernel)

def box14695_6_gram7 : Tree 12 := .split 4 0x6130827360322130 2 9 (-136507749586644) box14695_6_gram8 box14695_6_gram9
private theorem box14695_6_gram7_checked : box14695_6_gram7.checkToFrom row14695Orientation.signs (fun _ => false) box14695_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box14695_6_gram7_run box14695_6_gram7_left_eq box14695_6_gram7_right_eq box14695_6_gram8_checked box14695_6_gram9_checked

private def box14695_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_6_gram6_right.bind (run row14695Orientation.signs 3 0xa28182312130))).map Grid.toRows)
private def box14695_6_gram10_run0 : Option (Grid 12) := box14695_6_gram10_run0Rows.map Grid.ofRows
private theorem box14695_6_gram10_run0_eq : (box14695_6_gram6_right.bind (run row14695Orientation.signs 3 0xa28182312130)) = box14695_6_gram10_run0 := by decide +kernel

private theorem box14695_6_gram10_run : box14695_6_gram6_right.bind (run row14695Orientation.signs 3 0xa28182312130) = box14695_6_gram10_run0 :=
  box14695_6_gram10_run0_eq

def box14695_6_gram10 : Tree 12 := .close 3 0xa28182312130
private theorem box14695_6_gram10_checked : box14695_6_gram10.checkToFrom row14695Orientation.signs (fun _ => false) box14695_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box14695_6_gram10_run (by decide +kernel)

def box14695_6_gram6 : Tree 12 := .split 1 0xa296 2 3 (48183664265858) box14695_6_gram7 box14695_6_gram10
private theorem box14695_6_gram6_checked : box14695_6_gram6.checkToFrom row14695Orientation.signs (fun _ => false) box14695_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box14695_6_gram6_run box14695_6_gram6_left_eq box14695_6_gram6_right_eq box14695_6_gram7_checked box14695_6_gram10_checked

def box14695_6_gram2 : Tree 12 := .split 0 0x0 2 9 (-159796477886777) box14695_6_gram3 box14695_6_gram6
private theorem box14695_6_gram2_checked : box14695_6_gram2.checkToFrom row14695Orientation.signs (fun _ => false) box14695_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box14695_6_gram2_run box14695_6_gram2_left_eq box14695_6_gram2_right_eq box14695_6_gram3_checked box14695_6_gram6_checked

private def box14695_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_6_gram1_right.bind (run row14695Orientation.signs 13 0xa2858273a263a653a352a5326532a28132418231723021304320))).map Grid.toRows)
private def box14695_6_gram11_run0 : Option (Grid 12) := box14695_6_gram11_run0Rows.map Grid.ofRows
private theorem box14695_6_gram11_run0_eq : (box14695_6_gram1_right.bind (run row14695Orientation.signs 13 0xa2858273a263a653a352a5326532a28132418231723021304320)) = box14695_6_gram11_run0 := by decide +kernel

private theorem box14695_6_gram11_run : box14695_6_gram1_right.bind (run row14695Orientation.signs 13 0xa2858273a263a653a352a5326532a28132418231723021304320) = box14695_6_gram11_run0 :=
  box14695_6_gram11_run0_eq

def box14695_6_gram11 : Tree 12 := .close 13 0xa2858273a263a653a352a5326532a28132418231723021304320
private theorem box14695_6_gram11_checked : box14695_6_gram11.checkToFrom row14695Orientation.signs (fun _ => false) box14695_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box14695_6_gram11_run (by decide +kernel)

def box14695_6_gram1 : Tree 12 := .split 2 0xa2973290 2 3 (76303220445738) box14695_6_gram2 box14695_6_gram11
private theorem box14695_6_gram1_checked : box14695_6_gram1.checkToFrom row14695Orientation.signs (fun _ => false) box14695_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box14695_6_gram1_run box14695_6_gram1_left_eq box14695_6_gram1_right_eq box14695_6_gram2_checked box14695_6_gram11_checked

private theorem box14695_6_gram12_run : box14695_6_gram0_right.bind (run row14695Orientation.signs 0 0x0) = box14695_6_gram0_right :=
  run_from_zero row14695Orientation.signs 0 box14695_6_gram0_right

private def box14695_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_6_gram0_right 0 0 2 3 (79199230761408) false).map Grid.toRows)
private def box14695_6_gram12_left : Option (Grid 12) := box14695_6_gram12_leftRows.map Grid.ofRows
private theorem box14695_6_gram12_left_eq : splitChild? row14695Orientation.signs box14695_6_gram0_right 0 0 2 3 (79199230761408) false = box14695_6_gram12_left := by decide +kernel

private def box14695_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_6_gram0_right 0 0 2 3 (79199230761408) true).map Grid.toRows)
private def box14695_6_gram12_right : Option (Grid 12) := box14695_6_gram12_rightRows.map Grid.ofRows
private theorem box14695_6_gram12_right_eq : splitChild? row14695Orientation.signs box14695_6_gram0_right 0 0 2 3 (79199230761408) true = box14695_6_gram12_right := by decide +kernel

private def box14695_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_6_gram12_left.bind (run row14695Orientation.signs 1 0x2130))).map Grid.toRows)
private def box14695_6_gram13_run0 : Option (Grid 12) := box14695_6_gram13_run0Rows.map Grid.ofRows
private theorem box14695_6_gram13_run0_eq : (box14695_6_gram12_left.bind (run row14695Orientation.signs 1 0x2130)) = box14695_6_gram13_run0 := by decide +kernel

private theorem box14695_6_gram13_run : box14695_6_gram12_left.bind (run row14695Orientation.signs 1 0x2130) = box14695_6_gram13_run0 :=
  box14695_6_gram13_run0_eq

private def box14695_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_6_gram13_run0 0 0 2 9 (-66641564686245) false).map Grid.toRows)
private def box14695_6_gram13_left : Option (Grid 12) := box14695_6_gram13_leftRows.map Grid.ofRows
private theorem box14695_6_gram13_left_eq : splitChild? row14695Orientation.signs box14695_6_gram13_run0 0 0 2 9 (-66641564686245) false = box14695_6_gram13_left := by decide +kernel

private def box14695_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_6_gram13_run0 0 0 2 9 (-66641564686245) true).map Grid.toRows)
private def box14695_6_gram13_right : Option (Grid 12) := box14695_6_gram13_rightRows.map Grid.ofRows
private theorem box14695_6_gram13_right_eq : splitChild? row14695Orientation.signs box14695_6_gram13_run0 0 0 2 9 (-66641564686245) true = box14695_6_gram13_right := by decide +kernel

private def box14695_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_6_gram13_left.bind (run row14695Orientation.signs 1 0xa296))).map Grid.toRows)
private def box14695_6_gram14_run0 : Option (Grid 12) := box14695_6_gram14_run0Rows.map Grid.ofRows
private theorem box14695_6_gram14_run0_eq : (box14695_6_gram13_left.bind (run row14695Orientation.signs 1 0xa296)) = box14695_6_gram14_run0 := by decide +kernel

private theorem box14695_6_gram14_run : box14695_6_gram13_left.bind (run row14695Orientation.signs 1 0xa296) = box14695_6_gram14_run0 :=
  box14695_6_gram14_run0_eq

private def box14695_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_6_gram14_run0 0 0 2 3 (49631669423693) false).map Grid.toRows)
private def box14695_6_gram14_left : Option (Grid 12) := box14695_6_gram14_leftRows.map Grid.ofRows
private theorem box14695_6_gram14_left_eq : splitChild? row14695Orientation.signs box14695_6_gram14_run0 0 0 2 3 (49631669423693) false = box14695_6_gram14_left := by decide +kernel

private def box14695_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_6_gram14_run0 0 0 2 3 (49631669423693) true).map Grid.toRows)
private def box14695_6_gram14_right : Option (Grid 12) := box14695_6_gram14_rightRows.map Grid.ofRows
private theorem box14695_6_gram14_right_eq : splitChild? row14695Orientation.signs box14695_6_gram14_run0 0 0 2 3 (49631669423693) true = box14695_6_gram14_right := by decide +kernel

private def box14695_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_6_gram14_left.bind (run row14695Orientation.signs 32 0xa24121303210a29621a4a6534253a543a372a17265329271a7214321a290213032102197a296729371934253a7929132a0819271a0414031432121303210a697219772934391a7819431729842858293a1938193719391322130))).map Grid.toRows)
private def box14695_6_gram15_run0 : Option (Grid 12) := box14695_6_gram15_run0Rows.map Grid.ofRows
private theorem box14695_6_gram15_run0_eq : (box14695_6_gram14_left.bind (run row14695Orientation.signs 32 0xa24121303210a29621a4a6534253a543a372a17265329271a7214321a290213032102197a296729371934253a7929132a0819271a0414031432121303210a697219772934391a7819431729842858293a1938193719391322130)) = box14695_6_gram15_run0 := by decide +kernel

private def box14695_6_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_6_gram15_run0.bind (run row14695Orientation.signs 13 0xa24121303210a29621a4a6534253a543a372a17265329271a721))).map Grid.toRows)
private def box14695_6_gram15_run32 : Option (Grid 12) := box14695_6_gram15_run32Rows.map Grid.ofRows
private theorem box14695_6_gram15_run32_eq : (box14695_6_gram15_run0.bind (run row14695Orientation.signs 13 0xa24121303210a29621a4a6534253a543a372a17265329271a721)) = box14695_6_gram15_run32 := by decide +kernel

private theorem box14695_6_gram15_run : box14695_6_gram14_left.bind (run row14695Orientation.signs 45 0xa24121303210a29621a4a6534253a543a372a17265329271a7214321a290213032102197a296729371934253a7929132a0819271a0414031432121303210a697219772934391a7819431729842858293a1938193719391322130) = box14695_6_gram15_run32 :=
  run_from_eq row14695Orientation.signs 32 13 0xa24121303210a29621a4a6534253a543a372a17265329271a7214321a290213032102197a296729371934253a7929132a0819271a0414031432121303210a697219772934391a7819431729842858293a1938193719391322130 box14695_6_gram15_run0_eq (box14695_6_gram15_run32_eq)

def box14695_6_gram15 : Tree 12 := .close 45 0xa24121303210a29621a4a6534253a543a372a17265329271a7214321a290213032102197a296729371934253a7929132a0819271a0414031432121303210a697219772934391a7819431729842858293a1938193719391322130
private theorem box14695_6_gram15_checked : box14695_6_gram15.checkToFrom row14695Orientation.signs (fun _ => false) box14695_6_gram14_left = true :=
  Tree.checkToFrom_close_eq box14695_6_gram15_run (by decide +kernel)

private def box14695_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_6_gram14_right.bind (run row14695Orientation.signs 5 0xa792a281823172302130))).map Grid.toRows)
private def box14695_6_gram16_run0 : Option (Grid 12) := box14695_6_gram16_run0Rows.map Grid.ofRows
private theorem box14695_6_gram16_run0_eq : (box14695_6_gram14_right.bind (run row14695Orientation.signs 5 0xa792a281823172302130)) = box14695_6_gram16_run0 := by decide +kernel

private theorem box14695_6_gram16_run : box14695_6_gram14_right.bind (run row14695Orientation.signs 5 0xa792a281823172302130) = box14695_6_gram16_run0 :=
  box14695_6_gram16_run0_eq

def box14695_6_gram16 : Tree 12 := .close 5 0xa792a281823172302130
private theorem box14695_6_gram16_checked : box14695_6_gram16.checkToFrom row14695Orientation.signs (fun _ => false) box14695_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box14695_6_gram16_run (by decide +kernel)

def box14695_6_gram14 : Tree 12 := .split 1 0xa296 2 3 (49631669423693) box14695_6_gram15 box14695_6_gram16
private theorem box14695_6_gram14_checked : box14695_6_gram14.checkToFrom row14695Orientation.signs (fun _ => false) box14695_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box14695_6_gram14_run box14695_6_gram14_left_eq box14695_6_gram14_right_eq box14695_6_gram15_checked box14695_6_gram16_checked

private def box14695_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_6_gram13_right.bind (run row14695Orientation.signs 7 0x9721729021303210729882932193))).map Grid.toRows)
private def box14695_6_gram17_run0 : Option (Grid 12) := box14695_6_gram17_run0Rows.map Grid.ofRows
private theorem box14695_6_gram17_run0_eq : (box14695_6_gram13_right.bind (run row14695Orientation.signs 7 0x9721729021303210729882932193)) = box14695_6_gram17_run0 := by decide +kernel

private theorem box14695_6_gram17_run : box14695_6_gram13_right.bind (run row14695Orientation.signs 7 0x9721729021303210729882932193) = box14695_6_gram17_run0 :=
  box14695_6_gram17_run0_eq

def box14695_6_gram17 : Tree 12 := .close 7 0x9721729021303210729882932193
private theorem box14695_6_gram17_checked : box14695_6_gram17.checkToFrom row14695Orientation.signs (fun _ => false) box14695_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box14695_6_gram17_run (by decide +kernel)

def box14695_6_gram13 : Tree 12 := .split 1 0x2130 2 9 (-66641564686245) box14695_6_gram14 box14695_6_gram17
private theorem box14695_6_gram13_checked : box14695_6_gram13.checkToFrom row14695Orientation.signs (fun _ => false) box14695_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box14695_6_gram13_run box14695_6_gram13_left_eq box14695_6_gram13_right_eq box14695_6_gram14_checked box14695_6_gram17_checked

private def box14695_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_6_gram12_right.bind (run row14695Orientation.signs 7 0x21a8a297a2968273927172302130))).map Grid.toRows)
private def box14695_6_gram18_run0 : Option (Grid 12) := box14695_6_gram18_run0Rows.map Grid.ofRows
private theorem box14695_6_gram18_run0_eq : (box14695_6_gram12_right.bind (run row14695Orientation.signs 7 0x21a8a297a2968273927172302130)) = box14695_6_gram18_run0 := by decide +kernel

private theorem box14695_6_gram18_run : box14695_6_gram12_right.bind (run row14695Orientation.signs 7 0x21a8a297a2968273927172302130) = box14695_6_gram18_run0 :=
  box14695_6_gram18_run0_eq

def box14695_6_gram18 : Tree 12 := .close 7 0x21a8a297a2968273927172302130
private theorem box14695_6_gram18_checked : box14695_6_gram18.checkToFrom row14695Orientation.signs (fun _ => false) box14695_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box14695_6_gram18_run (by decide +kernel)

def box14695_6_gram12 : Tree 12 := .split 0 0x0 2 3 (79199230761408) box14695_6_gram13 box14695_6_gram18
private theorem box14695_6_gram12_checked : box14695_6_gram12.checkToFrom row14695Orientation.signs (fun _ => false) box14695_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box14695_6_gram12_run box14695_6_gram12_left_eq box14695_6_gram12_right_eq box14695_6_gram13_checked box14695_6_gram18_checked

def box14695_6_gram0 : Tree 12 := .split 7 0xa584a69784a54253403132607230 2 9 (-113219021286511) box14695_6_gram1 box14695_6_gram12
private theorem box14695_6_gram0_checked : box14695_6_gram0.checkToFrom row14695Orientation.signs (fun _ => false) box14695_6_start = true :=
  Tree.checkToFrom_split_eq box14695_6_gram0_run box14695_6_gram0_left_eq box14695_6_gram0_right_eq box14695_6_gram1_checked box14695_6_gram12_checked

def box14695_6 : CoherenceTree 12 := .box box14695_6_gram0

theorem box14695_6_checked : box14695_6.withAngles row14695Pattern row14695Orientation.signs row14695Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14695Pattern) (s := row14695Orientation.signs) (cuts := row14695Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box14695_6_gram0)
    box14695_6_start_eq box14695_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
