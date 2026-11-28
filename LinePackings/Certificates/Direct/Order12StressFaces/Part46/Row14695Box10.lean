module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part46.Row14695Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part46.Row14695Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14695 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14695_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14695Pattern row14695Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box14695_10_start : Option (Grid 12) := box14695_10_startRows.map Grid.ofRows
private theorem box14695_10_start_eq : (some (angleStart row14695Pattern row14695Cuts (207482242207841, 207851678114774))) = box14695_10_start := by decide +kernel

private def box14695_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_10_start.bind (run row14695Orientation.signs 9 0x4031326095a8a69786974253603243817230))).map Grid.toRows)
private def box14695_10_gram0_run0 : Option (Grid 12) := box14695_10_gram0_run0Rows.map Grid.ofRows
private theorem box14695_10_gram0_run0_eq : (box14695_10_start.bind (run row14695Orientation.signs 9 0x4031326095a8a69786974253603243817230)) = box14695_10_gram0_run0 := by decide +kernel

private theorem box14695_10_gram0_run : box14695_10_start.bind (run row14695Orientation.signs 9 0x4031326095a8a69786974253603243817230) = box14695_10_gram0_run0 :=
  box14695_10_gram0_run0_eq

private def box14695_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_10_gram0_run0 0 0 2 9 (-116128698489512) false).map Grid.toRows)
private def box14695_10_gram0_left : Option (Grid 12) := box14695_10_gram0_leftRows.map Grid.ofRows
private theorem box14695_10_gram0_left_eq : splitChild? row14695Orientation.signs box14695_10_gram0_run0 0 0 2 9 (-116128698489512) false = box14695_10_gram0_left := by decide +kernel

private def box14695_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_10_gram0_run0 0 0 2 9 (-116128698489512) true).map Grid.toRows)
private def box14695_10_gram0_right : Option (Grid 12) := box14695_10_gram0_rightRows.map Grid.ofRows
private theorem box14695_10_gram0_right_eq : splitChild? row14695Orientation.signs box14695_10_gram0_run0 0 0 2 9 (-116128698489512) true = box14695_10_gram0_right := by decide +kernel

private def box14695_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_10_gram0_left.bind (run row14695Orientation.signs 3 0xa29772933290))).map Grid.toRows)
private def box14695_10_gram1_run0 : Option (Grid 12) := box14695_10_gram1_run0Rows.map Grid.ofRows
private theorem box14695_10_gram1_run0_eq : (box14695_10_gram0_left.bind (run row14695Orientation.signs 3 0xa29772933290)) = box14695_10_gram1_run0 := by decide +kernel

private theorem box14695_10_gram1_run : box14695_10_gram0_left.bind (run row14695Orientation.signs 3 0xa29772933290) = box14695_10_gram1_run0 :=
  box14695_10_gram1_run0_eq

private def box14695_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_10_gram1_run0 0 0 2 3 (76419411012887) false).map Grid.toRows)
private def box14695_10_gram1_left : Option (Grid 12) := box14695_10_gram1_leftRows.map Grid.ofRows
private theorem box14695_10_gram1_left_eq : splitChild? row14695Orientation.signs box14695_10_gram1_run0 0 0 2 3 (76419411012887) false = box14695_10_gram1_left := by decide +kernel

private def box14695_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_10_gram1_run0 0 0 2 3 (76419411012887) true).map Grid.toRows)
private def box14695_10_gram1_right : Option (Grid 12) := box14695_10_gram1_rightRows.map Grid.ofRows
private theorem box14695_10_gram1_right_eq : splitChild? row14695Orientation.signs box14695_10_gram1_run0 0 0 2 3 (76419411012887) true = box14695_10_gram1_right := by decide +kernel

private theorem box14695_10_gram2_run : box14695_10_gram1_left.bind (run row14695Orientation.signs 0 0x0) = box14695_10_gram1_left :=
  run_from_zero row14695Orientation.signs 0 box14695_10_gram1_left

private def box14695_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_10_gram1_left 0 0 2 9 (-161990188302143) false).map Grid.toRows)
private def box14695_10_gram2_left : Option (Grid 12) := box14695_10_gram2_leftRows.map Grid.ofRows
private theorem box14695_10_gram2_left_eq : splitChild? row14695Orientation.signs box14695_10_gram1_left 0 0 2 9 (-161990188302143) false = box14695_10_gram2_left := by decide +kernel

private def box14695_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_10_gram1_left 0 0 2 9 (-161990188302143) true).map Grid.toRows)
private def box14695_10_gram2_right : Option (Grid 12) := box14695_10_gram2_rightRows.map Grid.ofRows
private theorem box14695_10_gram2_right_eq : splitChild? row14695Orientation.signs box14695_10_gram1_left 0 0 2 9 (-161990188302143) true = box14695_10_gram2_right := by decide +kernel

private def box14695_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_10_gram2_left.bind (run row14695Orientation.signs 32 0x629060a9a096a0629062a6326032a081a890a290a18060a932988296a092a68290626032a08186a082a0a890a290a680a18032a960a9a397a296a7938692a392a092a682a081a180a2968296a0548692a092a682a597a29682968692a69782968273765386926532759853985098a2978296759382937293953260323290))).map Grid.toRows)
private def box14695_10_gram3_run0 : Option (Grid 12) := box14695_10_gram3_run0Rows.map Grid.ofRows
private theorem box14695_10_gram3_run0_eq : (box14695_10_gram2_left.bind (run row14695Orientation.signs 32 0x629060a9a096a0629062a6326032a081a890a290a18060a932988296a092a68290626032a08186a082a0a890a290a680a18032a960a9a397a296a7938692a392a092a682a081a180a2968296a0548692a092a682a597a29682968692a69782968273765386926532759853985098a2978296759382937293953260323290)) = box14695_10_gram3_run0 := by decide +kernel

private def box14695_10_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_10_gram3_run0.bind (run row14695Orientation.signs 31 0x629060a9a096a0629062a6326032a081a890a290a18060a932988296a092a68290626032a08186a082a0a890a290a680a18032a960a9a397a296a7938692))).map Grid.toRows)
private def box14695_10_gram3_run32 : Option (Grid 12) := box14695_10_gram3_run32Rows.map Grid.ofRows
private theorem box14695_10_gram3_run32_eq : (box14695_10_gram3_run0.bind (run row14695Orientation.signs 31 0x629060a9a096a0629062a6326032a081a890a290a18060a932988296a092a68290626032a08186a082a0a890a290a680a18032a960a9a397a296a7938692)) = box14695_10_gram3_run32 := by decide +kernel

private theorem box14695_10_gram3_run : box14695_10_gram2_left.bind (run row14695Orientation.signs 63 0x629060a9a096a0629062a6326032a081a890a290a18060a932988296a092a68290626032a08186a082a0a890a290a680a18032a960a9a397a296a7938692a392a092a682a081a180a2968296a0548692a092a682a597a29682968692a69782968273765386926532759853985098a2978296759382937293953260323290) = box14695_10_gram3_run32 :=
  run_from_eq row14695Orientation.signs 32 31 0x629060a9a096a0629062a6326032a081a890a290a18060a932988296a092a68290626032a08186a082a0a890a290a680a18032a960a9a397a296a7938692a392a092a682a081a180a2968296a0548692a092a682a597a29682968692a69782968273765386926532759853985098a2978296759382937293953260323290 box14695_10_gram3_run0_eq (box14695_10_gram3_run32_eq)

def box14695_10_gram3 : Tree 12 := .close 63 0x629060a9a096a0629062a6326032a081a890a290a18060a932988296a092a68290626032a08186a082a0a890a290a680a18032a960a9a397a296a7938692a392a092a682a081a180a2968296a0548692a092a682a597a29682968692a69782968273765386926532759853985098a2978296759382937293953260323290
private theorem box14695_10_gram3_checked : box14695_10_gram3.checkToFrom row14695Orientation.signs (fun _ => false) box14695_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box14695_10_gram3_run (by decide +kernel)

private def box14695_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_10_gram2_right.bind (run row14695Orientation.signs 1 0xa296))).map Grid.toRows)
private def box14695_10_gram4_run0 : Option (Grid 12) := box14695_10_gram4_run0Rows.map Grid.ofRows
private theorem box14695_10_gram4_run0_eq : (box14695_10_gram2_right.bind (run row14695Orientation.signs 1 0xa296)) = box14695_10_gram4_run0 := by decide +kernel

private theorem box14695_10_gram4_run : box14695_10_gram2_right.bind (run row14695Orientation.signs 1 0xa296) = box14695_10_gram4_run0 :=
  box14695_10_gram4_run0_eq

private def box14695_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_10_gram4_run0 0 0 2 3 (50412564938568) false).map Grid.toRows)
private def box14695_10_gram4_left : Option (Grid 12) := box14695_10_gram4_leftRows.map Grid.ofRows
private theorem box14695_10_gram4_left_eq : splitChild? row14695Orientation.signs box14695_10_gram4_run0 0 0 2 3 (50412564938568) false = box14695_10_gram4_left := by decide +kernel

private def box14695_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_10_gram4_run0 0 0 2 3 (50412564938568) true).map Grid.toRows)
private def box14695_10_gram4_right : Option (Grid 12) := box14695_10_gram4_rightRows.map Grid.ofRows
private theorem box14695_10_gram4_right_eq : splitChild? row14695Orientation.signs box14695_10_gram4_run0 0 0 2 3 (50412564938568) true = box14695_10_gram4_right := by decide +kernel

private def box14695_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_10_gram4_left.bind (run row14695Orientation.signs 4 0x6130827360322130))).map Grid.toRows)
private def box14695_10_gram5_run0 : Option (Grid 12) := box14695_10_gram5_run0Rows.map Grid.ofRows
private theorem box14695_10_gram5_run0_eq : (box14695_10_gram4_left.bind (run row14695Orientation.signs 4 0x6130827360322130)) = box14695_10_gram5_run0 := by decide +kernel

private theorem box14695_10_gram5_run : box14695_10_gram4_left.bind (run row14695Orientation.signs 4 0x6130827360322130) = box14695_10_gram5_run0 :=
  box14695_10_gram5_run0_eq

private def box14695_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_10_gram5_run0 0 0 2 9 (-139059443395828) false).map Grid.toRows)
private def box14695_10_gram5_left : Option (Grid 12) := box14695_10_gram5_leftRows.map Grid.ofRows
private theorem box14695_10_gram5_left_eq : splitChild? row14695Orientation.signs box14695_10_gram5_run0 0 0 2 9 (-139059443395828) false = box14695_10_gram5_left := by decide +kernel

private def box14695_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_10_gram5_run0 0 0 2 9 (-139059443395828) true).map Grid.toRows)
private def box14695_10_gram5_right : Option (Grid 12) := box14695_10_gram5_rightRows.map Grid.ofRows
private theorem box14695_10_gram5_right_eq : splitChild? row14695Orientation.signs box14695_10_gram5_run0 0 0 2 9 (-139059443395828) true = box14695_10_gram5_right := by decide +kernel

private def box14695_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_10_gram5_left.bind (run row14695Orientation.signs 24 0xa062a632a231a031a321a18060a921a8a397a793a692a392a092a2968273a632a281a081a031a39782937293a193a392))).map Grid.toRows)
private def box14695_10_gram6_run0 : Option (Grid 12) := box14695_10_gram6_run0Rows.map Grid.ofRows
private theorem box14695_10_gram6_run0_eq : (box14695_10_gram5_left.bind (run row14695Orientation.signs 24 0xa062a632a231a031a321a18060a921a8a397a793a692a392a092a2968273a632a281a081a031a39782937293a193a392)) = box14695_10_gram6_run0 := by decide +kernel

private theorem box14695_10_gram6_run : box14695_10_gram5_left.bind (run row14695Orientation.signs 24 0xa062a632a231a031a321a18060a921a8a397a793a692a392a092a2968273a632a281a081a031a39782937293a193a392) = box14695_10_gram6_run0 :=
  box14695_10_gram6_run0_eq

def box14695_10_gram6 : Tree 12 := .close 24 0xa062a632a231a031a321a18060a921a8a397a793a692a392a092a2968273a632a281a081a031a39782937293a193a392
private theorem box14695_10_gram6_checked : box14695_10_gram6.checkToFrom row14695Orientation.signs (fun _ => false) box14695_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box14695_10_gram6_run (by decide +kernel)

private def box14695_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_10_gram5_right.bind (run row14695Orientation.signs 31 0xa154a532a1325132a321a18021a8a397a792a092a132a281a081a031a72121a8a296a132a68161a97293a1938692a392613261807298a397a29682938692))).map Grid.toRows)
private def box14695_10_gram7_run0 : Option (Grid 12) := box14695_10_gram7_run0Rows.map Grid.ofRows
private theorem box14695_10_gram7_run0_eq : (box14695_10_gram5_right.bind (run row14695Orientation.signs 31 0xa154a532a1325132a321a18021a8a397a792a092a132a281a081a031a72121a8a296a132a68161a97293a1938692a392613261807298a397a29682938692)) = box14695_10_gram7_run0 := by decide +kernel

private theorem box14695_10_gram7_run : box14695_10_gram5_right.bind (run row14695Orientation.signs 31 0xa154a532a1325132a321a18021a8a397a792a092a132a281a081a031a72121a8a296a132a68161a97293a1938692a392613261807298a397a29682938692) = box14695_10_gram7_run0 :=
  box14695_10_gram7_run0_eq

def box14695_10_gram7 : Tree 12 := .close 31 0xa154a532a1325132a321a18021a8a397a792a092a132a281a081a031a72121a8a296a132a68161a97293a1938692a392613261807298a397a29682938692
private theorem box14695_10_gram7_checked : box14695_10_gram7.checkToFrom row14695Orientation.signs (fun _ => false) box14695_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box14695_10_gram7_run (by decide +kernel)

def box14695_10_gram5 : Tree 12 := .split 4 0x6130827360322130 2 9 (-139059443395828) box14695_10_gram6 box14695_10_gram7
private theorem box14695_10_gram5_checked : box14695_10_gram5.checkToFrom row14695Orientation.signs (fun _ => false) box14695_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box14695_10_gram5_run box14695_10_gram5_left_eq box14695_10_gram5_right_eq box14695_10_gram6_checked box14695_10_gram7_checked

private def box14695_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_10_gram4_right.bind (run row14695Orientation.signs 3 0xa28182312130))).map Grid.toRows)
private def box14695_10_gram8_run0 : Option (Grid 12) := box14695_10_gram8_run0Rows.map Grid.ofRows
private theorem box14695_10_gram8_run0_eq : (box14695_10_gram4_right.bind (run row14695Orientation.signs 3 0xa28182312130)) = box14695_10_gram8_run0 := by decide +kernel

private theorem box14695_10_gram8_run : box14695_10_gram4_right.bind (run row14695Orientation.signs 3 0xa28182312130) = box14695_10_gram8_run0 :=
  box14695_10_gram8_run0_eq

def box14695_10_gram8 : Tree 12 := .close 3 0xa28182312130
private theorem box14695_10_gram8_checked : box14695_10_gram8.checkToFrom row14695Orientation.signs (fun _ => false) box14695_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box14695_10_gram8_run (by decide +kernel)

def box14695_10_gram4 : Tree 12 := .split 1 0xa296 2 3 (50412564938568) box14695_10_gram5 box14695_10_gram8
private theorem box14695_10_gram4_checked : box14695_10_gram4.checkToFrom row14695Orientation.signs (fun _ => false) box14695_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box14695_10_gram4_run box14695_10_gram4_left_eq box14695_10_gram4_right_eq box14695_10_gram5_checked box14695_10_gram8_checked

def box14695_10_gram2 : Tree 12 := .split 0 0x0 2 9 (-161990188302143) box14695_10_gram3 box14695_10_gram4
private theorem box14695_10_gram2_checked : box14695_10_gram2.checkToFrom row14695Orientation.signs (fun _ => false) box14695_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box14695_10_gram2_run box14695_10_gram2_left_eq box14695_10_gram2_right_eq box14695_10_gram3_checked box14695_10_gram4_checked

private def box14695_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_10_gram1_right.bind (run row14695Orientation.signs 13 0xa2858273a263a653a352a5326532a28132418231723021304320))).map Grid.toRows)
private def box14695_10_gram9_run0 : Option (Grid 12) := box14695_10_gram9_run0Rows.map Grid.ofRows
private theorem box14695_10_gram9_run0_eq : (box14695_10_gram1_right.bind (run row14695Orientation.signs 13 0xa2858273a263a653a352a5326532a28132418231723021304320)) = box14695_10_gram9_run0 := by decide +kernel

private theorem box14695_10_gram9_run : box14695_10_gram1_right.bind (run row14695Orientation.signs 13 0xa2858273a263a653a352a5326532a28132418231723021304320) = box14695_10_gram9_run0 :=
  box14695_10_gram9_run0_eq

def box14695_10_gram9 : Tree 12 := .close 13 0xa2858273a263a653a352a5326532a28132418231723021304320
private theorem box14695_10_gram9_checked : box14695_10_gram9.checkToFrom row14695Orientation.signs (fun _ => false) box14695_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box14695_10_gram9_run (by decide +kernel)

def box14695_10_gram1 : Tree 12 := .split 3 0xa29772933290 2 3 (76419411012887) box14695_10_gram2 box14695_10_gram9
private theorem box14695_10_gram1_checked : box14695_10_gram1.checkToFrom row14695Orientation.signs (fun _ => false) box14695_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box14695_10_gram1_run box14695_10_gram1_left_eq box14695_10_gram1_right_eq box14695_10_gram2_checked box14695_10_gram9_checked

private theorem box14695_10_gram10_run : box14695_10_gram0_right.bind (run row14695Orientation.signs 0 0x0) = box14695_10_gram0_right :=
  run_from_zero row14695Orientation.signs 0 box14695_10_gram0_right

private def box14695_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_10_gram0_right 0 0 2 3 (80900397915429) false).map Grid.toRows)
private def box14695_10_gram10_left : Option (Grid 12) := box14695_10_gram10_leftRows.map Grid.ofRows
private theorem box14695_10_gram10_left_eq : splitChild? row14695Orientation.signs box14695_10_gram0_right 0 0 2 3 (80900397915429) false = box14695_10_gram10_left := by decide +kernel

private def box14695_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_10_gram0_right 0 0 2 3 (80900397915429) true).map Grid.toRows)
private def box14695_10_gram10_right : Option (Grid 12) := box14695_10_gram10_rightRows.map Grid.ofRows
private theorem box14695_10_gram10_right_eq : splitChild? row14695Orientation.signs box14695_10_gram0_right 0 0 2 3 (80900397915429) true = box14695_10_gram10_right := by decide +kernel

private def box14695_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_10_gram10_left.bind (run row14695Orientation.signs 1 0x2130))).map Grid.toRows)
private def box14695_10_gram11_run0 : Option (Grid 12) := box14695_10_gram11_run0Rows.map Grid.ofRows
private theorem box14695_10_gram11_run0_eq : (box14695_10_gram10_left.bind (run row14695Orientation.signs 1 0x2130)) = box14695_10_gram11_run0 := by decide +kernel

private theorem box14695_10_gram11_run : box14695_10_gram10_left.bind (run row14695Orientation.signs 1 0x2130) = box14695_10_gram11_run0 :=
  box14695_10_gram11_run0_eq

private def box14695_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_10_gram11_run0 0 0 2 9 (-70267208676881) false).map Grid.toRows)
private def box14695_10_gram11_left : Option (Grid 12) := box14695_10_gram11_leftRows.map Grid.ofRows
private theorem box14695_10_gram11_left_eq : splitChild? row14695Orientation.signs box14695_10_gram11_run0 0 0 2 9 (-70267208676881) false = box14695_10_gram11_left := by decide +kernel

private def box14695_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_10_gram11_run0 0 0 2 9 (-70267208676881) true).map Grid.toRows)
private def box14695_10_gram11_right : Option (Grid 12) := box14695_10_gram11_rightRows.map Grid.ofRows
private theorem box14695_10_gram11_right_eq : splitChild? row14695Orientation.signs box14695_10_gram11_run0 0 0 2 9 (-70267208676881) true = box14695_10_gram11_right := by decide +kernel

private def box14695_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_10_gram11_left.bind (run row14695Orientation.signs 1 0xa296))).map Grid.toRows)
private def box14695_10_gram12_run0 : Option (Grid 12) := box14695_10_gram12_run0Rows.map Grid.ofRows
private theorem box14695_10_gram12_run0_eq : (box14695_10_gram11_left.bind (run row14695Orientation.signs 1 0xa296)) = box14695_10_gram12_run0 := by decide +kernel

private theorem box14695_10_gram12_run : box14695_10_gram11_left.bind (run row14695Orientation.signs 1 0xa296) = box14695_10_gram12_run0 :=
  box14695_10_gram12_run0_eq

private def box14695_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_10_gram12_run0 0 0 2 3 (52653058389839) false).map Grid.toRows)
private def box14695_10_gram12_left : Option (Grid 12) := box14695_10_gram12_leftRows.map Grid.ofRows
private theorem box14695_10_gram12_left_eq : splitChild? row14695Orientation.signs box14695_10_gram12_run0 0 0 2 3 (52653058389839) false = box14695_10_gram12_left := by decide +kernel

private def box14695_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_10_gram12_run0 0 0 2 3 (52653058389839) true).map Grid.toRows)
private def box14695_10_gram12_right : Option (Grid 12) := box14695_10_gram12_rightRows.map Grid.ofRows
private theorem box14695_10_gram12_right_eq : splitChild? row14695Orientation.signs box14695_10_gram12_run0 0 0 2 3 (52653058389839) true = box14695_10_gram12_right := by decide +kernel

private def box14695_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_10_gram12_left.bind (run row14695Orientation.signs 12 0x613282738073617276327032219772937298619782932130))).map Grid.toRows)
private def box14695_10_gram13_run0 : Option (Grid 12) := box14695_10_gram13_run0Rows.map Grid.ofRows
private theorem box14695_10_gram13_run0_eq : (box14695_10_gram12_left.bind (run row14695Orientation.signs 12 0x613282738073617276327032219772937298619782932130)) = box14695_10_gram13_run0 := by decide +kernel

private theorem box14695_10_gram13_run : box14695_10_gram12_left.bind (run row14695Orientation.signs 12 0x613282738073617276327032219772937298619782932130) = box14695_10_gram13_run0 :=
  box14695_10_gram13_run0_eq

private def box14695_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_10_gram13_run0 0 0 2 9 (-93197953583197) false).map Grid.toRows)
private def box14695_10_gram13_left : Option (Grid 12) := box14695_10_gram13_leftRows.map Grid.ofRows
private theorem box14695_10_gram13_left_eq : splitChild? row14695Orientation.signs box14695_10_gram13_run0 0 0 2 9 (-93197953583197) false = box14695_10_gram13_left := by decide +kernel

private def box14695_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_10_gram13_run0 0 0 2 9 (-93197953583197) true).map Grid.toRows)
private def box14695_10_gram13_right : Option (Grid 12) := box14695_10_gram13_rightRows.map Grid.ofRows
private theorem box14695_10_gram13_right_eq : splitChild? row14695Orientation.signs box14695_10_gram13_run0 0 0 2 9 (-93197953583197) true = box14695_10_gram13_right := by decide +kernel

private def box14695_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_10_gram13_left.bind (run row14695Orientation.signs 27 0x218551a4a5325132a321a372a172a281a721a290a296a681a081a03161a9a397a792a392a172a721a297a29681937193a79286929132))).map Grid.toRows)
private def box14695_10_gram14_run0 : Option (Grid 12) := box14695_10_gram14_run0Rows.map Grid.ofRows
private theorem box14695_10_gram14_run0_eq : (box14695_10_gram13_left.bind (run row14695Orientation.signs 27 0x218551a4a5325132a321a372a172a281a721a290a296a681a081a03161a9a397a792a392a172a721a297a29681937193a79286929132)) = box14695_10_gram14_run0 := by decide +kernel

private theorem box14695_10_gram14_run : box14695_10_gram13_left.bind (run row14695Orientation.signs 27 0x218551a4a5325132a321a372a172a281a721a290a296a681a081a03161a9a397a792a392a172a721a297a29681937193a79286929132) = box14695_10_gram14_run0 :=
  box14695_10_gram14_run0_eq

def box14695_10_gram14 : Tree 12 := .close 27 0x218551a4a5325132a321a372a172a281a721a290a296a681a081a03161a9a397a792a392a172a721a297a29681937193a79286929132
private theorem box14695_10_gram14_checked : box14695_10_gram14.checkToFrom row14695Orientation.signs (fun _ => false) box14695_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box14695_10_gram14_run (by decide +kernel)

private def box14695_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_10_gram13_right.bind (run row14695Orientation.signs 6 0x973272912130321021977293))).map Grid.toRows)
private def box14695_10_gram15_run0 : Option (Grid 12) := box14695_10_gram15_run0Rows.map Grid.ofRows
private theorem box14695_10_gram15_run0_eq : (box14695_10_gram13_right.bind (run row14695Orientation.signs 6 0x973272912130321021977293)) = box14695_10_gram15_run0 := by decide +kernel

private theorem box14695_10_gram15_run : box14695_10_gram13_right.bind (run row14695Orientation.signs 6 0x973272912130321021977293) = box14695_10_gram15_run0 :=
  box14695_10_gram15_run0_eq

def box14695_10_gram15 : Tree 12 := .close 6 0x973272912130321021977293
private theorem box14695_10_gram15_checked : box14695_10_gram15.checkToFrom row14695Orientation.signs (fun _ => false) box14695_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box14695_10_gram15_run (by decide +kernel)

def box14695_10_gram13 : Tree 12 := .split 12 0x613282738073617276327032219772937298619782932130 2 9 (-93197953583197) box14695_10_gram14 box14695_10_gram15
private theorem box14695_10_gram13_checked : box14695_10_gram13.checkToFrom row14695Orientation.signs (fun _ => false) box14695_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box14695_10_gram13_run box14695_10_gram13_left_eq box14695_10_gram13_right_eq box14695_10_gram14_checked box14695_10_gram15_checked

private def box14695_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_10_gram12_right.bind (run row14695Orientation.signs 5 0xa792a281823172302130))).map Grid.toRows)
private def box14695_10_gram16_run0 : Option (Grid 12) := box14695_10_gram16_run0Rows.map Grid.ofRows
private theorem box14695_10_gram16_run0_eq : (box14695_10_gram12_right.bind (run row14695Orientation.signs 5 0xa792a281823172302130)) = box14695_10_gram16_run0 := by decide +kernel

private theorem box14695_10_gram16_run : box14695_10_gram12_right.bind (run row14695Orientation.signs 5 0xa792a281823172302130) = box14695_10_gram16_run0 :=
  box14695_10_gram16_run0_eq

def box14695_10_gram16 : Tree 12 := .close 5 0xa792a281823172302130
private theorem box14695_10_gram16_checked : box14695_10_gram16.checkToFrom row14695Orientation.signs (fun _ => false) box14695_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box14695_10_gram16_run (by decide +kernel)

def box14695_10_gram12 : Tree 12 := .split 1 0xa296 2 3 (52653058389839) box14695_10_gram13 box14695_10_gram16
private theorem box14695_10_gram12_checked : box14695_10_gram12.checkToFrom row14695Orientation.signs (fun _ => false) box14695_10_gram11_left = true :=
  Tree.checkToFrom_split_eq box14695_10_gram12_run box14695_10_gram12_left_eq box14695_10_gram12_right_eq box14695_10_gram13_checked box14695_10_gram16_checked

private def box14695_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_10_gram11_right.bind (run row14695Orientation.signs 4 0x9231213032102193))).map Grid.toRows)
private def box14695_10_gram17_run0 : Option (Grid 12) := box14695_10_gram17_run0Rows.map Grid.ofRows
private theorem box14695_10_gram17_run0_eq : (box14695_10_gram11_right.bind (run row14695Orientation.signs 4 0x9231213032102193)) = box14695_10_gram17_run0 := by decide +kernel

private theorem box14695_10_gram17_run : box14695_10_gram11_right.bind (run row14695Orientation.signs 4 0x9231213032102193) = box14695_10_gram17_run0 :=
  box14695_10_gram17_run0_eq

def box14695_10_gram17 : Tree 12 := .close 4 0x9231213032102193
private theorem box14695_10_gram17_checked : box14695_10_gram17.checkToFrom row14695Orientation.signs (fun _ => false) box14695_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box14695_10_gram17_run (by decide +kernel)

def box14695_10_gram11 : Tree 12 := .split 1 0x2130 2 9 (-70267208676881) box14695_10_gram12 box14695_10_gram17
private theorem box14695_10_gram11_checked : box14695_10_gram11.checkToFrom row14695Orientation.signs (fun _ => false) box14695_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box14695_10_gram11_run box14695_10_gram11_left_eq box14695_10_gram11_right_eq box14695_10_gram12_checked box14695_10_gram17_checked

private def box14695_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_10_gram10_right.bind (run row14695Orientation.signs 3 0x324121304320))).map Grid.toRows)
private def box14695_10_gram18_run0 : Option (Grid 12) := box14695_10_gram18_run0Rows.map Grid.ofRows
private theorem box14695_10_gram18_run0_eq : (box14695_10_gram10_right.bind (run row14695Orientation.signs 3 0x324121304320)) = box14695_10_gram18_run0 := by decide +kernel

private theorem box14695_10_gram18_run : box14695_10_gram10_right.bind (run row14695Orientation.signs 3 0x324121304320) = box14695_10_gram18_run0 :=
  box14695_10_gram18_run0_eq

def box14695_10_gram18 : Tree 12 := .close 3 0x324121304320
private theorem box14695_10_gram18_checked : box14695_10_gram18.checkToFrom row14695Orientation.signs (fun _ => false) box14695_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box14695_10_gram18_run (by decide +kernel)

def box14695_10_gram10 : Tree 12 := .split 0 0x0 2 3 (80900397915429) box14695_10_gram11 box14695_10_gram18
private theorem box14695_10_gram10_checked : box14695_10_gram10.checkToFrom row14695Orientation.signs (fun _ => false) box14695_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box14695_10_gram10_run box14695_10_gram10_left_eq box14695_10_gram10_right_eq box14695_10_gram11_checked box14695_10_gram18_checked

def box14695_10_gram0 : Tree 12 := .split 9 0x4031326095a8a69786974253603243817230 2 9 (-116128698489512) box14695_10_gram1 box14695_10_gram10
private theorem box14695_10_gram0_checked : box14695_10_gram0.checkToFrom row14695Orientation.signs (fun _ => false) box14695_10_start = true :=
  Tree.checkToFrom_split_eq box14695_10_gram0_run box14695_10_gram0_left_eq box14695_10_gram0_right_eq box14695_10_gram1_checked box14695_10_gram10_checked

def box14695_10 : CoherenceTree 12 := .box box14695_10_gram0

theorem box14695_10_checked : box14695_10.withAngles row14695Pattern row14695Orientation.signs row14695Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14695Pattern) (s := row14695Orientation.signs) (cuts := row14695Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box14695_10_gram0)
    box14695_10_start_eq box14695_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
