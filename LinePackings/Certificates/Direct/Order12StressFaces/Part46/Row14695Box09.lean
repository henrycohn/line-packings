module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part46.Row14695Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part46.Row14695Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14695 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14695_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14695Pattern row14695Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box14695_9_start : Option (Grid 12) := box14695_9_startRows.map Grid.ofRows
private theorem box14695_9_start_eq : (some (angleStart row14695Pattern row14695Cuts (207112806300908, 207482242207841))) = box14695_9_start := by decide +kernel

private def box14695_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_9_start.bind (run row14695Orientation.signs 7 0x74a8a697a5844253403132607230))).map Grid.toRows)
private def box14695_9_gram0_run0 : Option (Grid 12) := box14695_9_gram0_run0Rows.map Grid.ofRows
private theorem box14695_9_gram0_run0_eq : (box14695_9_start.bind (run row14695Orientation.signs 7 0x74a8a697a5844253403132607230)) = box14695_9_gram0_run0 := by decide +kernel

private theorem box14695_9_gram0_run : box14695_9_start.bind (run row14695Orientation.signs 7 0x74a8a697a5844253403132607230) = box14695_9_gram0_run0 :=
  box14695_9_gram0_run0_eq

private def box14695_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_9_gram0_run0 0 0 2 9 (-115399824534878) false).map Grid.toRows)
private def box14695_9_gram0_left : Option (Grid 12) := box14695_9_gram0_leftRows.map Grid.ofRows
private theorem box14695_9_gram0_left_eq : splitChild? row14695Orientation.signs box14695_9_gram0_run0 0 0 2 9 (-115399824534878) false = box14695_9_gram0_left := by decide +kernel

private def box14695_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_9_gram0_run0 0 0 2 9 (-115399824534878) true).map Grid.toRows)
private def box14695_9_gram0_right : Option (Grid 12) := box14695_9_gram0_rightRows.map Grid.ofRows
private theorem box14695_9_gram0_right_eq : splitChild? row14695Orientation.signs box14695_9_gram0_run0 0 0 2 9 (-115399824534878) true = box14695_9_gram0_right := by decide +kernel

private def box14695_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_9_gram0_left.bind (run row14695Orientation.signs 3 0xa29772933290))).map Grid.toRows)
private def box14695_9_gram1_run0 : Option (Grid 12) := box14695_9_gram1_run0Rows.map Grid.ofRows
private theorem box14695_9_gram1_run0_eq : (box14695_9_gram0_left.bind (run row14695Orientation.signs 3 0xa29772933290)) = box14695_9_gram1_run0 := by decide +kernel

private theorem box14695_9_gram1_run : box14695_9_gram0_left.bind (run row14695Orientation.signs 3 0xa29772933290) = box14695_9_gram1_run0 :=
  box14695_9_gram1_run0_eq

private def box14695_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_9_gram1_run0 0 0 2 3 (76405125552456) false).map Grid.toRows)
private def box14695_9_gram1_left : Option (Grid 12) := box14695_9_gram1_leftRows.map Grid.ofRows
private theorem box14695_9_gram1_left_eq : splitChild? row14695Orientation.signs box14695_9_gram1_run0 0 0 2 3 (76405125552456) false = box14695_9_gram1_left := by decide +kernel

private def box14695_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_9_gram1_run0 0 0 2 3 (76405125552456) true).map Grid.toRows)
private def box14695_9_gram1_right : Option (Grid 12) := box14695_9_gram1_rightRows.map Grid.ofRows
private theorem box14695_9_gram1_right_eq : splitChild? row14695Orientation.signs box14695_9_gram1_run0 0 0 2 3 (76405125552456) true = box14695_9_gram1_right := by decide +kernel

private theorem box14695_9_gram2_run : box14695_9_gram1_left.bind (run row14695Orientation.signs 0 0x0) = box14695_9_gram1_left :=
  run_from_zero row14695Orientation.signs 0 box14695_9_gram1_left

private def box14695_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_9_gram1_left 0 0 2 9 (-161441033371360) false).map Grid.toRows)
private def box14695_9_gram2_left : Option (Grid 12) := box14695_9_gram2_leftRows.map Grid.ofRows
private theorem box14695_9_gram2_left_eq : splitChild? row14695Orientation.signs box14695_9_gram1_left 0 0 2 9 (-161441033371360) false = box14695_9_gram2_left := by decide +kernel

private def box14695_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_9_gram1_left 0 0 2 9 (-161441033371360) true).map Grid.toRows)
private def box14695_9_gram2_right : Option (Grid 12) := box14695_9_gram2_rightRows.map Grid.ofRows
private theorem box14695_9_gram2_right_eq : splitChild? row14695Orientation.signs box14695_9_gram1_left 0 0 2 9 (-161441033371360) true = box14695_9_gram2_right := by decide +kernel

private def box14695_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_9_gram2_left.bind (run row14695Orientation.signs 32 0xa08686a28692a682a862a08186a0a890a290a680a180a2968296928382738692a092a6829052603286a095a032985098a2968296a682a08186a095a0a290a680a180a081a180a0548692a0924031a296a6824391a2968296947586927490a69794758273507376536532603275985098a29782963296759372939532))).map Grid.toRows)
private def box14695_9_gram3_run0 : Option (Grid 12) := box14695_9_gram3_run0Rows.map Grid.ofRows
private theorem box14695_9_gram3_run0_eq : (box14695_9_gram2_left.bind (run row14695Orientation.signs 32 0xa08686a28692a682a862a08186a0a890a290a680a180a2968296928382738692a092a6829052603286a095a032985098a2968296a682a08186a095a0a290a680a180a081a180a0548692a0924031a296a6824391a2968296947586927490a69794758273507376536532603275985098a29782963296759372939532)) = box14695_9_gram3_run0 := by decide +kernel

private def box14695_9_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_9_gram3_run0.bind (run row14695Orientation.signs 30 0xa08686a28692a682a862a08186a0a890a290a680a180a2968296928382738692a092a6829052603286a095a032985098a2968296a682a08186a095a0))).map Grid.toRows)
private def box14695_9_gram3_run32 : Option (Grid 12) := box14695_9_gram3_run32Rows.map Grid.ofRows
private theorem box14695_9_gram3_run32_eq : (box14695_9_gram3_run0.bind (run row14695Orientation.signs 30 0xa08686a28692a682a862a08186a0a890a290a680a180a2968296928382738692a092a6829052603286a095a032985098a2968296a682a08186a095a0)) = box14695_9_gram3_run32 := by decide +kernel

private theorem box14695_9_gram3_run : box14695_9_gram2_left.bind (run row14695Orientation.signs 62 0xa08686a28692a682a862a08186a0a890a290a680a180a2968296928382738692a092a6829052603286a095a032985098a2968296a682a08186a095a0a290a680a180a081a180a0548692a0924031a296a6824391a2968296947586927490a69794758273507376536532603275985098a29782963296759372939532) = box14695_9_gram3_run32 :=
  run_from_eq row14695Orientation.signs 32 30 0xa08686a28692a682a862a08186a0a890a290a680a180a2968296928382738692a092a6829052603286a095a032985098a2968296a682a08186a095a0a290a680a180a081a180a0548692a0924031a296a6824391a2968296947586927490a69794758273507376536532603275985098a29782963296759372939532 box14695_9_gram3_run0_eq (box14695_9_gram3_run32_eq)

def box14695_9_gram3 : Tree 12 := .close 62 0xa08686a28692a682a862a08186a0a890a290a680a180a2968296928382738692a092a6829052603286a095a032985098a2968296a682a08186a095a0a290a680a180a081a180a0548692a0924031a296a6824391a2968296947586927490a69794758273507376536532603275985098a29782963296759372939532
private theorem box14695_9_gram3_checked : box14695_9_gram3.checkToFrom row14695Orientation.signs (fun _ => false) box14695_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box14695_9_gram3_run (by decide +kernel)

private def box14695_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_9_gram2_right.bind (run row14695Orientation.signs 1 0xa296))).map Grid.toRows)
private def box14695_9_gram4_run0 : Option (Grid 12) := box14695_9_gram4_run0Rows.map Grid.ofRows
private theorem box14695_9_gram4_run0_eq : (box14695_9_gram2_right.bind (run row14695Orientation.signs 1 0xa296)) = box14695_9_gram4_run0 := by decide +kernel

private theorem box14695_9_gram4_run : box14695_9_gram2_right.bind (run row14695Orientation.signs 1 0xa296) = box14695_9_gram4_run0 :=
  box14695_9_gram4_run0_eq

private def box14695_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_9_gram4_run0 0 0 2 3 (49861266207185) false).map Grid.toRows)
private def box14695_9_gram4_left : Option (Grid 12) := box14695_9_gram4_leftRows.map Grid.ofRows
private theorem box14695_9_gram4_left_eq : splitChild? row14695Orientation.signs box14695_9_gram4_run0 0 0 2 3 (49861266207185) false = box14695_9_gram4_left := by decide +kernel

private def box14695_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_9_gram4_run0 0 0 2 3 (49861266207185) true).map Grid.toRows)
private def box14695_9_gram4_right : Option (Grid 12) := box14695_9_gram4_rightRows.map Grid.ofRows
private theorem box14695_9_gram4_right_eq : splitChild? row14695Orientation.signs box14695_9_gram4_run0 0 0 2 3 (49861266207185) true = box14695_9_gram4_right := by decide +kernel

private def box14695_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_9_gram4_left.bind (run row14695Orientation.signs 4 0x6130827360322130))).map Grid.toRows)
private def box14695_9_gram5_run0 : Option (Grid 12) := box14695_9_gram5_run0Rows.map Grid.ofRows
private theorem box14695_9_gram5_run0_eq : (box14695_9_gram4_left.bind (run row14695Orientation.signs 4 0x6130827360322130)) = box14695_9_gram5_run0 := by decide +kernel

private theorem box14695_9_gram5_run : box14695_9_gram4_left.bind (run row14695Orientation.signs 4 0x6130827360322130) = box14695_9_gram5_run0 :=
  box14695_9_gram5_run0_eq

private def box14695_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_9_gram5_run0 0 0 2 9 (-138420428953119) false).map Grid.toRows)
private def box14695_9_gram5_left : Option (Grid 12) := box14695_9_gram5_leftRows.map Grid.ofRows
private theorem box14695_9_gram5_left_eq : splitChild? row14695Orientation.signs box14695_9_gram5_run0 0 0 2 9 (-138420428953119) false = box14695_9_gram5_left := by decide +kernel

private def box14695_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_9_gram5_run0 0 0 2 9 (-138420428953119) true).map Grid.toRows)
private def box14695_9_gram5_right : Option (Grid 12) := box14695_9_gram5_rightRows.map Grid.ofRows
private theorem box14695_9_gram5_right_eq : splitChild? row14695Orientation.signs box14695_9_gram5_run0 0 0 2 9 (-138420428953119) true = box14695_9_gram5_right := by decide +kernel

private def box14695_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_9_gram5_left.bind (run row14695Orientation.signs 26 0xa062a632a231a031a321a18060a921a8a397a793a692a392a092a2968273a632a281a081a397a297a097a79382937293a193a392))).map Grid.toRows)
private def box14695_9_gram6_run0 : Option (Grid 12) := box14695_9_gram6_run0Rows.map Grid.ofRows
private theorem box14695_9_gram6_run0_eq : (box14695_9_gram5_left.bind (run row14695Orientation.signs 26 0xa062a632a231a031a321a18060a921a8a397a793a692a392a092a2968273a632a281a081a397a297a097a79382937293a193a392)) = box14695_9_gram6_run0 := by decide +kernel

private theorem box14695_9_gram6_run : box14695_9_gram5_left.bind (run row14695Orientation.signs 26 0xa062a632a231a031a321a18060a921a8a397a793a692a392a092a2968273a632a281a081a397a297a097a79382937293a193a392) = box14695_9_gram6_run0 :=
  box14695_9_gram6_run0_eq

def box14695_9_gram6 : Tree 12 := .close 26 0xa062a632a231a031a321a18060a921a8a397a793a692a392a092a2968273a632a281a081a397a297a097a79382937293a193a392
private theorem box14695_9_gram6_checked : box14695_9_gram6.checkToFrom row14695Orientation.signs (fun _ => false) box14695_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box14695_9_gram6_run (by decide +kernel)

private def box14695_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_9_gram5_right.bind (run row14695Orientation.signs 32 0xa154a532a1325132a321a18021a8a397a092a132a281a081a031a72121a8a297a296a792a132a68161a9a397a7937293a1938692a392613261807298a29682938692))).map Grid.toRows)
private def box14695_9_gram7_run0 : Option (Grid 12) := box14695_9_gram7_run0Rows.map Grid.ofRows
private theorem box14695_9_gram7_run0_eq : (box14695_9_gram5_right.bind (run row14695Orientation.signs 32 0xa154a532a1325132a321a18021a8a397a092a132a281a081a031a72121a8a297a296a792a132a68161a9a397a7937293a1938692a392613261807298a29682938692)) = box14695_9_gram7_run0 := by decide +kernel

private def box14695_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_9_gram7_run0.bind (run row14695Orientation.signs 1 0xa154))).map Grid.toRows)
private def box14695_9_gram7_run32 : Option (Grid 12) := box14695_9_gram7_run32Rows.map Grid.ofRows
private theorem box14695_9_gram7_run32_eq : (box14695_9_gram7_run0.bind (run row14695Orientation.signs 1 0xa154)) = box14695_9_gram7_run32 := by decide +kernel

private theorem box14695_9_gram7_run : box14695_9_gram5_right.bind (run row14695Orientation.signs 33 0xa154a532a1325132a321a18021a8a397a092a132a281a081a031a72121a8a297a296a792a132a68161a9a397a7937293a1938692a392613261807298a29682938692) = box14695_9_gram7_run32 :=
  run_from_eq row14695Orientation.signs 32 1 0xa154a532a1325132a321a18021a8a397a092a132a281a081a031a72121a8a297a296a792a132a68161a9a397a7937293a1938692a392613261807298a29682938692 box14695_9_gram7_run0_eq (box14695_9_gram7_run32_eq)

def box14695_9_gram7 : Tree 12 := .close 33 0xa154a532a1325132a321a18021a8a397a092a132a281a081a031a72121a8a297a296a792a132a68161a9a397a7937293a1938692a392613261807298a29682938692
private theorem box14695_9_gram7_checked : box14695_9_gram7.checkToFrom row14695Orientation.signs (fun _ => false) box14695_9_gram5_right = true :=
  Tree.checkToFrom_close_eq box14695_9_gram7_run (by decide +kernel)

def box14695_9_gram5 : Tree 12 := .split 4 0x6130827360322130 2 9 (-138420428953119) box14695_9_gram6 box14695_9_gram7
private theorem box14695_9_gram5_checked : box14695_9_gram5.checkToFrom row14695Orientation.signs (fun _ => false) box14695_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box14695_9_gram5_run box14695_9_gram5_left_eq box14695_9_gram5_right_eq box14695_9_gram6_checked box14695_9_gram7_checked

private def box14695_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_9_gram4_right.bind (run row14695Orientation.signs 3 0xa28182312130))).map Grid.toRows)
private def box14695_9_gram8_run0 : Option (Grid 12) := box14695_9_gram8_run0Rows.map Grid.ofRows
private theorem box14695_9_gram8_run0_eq : (box14695_9_gram4_right.bind (run row14695Orientation.signs 3 0xa28182312130)) = box14695_9_gram8_run0 := by decide +kernel

private theorem box14695_9_gram8_run : box14695_9_gram4_right.bind (run row14695Orientation.signs 3 0xa28182312130) = box14695_9_gram8_run0 :=
  box14695_9_gram8_run0_eq

def box14695_9_gram8 : Tree 12 := .close 3 0xa28182312130
private theorem box14695_9_gram8_checked : box14695_9_gram8.checkToFrom row14695Orientation.signs (fun _ => false) box14695_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box14695_9_gram8_run (by decide +kernel)

def box14695_9_gram4 : Tree 12 := .split 1 0xa296 2 3 (49861266207185) box14695_9_gram5 box14695_9_gram8
private theorem box14695_9_gram4_checked : box14695_9_gram4.checkToFrom row14695Orientation.signs (fun _ => false) box14695_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box14695_9_gram4_run box14695_9_gram4_left_eq box14695_9_gram4_right_eq box14695_9_gram5_checked box14695_9_gram8_checked

def box14695_9_gram2 : Tree 12 := .split 0 0x0 2 9 (-161441033371360) box14695_9_gram3 box14695_9_gram4
private theorem box14695_9_gram2_checked : box14695_9_gram2.checkToFrom row14695Orientation.signs (fun _ => false) box14695_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box14695_9_gram2_run box14695_9_gram2_left_eq box14695_9_gram2_right_eq box14695_9_gram3_checked box14695_9_gram4_checked

private def box14695_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_9_gram1_right.bind (run row14695Orientation.signs 13 0xa2858273a263a653a352a5326532a28132418231723021304320))).map Grid.toRows)
private def box14695_9_gram9_run0 : Option (Grid 12) := box14695_9_gram9_run0Rows.map Grid.ofRows
private theorem box14695_9_gram9_run0_eq : (box14695_9_gram1_right.bind (run row14695Orientation.signs 13 0xa2858273a263a653a352a5326532a28132418231723021304320)) = box14695_9_gram9_run0 := by decide +kernel

private theorem box14695_9_gram9_run : box14695_9_gram1_right.bind (run row14695Orientation.signs 13 0xa2858273a263a653a352a5326532a28132418231723021304320) = box14695_9_gram9_run0 :=
  box14695_9_gram9_run0_eq

def box14695_9_gram9 : Tree 12 := .close 13 0xa2858273a263a653a352a5326532a28132418231723021304320
private theorem box14695_9_gram9_checked : box14695_9_gram9.checkToFrom row14695Orientation.signs (fun _ => false) box14695_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box14695_9_gram9_run (by decide +kernel)

def box14695_9_gram1 : Tree 12 := .split 3 0xa29772933290 2 3 (76405125552456) box14695_9_gram2 box14695_9_gram9
private theorem box14695_9_gram1_checked : box14695_9_gram1.checkToFrom row14695Orientation.signs (fun _ => false) box14695_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box14695_9_gram1_run box14695_9_gram1_left_eq box14695_9_gram1_right_eq box14695_9_gram2_checked box14695_9_gram9_checked

private theorem box14695_9_gram10_run : box14695_9_gram0_right.bind (run row14695Orientation.signs 0 0x0) = box14695_9_gram0_right :=
  run_from_zero row14695Orientation.signs 0 box14695_9_gram0_right

private def box14695_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_9_gram0_right 0 0 2 3 (80480235433919) false).map Grid.toRows)
private def box14695_9_gram10_left : Option (Grid 12) := box14695_9_gram10_leftRows.map Grid.ofRows
private theorem box14695_9_gram10_left_eq : splitChild? row14695Orientation.signs box14695_9_gram0_right 0 0 2 3 (80480235433919) false = box14695_9_gram10_left := by decide +kernel

private def box14695_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_9_gram0_right 0 0 2 3 (80480235433919) true).map Grid.toRows)
private def box14695_9_gram10_right : Option (Grid 12) := box14695_9_gram10_rightRows.map Grid.ofRows
private theorem box14695_9_gram10_right_eq : splitChild? row14695Orientation.signs box14695_9_gram0_right 0 0 2 3 (80480235433919) true = box14695_9_gram10_right := by decide +kernel

private def box14695_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_9_gram10_left.bind (run row14695Orientation.signs 1 0x2130))).map Grid.toRows)
private def box14695_9_gram11_run0 : Option (Grid 12) := box14695_9_gram11_run0Rows.map Grid.ofRows
private theorem box14695_9_gram11_run0_eq : (box14695_9_gram10_left.bind (run row14695Orientation.signs 1 0x2130)) = box14695_9_gram11_run0 := by decide +kernel

private theorem box14695_9_gram11_run : box14695_9_gram10_left.bind (run row14695Orientation.signs 1 0x2130) = box14695_9_gram11_run0 :=
  box14695_9_gram11_run0_eq

private def box14695_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_9_gram11_run0 0 0 2 9 (-69358615698396) false).map Grid.toRows)
private def box14695_9_gram11_left : Option (Grid 12) := box14695_9_gram11_leftRows.map Grid.ofRows
private theorem box14695_9_gram11_left_eq : splitChild? row14695Orientation.signs box14695_9_gram11_run0 0 0 2 9 (-69358615698396) false = box14695_9_gram11_left := by decide +kernel

private def box14695_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_9_gram11_run0 0 0 2 9 (-69358615698396) true).map Grid.toRows)
private def box14695_9_gram11_right : Option (Grid 12) := box14695_9_gram11_rightRows.map Grid.ofRows
private theorem box14695_9_gram11_right_eq : splitChild? row14695Orientation.signs box14695_9_gram11_run0 0 0 2 9 (-69358615698396) true = box14695_9_gram11_right := by decide +kernel

private def box14695_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_9_gram11_left.bind (run row14695Orientation.signs 1 0xa296))).map Grid.toRows)
private def box14695_9_gram12_run0 : Option (Grid 12) := box14695_9_gram12_run0Rows.map Grid.ofRows
private theorem box14695_9_gram12_run0_eq : (box14695_9_gram11_left.bind (run row14695Orientation.signs 1 0xa296)) = box14695_9_gram12_run0 := by decide +kernel

private theorem box14695_9_gram12_run : box14695_9_gram11_left.bind (run row14695Orientation.signs 1 0xa296) = box14695_9_gram12_run0 :=
  box14695_9_gram12_run0_eq

private def box14695_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_9_gram12_run0 0 0 2 3 (51898821147916) false).map Grid.toRows)
private def box14695_9_gram12_left : Option (Grid 12) := box14695_9_gram12_leftRows.map Grid.ofRows
private theorem box14695_9_gram12_left_eq : splitChild? row14695Orientation.signs box14695_9_gram12_run0 0 0 2 3 (51898821147916) false = box14695_9_gram12_left := by decide +kernel

private def box14695_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_9_gram12_run0 0 0 2 3 (51898821147916) true).map Grid.toRows)
private def box14695_9_gram12_right : Option (Grid 12) := box14695_9_gram12_rightRows.map Grid.ofRows
private theorem box14695_9_gram12_right_eq : splitChild? row14695Orientation.signs box14695_9_gram12_run0 0 0 2 3 (51898821147916) true = box14695_9_gram12_right := by decide +kernel

private def box14695_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_9_gram12_left.bind (run row14695Orientation.signs 9 0x613221977293613072988293827360322130))).map Grid.toRows)
private def box14695_9_gram13_run0 : Option (Grid 12) := box14695_9_gram13_run0Rows.map Grid.ofRows
private theorem box14695_9_gram13_run0_eq : (box14695_9_gram12_left.bind (run row14695Orientation.signs 9 0x613221977293613072988293827360322130)) = box14695_9_gram13_run0 := by decide +kernel

private theorem box14695_9_gram13_run : box14695_9_gram12_left.bind (run row14695Orientation.signs 9 0x613221977293613072988293827360322130) = box14695_9_gram13_run0 :=
  box14695_9_gram13_run0_eq

private def box14695_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_9_gram13_run0 0 0 2 9 (-92379220116637) false).map Grid.toRows)
private def box14695_9_gram13_left : Option (Grid 12) := box14695_9_gram13_leftRows.map Grid.ofRows
private theorem box14695_9_gram13_left_eq : splitChild? row14695Orientation.signs box14695_9_gram13_run0 0 0 2 9 (-92379220116637) false = box14695_9_gram13_left := by decide +kernel

private def box14695_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14695Orientation.signs box14695_9_gram13_run0 0 0 2 9 (-92379220116637) true).map Grid.toRows)
private def box14695_9_gram13_right : Option (Grid 12) := box14695_9_gram13_rightRows.map Grid.ofRows
private theorem box14695_9_gram13_right_eq : splitChild? row14695Orientation.signs box14695_9_gram13_run0 0 0 2 9 (-92379220116637) true = box14695_9_gram13_right := by decide +kernel

private def box14695_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_9_gram13_left.bind (run row14695Orientation.signs 32 0xa154a532a132a281a321a132a290a397a296a792a392a681a081a031a72161a9a397a296a1725132a681a72161a9a697a297a296a19381937193a79286927692a3929132))).map Grid.toRows)
private def box14695_9_gram14_run0 : Option (Grid 12) := box14695_9_gram14_run0Rows.map Grid.ofRows
private theorem box14695_9_gram14_run0_eq : (box14695_9_gram13_left.bind (run row14695Orientation.signs 32 0xa154a532a132a281a321a132a290a397a296a792a392a681a081a031a72161a9a397a296a1725132a681a72161a9a697a297a296a19381937193a79286927692a3929132)) = box14695_9_gram14_run0 := by decide +kernel

private def box14695_9_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_9_gram14_run0.bind (run row14695Orientation.signs 2 0xa154a532))).map Grid.toRows)
private def box14695_9_gram14_run32 : Option (Grid 12) := box14695_9_gram14_run32Rows.map Grid.ofRows
private theorem box14695_9_gram14_run32_eq : (box14695_9_gram14_run0.bind (run row14695Orientation.signs 2 0xa154a532)) = box14695_9_gram14_run32 := by decide +kernel

private theorem box14695_9_gram14_run : box14695_9_gram13_left.bind (run row14695Orientation.signs 34 0xa154a532a132a281a321a132a290a397a296a792a392a681a081a031a72161a9a397a296a1725132a681a72161a9a697a297a296a19381937193a79286927692a3929132) = box14695_9_gram14_run32 :=
  run_from_eq row14695Orientation.signs 32 2 0xa154a532a132a281a321a132a290a397a296a792a392a681a081a031a72161a9a397a296a1725132a681a72161a9a697a297a296a19381937193a79286927692a3929132 box14695_9_gram14_run0_eq (box14695_9_gram14_run32_eq)

def box14695_9_gram14 : Tree 12 := .close 34 0xa154a532a132a281a321a132a290a397a296a792a392a681a081a031a72161a9a397a296a1725132a681a72161a9a697a297a296a19381937193a79286927692a3929132
private theorem box14695_9_gram14_checked : box14695_9_gram14.checkToFrom row14695Orientation.signs (fun _ => false) box14695_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box14695_9_gram14_run (by decide +kernel)

private def box14695_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_9_gram13_right.bind (run row14695Orientation.signs 6 0x923121303210219772939132))).map Grid.toRows)
private def box14695_9_gram15_run0 : Option (Grid 12) := box14695_9_gram15_run0Rows.map Grid.ofRows
private theorem box14695_9_gram15_run0_eq : (box14695_9_gram13_right.bind (run row14695Orientation.signs 6 0x923121303210219772939132)) = box14695_9_gram15_run0 := by decide +kernel

private theorem box14695_9_gram15_run : box14695_9_gram13_right.bind (run row14695Orientation.signs 6 0x923121303210219772939132) = box14695_9_gram15_run0 :=
  box14695_9_gram15_run0_eq

def box14695_9_gram15 : Tree 12 := .close 6 0x923121303210219772939132
private theorem box14695_9_gram15_checked : box14695_9_gram15.checkToFrom row14695Orientation.signs (fun _ => false) box14695_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box14695_9_gram15_run (by decide +kernel)

def box14695_9_gram13 : Tree 12 := .split 9 0x613221977293613072988293827360322130 2 9 (-92379220116637) box14695_9_gram14 box14695_9_gram15
private theorem box14695_9_gram13_checked : box14695_9_gram13.checkToFrom row14695Orientation.signs (fun _ => false) box14695_9_gram12_left = true :=
  Tree.checkToFrom_split_eq box14695_9_gram13_run box14695_9_gram13_left_eq box14695_9_gram13_right_eq box14695_9_gram14_checked box14695_9_gram15_checked

private def box14695_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_9_gram12_right.bind (run row14695Orientation.signs 5 0xa792a281823172302130))).map Grid.toRows)
private def box14695_9_gram16_run0 : Option (Grid 12) := box14695_9_gram16_run0Rows.map Grid.ofRows
private theorem box14695_9_gram16_run0_eq : (box14695_9_gram12_right.bind (run row14695Orientation.signs 5 0xa792a281823172302130)) = box14695_9_gram16_run0 := by decide +kernel

private theorem box14695_9_gram16_run : box14695_9_gram12_right.bind (run row14695Orientation.signs 5 0xa792a281823172302130) = box14695_9_gram16_run0 :=
  box14695_9_gram16_run0_eq

def box14695_9_gram16 : Tree 12 := .close 5 0xa792a281823172302130
private theorem box14695_9_gram16_checked : box14695_9_gram16.checkToFrom row14695Orientation.signs (fun _ => false) box14695_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box14695_9_gram16_run (by decide +kernel)

def box14695_9_gram12 : Tree 12 := .split 1 0xa296 2 3 (51898821147916) box14695_9_gram13 box14695_9_gram16
private theorem box14695_9_gram12_checked : box14695_9_gram12.checkToFrom row14695Orientation.signs (fun _ => false) box14695_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box14695_9_gram12_run box14695_9_gram12_left_eq box14695_9_gram12_right_eq box14695_9_gram13_checked box14695_9_gram16_checked

private def box14695_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_9_gram11_right.bind (run row14695Orientation.signs 8 0x97217290213032107298829321939132))).map Grid.toRows)
private def box14695_9_gram17_run0 : Option (Grid 12) := box14695_9_gram17_run0Rows.map Grid.ofRows
private theorem box14695_9_gram17_run0_eq : (box14695_9_gram11_right.bind (run row14695Orientation.signs 8 0x97217290213032107298829321939132)) = box14695_9_gram17_run0 := by decide +kernel

private theorem box14695_9_gram17_run : box14695_9_gram11_right.bind (run row14695Orientation.signs 8 0x97217290213032107298829321939132) = box14695_9_gram17_run0 :=
  box14695_9_gram17_run0_eq

def box14695_9_gram17 : Tree 12 := .close 8 0x97217290213032107298829321939132
private theorem box14695_9_gram17_checked : box14695_9_gram17.checkToFrom row14695Orientation.signs (fun _ => false) box14695_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box14695_9_gram17_run (by decide +kernel)

def box14695_9_gram11 : Tree 12 := .split 1 0x2130 2 9 (-69358615698396) box14695_9_gram12 box14695_9_gram17
private theorem box14695_9_gram11_checked : box14695_9_gram11.checkToFrom row14695Orientation.signs (fun _ => false) box14695_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box14695_9_gram11_run box14695_9_gram11_left_eq box14695_9_gram11_right_eq box14695_9_gram12_checked box14695_9_gram17_checked

private def box14695_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14695_9_gram10_right.bind (run row14695Orientation.signs 9 0x21a8a297a296927382733241723021304320))).map Grid.toRows)
private def box14695_9_gram18_run0 : Option (Grid 12) := box14695_9_gram18_run0Rows.map Grid.ofRows
private theorem box14695_9_gram18_run0_eq : (box14695_9_gram10_right.bind (run row14695Orientation.signs 9 0x21a8a297a296927382733241723021304320)) = box14695_9_gram18_run0 := by decide +kernel

private theorem box14695_9_gram18_run : box14695_9_gram10_right.bind (run row14695Orientation.signs 9 0x21a8a297a296927382733241723021304320) = box14695_9_gram18_run0 :=
  box14695_9_gram18_run0_eq

def box14695_9_gram18 : Tree 12 := .close 9 0x21a8a297a296927382733241723021304320
private theorem box14695_9_gram18_checked : box14695_9_gram18.checkToFrom row14695Orientation.signs (fun _ => false) box14695_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box14695_9_gram18_run (by decide +kernel)

def box14695_9_gram10 : Tree 12 := .split 0 0x0 2 3 (80480235433919) box14695_9_gram11 box14695_9_gram18
private theorem box14695_9_gram10_checked : box14695_9_gram10.checkToFrom row14695Orientation.signs (fun _ => false) box14695_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box14695_9_gram10_run box14695_9_gram10_left_eq box14695_9_gram10_right_eq box14695_9_gram11_checked box14695_9_gram18_checked

def box14695_9_gram0 : Tree 12 := .split 7 0x74a8a697a5844253403132607230 2 9 (-115399824534878) box14695_9_gram1 box14695_9_gram10
private theorem box14695_9_gram0_checked : box14695_9_gram0.checkToFrom row14695Orientation.signs (fun _ => false) box14695_9_start = true :=
  Tree.checkToFrom_split_eq box14695_9_gram0_run box14695_9_gram0_left_eq box14695_9_gram0_right_eq box14695_9_gram1_checked box14695_9_gram10_checked

def box14695_9 : CoherenceTree 12 := .box box14695_9_gram0

theorem box14695_9_checked : box14695_9.withAngles row14695Pattern row14695Orientation.signs row14695Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14695Pattern) (s := row14695Orientation.signs) (cuts := row14695Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box14695_9_gram0)
    box14695_9_start_eq box14695_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
