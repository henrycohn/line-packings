module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30343Box13.Bounds

/-! # Gram checks for row 30343 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30343_13_gram13_run : box30343_13_gram1_right.bind (run row30343Orientation.signs 0 0x0) = box30343_13_gram1_right :=
  run_from_zero row30343Orientation.signs 0 box30343_13_gram1_right

private def box30343_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram1_right 0 0 4 7 (-72912289361007) false).map Grid.toRows)
private def box30343_13_gram13_left : Option (Grid 12) := box30343_13_gram13_leftRows.map Grid.ofRows
private theorem box30343_13_gram13_left_eq : splitChild? row30343Orientation.signs box30343_13_gram1_right 0 0 4 7 (-72912289361007) false = box30343_13_gram13_left := by decide +kernel

private def box30343_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram1_right 0 0 4 7 (-72912289361007) true).map Grid.toRows)
private def box30343_13_gram13_right : Option (Grid 12) := box30343_13_gram13_rightRows.map Grid.ofRows
private theorem box30343_13_gram13_right_eq : splitChild? row30343Orientation.signs box30343_13_gram1_right 0 0 4 7 (-72912289361007) true = box30343_13_gram13_right := by decide +kernel

private def box30343_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram13_left.bind (run row30343Orientation.signs 11 0x769474ba64a9a9b4ba7474baba7474baa9b84397ba74))).map Grid.toRows)
private def box30343_13_gram14_run0 : Option (Grid 12) := box30343_13_gram14_run0Rows.map Grid.ofRows
private theorem box30343_13_gram14_run0_eq : (box30343_13_gram13_left.bind (run row30343Orientation.signs 11 0x769474ba64a9a9b4ba7474baba7474baa9b84397ba74)) = box30343_13_gram14_run0 := by decide +kernel

private theorem box30343_13_gram14_run : box30343_13_gram13_left.bind (run row30343Orientation.signs 11 0x769474ba64a9a9b4ba7474baba7474baa9b84397ba74) = box30343_13_gram14_run0 :=
  box30343_13_gram14_run0_eq

private def box30343_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram14_run0 0 0 1 7 (-112270326911979) false).map Grid.toRows)
private def box30343_13_gram14_left : Option (Grid 12) := box30343_13_gram14_leftRows.map Grid.ofRows
private theorem box30343_13_gram14_left_eq : splitChild? row30343Orientation.signs box30343_13_gram14_run0 0 0 1 7 (-112270326911979) false = box30343_13_gram14_left := by decide +kernel

private def box30343_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram14_run0 0 0 1 7 (-112270326911979) true).map Grid.toRows)
private def box30343_13_gram14_right : Option (Grid 12) := box30343_13_gram14_rightRows.map Grid.ofRows
private theorem box30343_13_gram14_right_eq : splitChild? row30343Orientation.signs box30343_13_gram14_run0 0 0 1 7 (-112270326911979) true = box30343_13_gram14_right := by decide +kernel

private def box30343_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram14_left.bind (run row30343Orientation.signs 24 0x75b4547175b4547175b4547175b4547175b4547175b495a4a894a39474ba92a6a9b4a5b4ba7454714071704174baba74))).map Grid.toRows)
private def box30343_13_gram15_run0 : Option (Grid 12) := box30343_13_gram15_run0Rows.map Grid.ofRows
private theorem box30343_13_gram15_run0_eq : (box30343_13_gram14_left.bind (run row30343Orientation.signs 24 0x75b4547175b4547175b4547175b4547175b4547175b495a4a894a39474ba92a6a9b4a5b4ba7454714071704174baba74)) = box30343_13_gram15_run0 := by decide +kernel

private theorem box30343_13_gram15_run : box30343_13_gram14_left.bind (run row30343Orientation.signs 24 0x75b4547175b4547175b4547175b4547175b4547175b495a4a894a39474ba92a6a9b4a5b4ba7454714071704174baba74) = box30343_13_gram15_run0 :=
  box30343_13_gram15_run0_eq

private def box30343_13_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram15_run0 0 0 4 7 (-86510267719311) false).map Grid.toRows)
private def box30343_13_gram15_left : Option (Grid 12) := box30343_13_gram15_leftRows.map Grid.ofRows
private theorem box30343_13_gram15_left_eq : splitChild? row30343Orientation.signs box30343_13_gram15_run0 0 0 4 7 (-86510267719311) false = box30343_13_gram15_left := by decide +kernel

private def box30343_13_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram15_run0 0 0 4 7 (-86510267719311) true).map Grid.toRows)
private def box30343_13_gram15_right : Option (Grid 12) := box30343_13_gram15_rightRows.map Grid.ofRows
private theorem box30343_13_gram15_right_eq : splitChild? row30343Orientation.signs box30343_13_gram15_run0 0 0 4 7 (-86510267719311) true = box30343_13_gram15_right := by decide +kernel

private def box30343_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram15_left.bind (run row30343Orientation.signs 32 0x4053504350625342547142314031321074ba43b865a853b73197b387608742b621b621b597b487b4a5b475b476a4b1a491a4a894b6946184ba74b174a17461748043547140714251704185ba74ba86a964a993b843b8b6a876a864a8b3a7b387a38742a6a296b295a9b4a8b487b4a5b495b475b481b461a4ba74b1745471))).map Grid.toRows)
private def box30343_13_gram16_run0 : Option (Grid 12) := box30343_13_gram16_run0Rows.map Grid.ofRows
private theorem box30343_13_gram16_run0_eq : (box30343_13_gram15_left.bind (run row30343Orientation.signs 32 0x4053504350625342547142314031321074ba43b865a853b73197b387608742b621b621b597b487b4a5b475b476a4b1a491a4a894b6946184ba74b174a17461748043547140714251704185ba74ba86a964a993b843b8b6a876a864a8b3a7b387a38742a6a296b295a9b4a8b487b4a5b495b475b481b461a4ba74b1745471)) = box30343_13_gram16_run0 := by decide +kernel

private def box30343_13_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram16_run0.bind (run row30343Orientation.signs 31 0x4053504350625342547142314031321074ba43b865a853b73197b387608742b621b621b597b487b4a5b475b476a4b1a491a4a894b6946184ba74b174a174))).map Grid.toRows)
private def box30343_13_gram16_run32 : Option (Grid 12) := box30343_13_gram16_run32Rows.map Grid.ofRows
private theorem box30343_13_gram16_run32_eq : (box30343_13_gram16_run0.bind (run row30343Orientation.signs 31 0x4053504350625342547142314031321074ba43b865a853b73197b387608742b621b621b597b487b4a5b475b476a4b1a491a4a894b6946184ba74b174a174)) = box30343_13_gram16_run32 := by decide +kernel

private theorem box30343_13_gram16_run : box30343_13_gram15_left.bind (run row30343Orientation.signs 63 0x4053504350625342547142314031321074ba43b865a853b73197b387608742b621b621b597b487b4a5b475b476a4b1a491a4a894b6946184ba74b174a17461748043547140714251704185ba74ba86a964a993b843b8b6a876a864a8b3a7b387a38742a6a296b295a9b4a8b487b4a5b495b475b481b461a4ba74b1745471) = box30343_13_gram16_run32 :=
  run_from_eq row30343Orientation.signs 32 31 0x4053504350625342547142314031321074ba43b865a853b73197b387608742b621b621b597b487b4a5b475b476a4b1a491a4a894b6946184ba74b174a17461748043547140714251704185ba74ba86a964a993b843b8b6a876a864a8b3a7b387a38742a6a296b295a9b4a8b487b4a5b495b475b481b461a4ba74b1745471 box30343_13_gram16_run0_eq (box30343_13_gram16_run32_eq)

def box30343_13_gram16 : Tree 12 := .close 63 0x4053504350625342547142314031321074ba43b865a853b73197b387608742b621b621b597b487b4a5b475b476a4b1a491a4a894b6946184ba74b174a17461748043547140714251704185ba74ba86a964a993b843b8b6a876a864a8b3a7b387a38742a6a296b295a9b4a8b487b4a5b495b475b481b461a4ba74b1745471
private theorem box30343_13_gram16_checked : box30343_13_gram16.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram15_left = true :=
  Tree.checkToFrom_close_eq box30343_13_gram16_run (by decide +kernel)

private def box30343_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram15_right.bind (run row30343Orientation.signs 32 0x9310319790879076807676a491a46074709380739062605290415041403164a993b843b876a865a831b73197b387938792a6a9b4a8b497b487b4a5b485b491a4ba74b174a1745471))).map Grid.toRows)
private def box30343_13_gram17_run0 : Option (Grid 12) := box30343_13_gram17_run0Rows.map Grid.ofRows
private theorem box30343_13_gram17_run0_eq : (box30343_13_gram15_right.bind (run row30343Orientation.signs 32 0x9310319790879076807676a491a46074709380739062605290415041403164a993b843b876a865a831b73197b387938792a6a9b4a8b497b487b4a5b485b491a4ba74b174a1745471)) = box30343_13_gram17_run0 := by decide +kernel

private def box30343_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram17_run0.bind (run row30343Orientation.signs 4 0x9310319790879076))).map Grid.toRows)
private def box30343_13_gram17_run32 : Option (Grid 12) := box30343_13_gram17_run32Rows.map Grid.ofRows
private theorem box30343_13_gram17_run32_eq : (box30343_13_gram17_run0.bind (run row30343Orientation.signs 4 0x9310319790879076)) = box30343_13_gram17_run32 := by decide +kernel

private theorem box30343_13_gram17_run : box30343_13_gram15_right.bind (run row30343Orientation.signs 36 0x9310319790879076807676a491a46074709380739062605290415041403164a993b843b876a865a831b73197b387938792a6a9b4a8b497b487b4a5b485b491a4ba74b174a1745471) = box30343_13_gram17_run32 :=
  run_from_eq row30343Orientation.signs 32 4 0x9310319790879076807676a491a46074709380739062605290415041403164a993b843b876a865a831b73197b387938792a6a9b4a8b497b487b4a5b485b491a4ba74b174a1745471 box30343_13_gram17_run0_eq (box30343_13_gram17_run32_eq)

def box30343_13_gram17 : Tree 12 := .close 36 0x9310319790879076807676a491a46074709380739062605290415041403164a993b843b876a865a831b73197b387938792a6a9b4a8b497b487b4a5b485b491a4ba74b174a1745471
private theorem box30343_13_gram17_checked : box30343_13_gram17.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram15_right = true :=
  Tree.checkToFrom_close_eq box30343_13_gram17_run (by decide +kernel)

def box30343_13_gram15 : Tree 12 := .split 24 0x75b4547175b4547175b4547175b4547175b4547175b495a4a894a39474ba92a6a9b4a5b4ba7454714071704174baba74 4 7 (-86510267719311) box30343_13_gram16 box30343_13_gram17
private theorem box30343_13_gram15_checked : box30343_13_gram15.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram14_left = true :=
  Tree.checkToFrom_split_eq box30343_13_gram15_run box30343_13_gram15_left_eq box30343_13_gram15_right_eq box30343_13_gram16_checked box30343_13_gram17_checked

private def box30343_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram14_right.bind (run row30343Orientation.signs 12 0x74baa894a3949184ba7474baa9b481b481a4a894ba74a174))).map Grid.toRows)
private def box30343_13_gram18_run0 : Option (Grid 12) := box30343_13_gram18_run0Rows.map Grid.ofRows
private theorem box30343_13_gram18_run0_eq : (box30343_13_gram14_right.bind (run row30343Orientation.signs 12 0x74baa894a3949184ba7474baa9b481b481a4a894ba74a174)) = box30343_13_gram18_run0 := by decide +kernel

private theorem box30343_13_gram18_run : box30343_13_gram14_right.bind (run row30343Orientation.signs 12 0x74baa894a3949184ba7474baa9b481b481a4a894ba74a174) = box30343_13_gram18_run0 :=
  box30343_13_gram18_run0_eq

private def box30343_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram18_run0 0 0 4 7 (-86510267719311) false).map Grid.toRows)
private def box30343_13_gram18_left : Option (Grid 12) := box30343_13_gram18_leftRows.map Grid.ofRows
private theorem box30343_13_gram18_left_eq : splitChild? row30343Orientation.signs box30343_13_gram18_run0 0 0 4 7 (-86510267719311) false = box30343_13_gram18_left := by decide +kernel

private def box30343_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram18_run0 0 0 4 7 (-86510267719311) true).map Grid.toRows)
private def box30343_13_gram18_right : Option (Grid 12) := box30343_13_gram18_rightRows.map Grid.ofRows
private theorem box30343_13_gram18_right_eq : splitChild? row30343Orientation.signs box30343_13_gram18_run0 0 0 4 7 (-86510267719311) true = box30343_13_gram18_right := by decide +kernel

private def box30343_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram18_left.bind (run row30343Orientation.signs 32 0x7096907697b4607470649052605250419031403174ba64a993b843b876a865a831979587b38792a6a296a9b497b487b4a5b495a4a8949184ba7454b170919041403174ba86a993b843b8b3a73197b387a387a9b4a8b497b487b4a5b475b481b4b1a4ba74a174))).map Grid.toRows)
private def box30343_13_gram19_run0 : Option (Grid 12) := box30343_13_gram19_run0Rows.map Grid.ofRows
private theorem box30343_13_gram19_run0_eq : (box30343_13_gram18_left.bind (run row30343Orientation.signs 32 0x7096907697b4607470649052605250419031403174ba64a993b843b876a865a831979587b38792a6a296a9b497b487b4a5b495a4a8949184ba7454b170919041403174ba86a993b843b8b3a73197b387a387a9b4a8b497b487b4a5b475b481b4b1a4ba74a174)) = box30343_13_gram19_run0 := by decide +kernel

private def box30343_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram19_run0.bind (run row30343Orientation.signs 19 0x7096907697b4607470649052605250419031403174ba64a993b843b876a865a831979587b387))).map Grid.toRows)
private def box30343_13_gram19_run32 : Option (Grid 12) := box30343_13_gram19_run32Rows.map Grid.ofRows
private theorem box30343_13_gram19_run32_eq : (box30343_13_gram19_run0.bind (run row30343Orientation.signs 19 0x7096907697b4607470649052605250419031403174ba64a993b843b876a865a831979587b387)) = box30343_13_gram19_run32 := by decide +kernel

private theorem box30343_13_gram19_run : box30343_13_gram18_left.bind (run row30343Orientation.signs 51 0x7096907697b4607470649052605250419031403174ba64a993b843b876a865a831979587b38792a6a296a9b497b487b4a5b495a4a8949184ba7454b170919041403174ba86a993b843b8b3a73197b387a387a9b4a8b497b487b4a5b475b481b4b1a4ba74a174) = box30343_13_gram19_run32 :=
  run_from_eq row30343Orientation.signs 32 19 0x7096907697b4607470649052605250419031403174ba64a993b843b876a865a831979587b38792a6a296a9b497b487b4a5b495a4a8949184ba7454b170919041403174ba86a993b843b8b3a73197b387a387a9b4a8b497b487b4a5b475b481b4b1a4ba74a174 box30343_13_gram19_run0_eq (box30343_13_gram19_run32_eq)

def box30343_13_gram19 : Tree 12 := .close 51 0x7096907697b4607470649052605250419031403174ba64a993b843b876a865a831979587b38792a6a296a9b497b487b4a5b495a4a8949184ba7454b170919041403174ba86a993b843b8b3a73197b387a387a9b4a8b497b487b4a5b475b481b4b1a4ba74a174
private theorem box30343_13_gram19_checked : box30343_13_gram19.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box30343_13_gram19_run (by decide +kernel)

private def box30343_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram18_right.bind (run row30343Orientation.signs 31 0x4053504350625471403165a853b73197a5b475b460b4a894b6949174b0435471b041403186a964a993b843b83197b3879387a9b497b487b475b4ba745471))).map Grid.toRows)
private def box30343_13_gram20_run0 : Option (Grid 12) := box30343_13_gram20_run0Rows.map Grid.ofRows
private theorem box30343_13_gram20_run0_eq : (box30343_13_gram18_right.bind (run row30343Orientation.signs 31 0x4053504350625471403165a853b73197a5b475b460b4a894b6949174b0435471b041403186a964a993b843b83197b3879387a9b497b487b475b4ba745471)) = box30343_13_gram20_run0 := by decide +kernel

private theorem box30343_13_gram20_run : box30343_13_gram18_right.bind (run row30343Orientation.signs 31 0x4053504350625471403165a853b73197a5b475b460b4a894b6949174b0435471b041403186a964a993b843b83197b3879387a9b497b487b475b4ba745471) = box30343_13_gram20_run0 :=
  box30343_13_gram20_run0_eq

def box30343_13_gram20 : Tree 12 := .close 31 0x4053504350625471403165a853b73197a5b475b460b4a894b6949174b0435471b041403186a964a993b843b83197b3879387a9b497b487b475b4ba745471
private theorem box30343_13_gram20_checked : box30343_13_gram20.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box30343_13_gram20_run (by decide +kernel)

def box30343_13_gram18 : Tree 12 := .split 12 0x74baa894a3949184ba7474baa9b481b481a4a894ba74a174 4 7 (-86510267719311) box30343_13_gram19 box30343_13_gram20
private theorem box30343_13_gram18_checked : box30343_13_gram18.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram14_right = true :=
  Tree.checkToFrom_split_eq box30343_13_gram18_run box30343_13_gram18_left_eq box30343_13_gram18_right_eq box30343_13_gram19_checked box30343_13_gram20_checked

def box30343_13_gram14 : Tree 12 := .split 11 0x769474ba64a9a9b4ba7474baba7474baa9b84397ba74 1 7 (-112270326911979) box30343_13_gram15 box30343_13_gram18
private theorem box30343_13_gram14_checked : box30343_13_gram14.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box30343_13_gram14_run box30343_13_gram14_left_eq box30343_13_gram14_right_eq box30343_13_gram15_checked box30343_13_gram18_checked

private def box30343_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram13_right.bind (run row30343Orientation.signs 4 0x8073b38787b48794))).map Grid.toRows)
private def box30343_13_gram21_run0 : Option (Grid 12) := box30343_13_gram21_run0Rows.map Grid.ofRows
private theorem box30343_13_gram21_run0_eq : (box30343_13_gram13_right.bind (run row30343Orientation.signs 4 0x8073b38787b48794)) = box30343_13_gram21_run0 := by decide +kernel

private theorem box30343_13_gram21_run : box30343_13_gram13_right.bind (run row30343Orientation.signs 4 0x8073b38787b48794) = box30343_13_gram21_run0 :=
  box30343_13_gram21_run0_eq

private def box30343_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram21_run0 0 0 1 7 (-112270326911979) false).map Grid.toRows)
private def box30343_13_gram21_left : Option (Grid 12) := box30343_13_gram21_leftRows.map Grid.ofRows
private theorem box30343_13_gram21_left_eq : splitChild? row30343Orientation.signs box30343_13_gram21_run0 0 0 1 7 (-112270326911979) false = box30343_13_gram21_left := by decide +kernel

private def box30343_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram21_run0 0 0 1 7 (-112270326911979) true).map Grid.toRows)
private def box30343_13_gram21_right : Option (Grid 12) := box30343_13_gram21_rightRows.map Grid.ofRows
private theorem box30343_13_gram21_right_eq : splitChild? row30343Orientation.signs box30343_13_gram21_run0 0 0 1 7 (-112270326911979) true = box30343_13_gram21_right := by decide +kernel

private def box30343_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram21_left.bind (run row30343Orientation.signs 27 0x81b975b491b4b1545471754175b45471754175b45471754175b45471754175b45471754175b4547175b4547175b4b174547140717541))).map Grid.toRows)
private def box30343_13_gram22_run0 : Option (Grid 12) := box30343_13_gram22_run0Rows.map Grid.ofRows
private theorem box30343_13_gram22_run0_eq : (box30343_13_gram21_left.bind (run row30343Orientation.signs 27 0x81b975b491b4b1545471754175b45471754175b45471754175b45471754175b45471754175b4547175b4547175b4b174547140717541)) = box30343_13_gram22_run0 := by decide +kernel

private theorem box30343_13_gram22_run : box30343_13_gram21_left.bind (run row30343Orientation.signs 27 0x81b975b491b4b1545471754175b45471754175b45471754175b45471754175b45471754175b4547175b4547175b4b174547140717541) = box30343_13_gram22_run0 :=
  box30343_13_gram22_run0_eq

private def box30343_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram22_run0 0 0 4 7 (-50297290731668) false).map Grid.toRows)
private def box30343_13_gram22_left : Option (Grid 12) := box30343_13_gram22_leftRows.map Grid.ofRows
private theorem box30343_13_gram22_left_eq : splitChild? row30343Orientation.signs box30343_13_gram22_run0 0 0 4 7 (-50297290731668) false = box30343_13_gram22_left := by decide +kernel

private def box30343_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram22_run0 0 0 4 7 (-50297290731668) true).map Grid.toRows)
private def box30343_13_gram22_right : Option (Grid 12) := box30343_13_gram22_rightRows.map Grid.ofRows
private theorem box30343_13_gram22_right_eq : splitChild? row30343Orientation.signs box30343_13_gram22_run0 0 0 4 7 (-50297290731668) true = box30343_13_gram22_right := by decide +kernel

private def box30343_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram22_left.bind (run row30343Orientation.signs 32 0x9310908790a680a6a89470936052a0b1a0819041803165a831b73197508790a6a9b4a5b485b475b4a1b481b4a8949184a974b154b083708380736052a08140815471a0418031a9b893b865a831b73197b3875087a8b497b487b4a5b485b475b4a1b491b481b4ba74b174b15454717041))).map Grid.toRows)
private def box30343_13_gram23_run0 : Option (Grid 12) := box30343_13_gram23_run0Rows.map Grid.ofRows
private theorem box30343_13_gram23_run0_eq : (box30343_13_gram22_left.bind (run row30343Orientation.signs 32 0x9310908790a680a6a89470936052a0b1a0819041803165a831b73197508790a6a9b4a5b485b475b4a1b481b4a8949184a974b154b083708380736052a08140815471a0418031a9b893b865a831b73197b3875087a8b497b487b4a5b485b475b4a1b491b481b4ba74b174b15454717041)) = box30343_13_gram23_run0 := by decide +kernel

private def box30343_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram23_run0.bind (run row30343Orientation.signs 24 0x9310908790a680a6a89470936052a0b1a0819041803165a831b73197508790a6a9b4a5b485b475b4a1b481b4a8949184))).map Grid.toRows)
private def box30343_13_gram23_run32 : Option (Grid 12) := box30343_13_gram23_run32Rows.map Grid.ofRows
private theorem box30343_13_gram23_run32_eq : (box30343_13_gram23_run0.bind (run row30343Orientation.signs 24 0x9310908790a680a6a89470936052a0b1a0819041803165a831b73197508790a6a9b4a5b485b475b4a1b481b4a8949184)) = box30343_13_gram23_run32 := by decide +kernel

private theorem box30343_13_gram23_run : box30343_13_gram22_left.bind (run row30343Orientation.signs 56 0x9310908790a680a6a89470936052a0b1a0819041803165a831b73197508790a6a9b4a5b485b475b4a1b481b4a8949184a974b154b083708380736052a08140815471a0418031a9b893b865a831b73197b3875087a8b497b487b4a5b485b475b4a1b491b481b4ba74b174b15454717041) = box30343_13_gram23_run32 :=
  run_from_eq row30343Orientation.signs 32 24 0x9310908790a680a6a89470936052a0b1a0819041803165a831b73197508790a6a9b4a5b485b475b4a1b481b4a8949184a974b154b083708380736052a08140815471a0418031a9b893b865a831b73197b3875087a8b497b487b4a5b485b475b4a1b491b481b4ba74b174b15454717041 box30343_13_gram23_run0_eq (box30343_13_gram23_run32_eq)

def box30343_13_gram23 : Tree 12 := .close 56 0x9310908790a680a6a89470936052a0b1a0819041803165a831b73197508790a6a9b4a5b485b475b4a1b481b4a8949184a974b154b083708380736052a08140815471a0418031a9b893b865a831b73197b3875087a8b497b487b4a5b485b475b4a1b491b481b4ba74b174b15454717041
private theorem box30343_13_gram23_checked : box30343_13_gram23.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box30343_13_gram23_run (by decide +kernel)

private def box30343_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram22_right.bind (run row30343Orientation.signs 4 0x754154b775b47541))).map Grid.toRows)
private def box30343_13_gram24_run0 : Option (Grid 12) := box30343_13_gram24_run0Rows.map Grid.ofRows
private theorem box30343_13_gram24_run0_eq : (box30343_13_gram22_right.bind (run row30343Orientation.signs 4 0x754154b775b47541)) = box30343_13_gram24_run0 := by decide +kernel

private theorem box30343_13_gram24_run : box30343_13_gram22_right.bind (run row30343Orientation.signs 4 0x754154b775b47541) = box30343_13_gram24_run0 :=
  box30343_13_gram24_run0_eq

def box30343_13_gram24 : Tree 12 := .close 4 0x754154b775b47541
private theorem box30343_13_gram24_checked : box30343_13_gram24.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box30343_13_gram24_run (by decide +kernel)

def box30343_13_gram22 : Tree 12 := .split 27 0x81b975b491b4b1545471754175b45471754175b45471754175b45471754175b45471754175b4547175b4547175b4b174547140717541 4 7 (-50297290731668) box30343_13_gram23 box30343_13_gram24
private theorem box30343_13_gram22_checked : box30343_13_gram22.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box30343_13_gram22_run box30343_13_gram22_left_eq box30343_13_gram22_right_eq box30343_13_gram23_checked box30343_13_gram24_checked

private def box30343_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram21_right.bind (run row30343Orientation.signs 13 0x75b4547181b775b4b154547175b4547175b4547153b775b45471))).map Grid.toRows)
private def box30343_13_gram25_run0 : Option (Grid 12) := box30343_13_gram25_run0Rows.map Grid.ofRows
private theorem box30343_13_gram25_run0_eq : (box30343_13_gram21_right.bind (run row30343Orientation.signs 13 0x75b4547181b775b4b154547175b4547175b4547153b775b45471)) = box30343_13_gram25_run0 := by decide +kernel

private theorem box30343_13_gram25_run : box30343_13_gram21_right.bind (run row30343Orientation.signs 13 0x75b4547181b775b4b154547175b4547175b4547153b775b45471) = box30343_13_gram25_run0 :=
  box30343_13_gram25_run0_eq

private def box30343_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram25_run0 0 0 4 7 (-50297290731668) false).map Grid.toRows)
private def box30343_13_gram25_left : Option (Grid 12) := box30343_13_gram25_leftRows.map Grid.ofRows
private theorem box30343_13_gram25_left_eq : splitChild? row30343Orientation.signs box30343_13_gram25_run0 0 0 4 7 (-50297290731668) false = box30343_13_gram25_left := by decide +kernel

private def box30343_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30343Orientation.signs box30343_13_gram25_run0 0 0 4 7 (-50297290731668) true).map Grid.toRows)
private def box30343_13_gram25_right : Option (Grid 12) := box30343_13_gram25_rightRows.map Grid.ofRows
private theorem box30343_13_gram25_right_eq : splitChild? row30343Orientation.signs box30343_13_gram25_run0 0 0 4 7 (-50297290731668) true = box30343_13_gram25_right := by decide +kernel

private def box30343_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram25_left.bind (run row30343Orientation.signs 32 0xa096a0b460b4b0749074709390626052a0b1b061b051a0419041504140316130631064a961a963b8b6a865a861a8319792a6a9b4a5b481b4a894a9749174b04360525471b04150414031a9b893b843b865a831b73197b3878175a8b497b487b4a5b485b475b491b461a4ba74b174a174b1545471))).map Grid.toRows)
private def box30343_13_gram26_run0 : Option (Grid 12) := box30343_13_gram26_run0Rows.map Grid.ofRows
private theorem box30343_13_gram26_run0_eq : (box30343_13_gram25_left.bind (run row30343Orientation.signs 32 0xa096a0b460b4b0749074709390626052a0b1b061b051a0419041504140316130631064a961a963b8b6a865a861a8319792a6a9b4a5b481b4a894a9749174b04360525471b04150414031a9b893b843b865a831b73197b3878175a8b497b487b4a5b485b475b491b461a4ba74b174a174b1545471)) = box30343_13_gram26_run0 := by decide +kernel

private def box30343_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram26_run0.bind (run row30343Orientation.signs 26 0xa096a0b460b4b0749074709390626052a0b1b061b051a0419041504140316130631064a961a963b8b6a865a861a8319792a6a9b4))).map Grid.toRows)
private def box30343_13_gram26_run32 : Option (Grid 12) := box30343_13_gram26_run32Rows.map Grid.ofRows
private theorem box30343_13_gram26_run32_eq : (box30343_13_gram26_run0.bind (run row30343Orientation.signs 26 0xa096a0b460b4b0749074709390626052a0b1b061b051a0419041504140316130631064a961a963b8b6a865a861a8319792a6a9b4)) = box30343_13_gram26_run32 := by decide +kernel

private theorem box30343_13_gram26_run : box30343_13_gram25_left.bind (run row30343Orientation.signs 58 0xa096a0b460b4b0749074709390626052a0b1b061b051a0419041504140316130631064a961a963b8b6a865a861a8319792a6a9b4a5b481b4a894a9749174b04360525471b04150414031a9b893b843b865a831b73197b3878175a8b497b487b4a5b485b475b491b461a4ba74b174a174b1545471) = box30343_13_gram26_run32 :=
  run_from_eq row30343Orientation.signs 32 26 0xa096a0b460b4b0749074709390626052a0b1b061b051a0419041504140316130631064a961a963b8b6a865a861a8319792a6a9b4a5b481b4a894a9749174b04360525471b04150414031a9b893b843b865a831b73197b3878175a8b497b487b4a5b485b475b491b461a4ba74b174a174b1545471 box30343_13_gram26_run0_eq (box30343_13_gram26_run32_eq)

def box30343_13_gram26 : Tree 12 := .close 58 0xa096a0b460b4b0749074709390626052a0b1b061b051a0419041504140316130631064a961a963b8b6a865a861a8319792a6a9b4a5b481b4a894a9749174b04360525471b04150414031a9b893b843b865a831b73197b3878175a8b497b487b4a5b485b475b491b461a4ba74b174a174b1545471
private theorem box30343_13_gram26_checked : box30343_13_gram26.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box30343_13_gram26_run (by decide +kernel)

private def box30343_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram25_right.bind (run row30343Orientation.signs 32 0xa086a08585b48573807387536052a0b150b1b0517051531065a8a5b4b04350434081547153105397319795b485b475b481b4b154807350435471b041a0415041403193b843b8b39753973197b3875387a8b497b487b475b491b4ba74b174a17454714071))).map Grid.toRows)
private def box30343_13_gram27_run0 : Option (Grid 12) := box30343_13_gram27_run0Rows.map Grid.ofRows
private theorem box30343_13_gram27_run0_eq : (box30343_13_gram25_right.bind (run row30343Orientation.signs 32 0xa086a08585b48573807387536052a0b150b1b0517051531065a8a5b4b04350434081547153105397319795b485b475b481b4b154807350435471b041a0415041403193b843b8b39753973197b3875387a8b497b487b475b491b4ba74b174a17454714071)) = box30343_13_gram27_run0 := by decide +kernel

private def box30343_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30343_13_gram27_run0.bind (run row30343Orientation.signs 18 0xa086a08585b48573807387536052a0b150b1b0517051531065a8a5b4b043504340815471))).map Grid.toRows)
private def box30343_13_gram27_run32 : Option (Grid 12) := box30343_13_gram27_run32Rows.map Grid.ofRows
private theorem box30343_13_gram27_run32_eq : (box30343_13_gram27_run0.bind (run row30343Orientation.signs 18 0xa086a08585b48573807387536052a0b150b1b0517051531065a8a5b4b043504340815471)) = box30343_13_gram27_run32 := by decide +kernel

private theorem box30343_13_gram27_run : box30343_13_gram25_right.bind (run row30343Orientation.signs 50 0xa086a08585b48573807387536052a0b150b1b0517051531065a8a5b4b04350434081547153105397319795b485b475b481b4b154807350435471b041a0415041403193b843b8b39753973197b3875387a8b497b487b475b491b4ba74b174a17454714071) = box30343_13_gram27_run32 :=
  run_from_eq row30343Orientation.signs 32 18 0xa086a08585b48573807387536052a0b150b1b0517051531065a8a5b4b04350434081547153105397319795b485b475b481b4b154807350435471b041a0415041403193b843b8b39753973197b3875387a8b497b487b475b491b4ba74b174a17454714071 box30343_13_gram27_run0_eq (box30343_13_gram27_run32_eq)

def box30343_13_gram27 : Tree 12 := .close 50 0xa086a08585b48573807387536052a0b150b1b0517051531065a8a5b4b04350434081547153105397319795b485b475b481b4b154807350435471b041a0415041403193b843b8b39753973197b3875387a8b497b487b475b491b4ba74b174a17454714071
private theorem box30343_13_gram27_checked : box30343_13_gram27.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box30343_13_gram27_run (by decide +kernel)

def box30343_13_gram25 : Tree 12 := .split 13 0x75b4547181b775b4b154547175b4547175b4547153b775b45471 4 7 (-50297290731668) box30343_13_gram26 box30343_13_gram27
private theorem box30343_13_gram25_checked : box30343_13_gram25.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram21_right = true :=
  Tree.checkToFrom_split_eq box30343_13_gram25_run box30343_13_gram25_left_eq box30343_13_gram25_right_eq box30343_13_gram26_checked box30343_13_gram27_checked

def box30343_13_gram21 : Tree 12 := .split 4 0x8073b38787b48794 1 7 (-112270326911979) box30343_13_gram22 box30343_13_gram25
private theorem box30343_13_gram21_checked : box30343_13_gram21.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box30343_13_gram21_run box30343_13_gram21_left_eq box30343_13_gram21_right_eq box30343_13_gram22_checked box30343_13_gram25_checked

def box30343_13_gram13 : Tree 12 := .split 0 0x0 4 7 (-72912289361007) box30343_13_gram14 box30343_13_gram21
theorem box30343_13_gram13_checked : box30343_13_gram13.checkToFrom row30343Orientation.signs (fun _ => false) box30343_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box30343_13_gram13_run box30343_13_gram13_left_eq box30343_13_gram13_right_eq box30343_13_gram14_checked box30343_13_gram21_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
