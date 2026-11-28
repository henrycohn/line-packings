module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_3_gram21_run : box27686_3_gram20_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram20_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram20_left

private def box27686_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram20_left 0 0 3 7 (-37811385701198) false).map Grid.toRows)
private def box27686_3_gram21_left : Option (Grid 12) := box27686_3_gram21_leftRows.map Grid.ofRows
private theorem box27686_3_gram21_left_eq : splitChild? row27686Orientation.signs box27686_3_gram20_left 0 0 3 7 (-37811385701198) false = box27686_3_gram21_left := by decide +kernel

private def box27686_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram20_left 0 0 3 7 (-37811385701198) true).map Grid.toRows)
private def box27686_3_gram21_right : Option (Grid 12) := box27686_3_gram21_rightRows.map Grid.ofRows
private theorem box27686_3_gram21_right_eq : splitChild? row27686Orientation.signs box27686_3_gram20_left 0 0 3 7 (-37811385701198) true = box27686_3_gram21_right := by decide +kernel

private theorem box27686_3_gram22_run : box27686_3_gram21_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram21_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram21_left

private def box27686_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram21_left 0 0 1 7 (-157199288622897) false).map Grid.toRows)
private def box27686_3_gram22_left : Option (Grid 12) := box27686_3_gram22_leftRows.map Grid.ofRows
private theorem box27686_3_gram22_left_eq : splitChild? row27686Orientation.signs box27686_3_gram21_left 0 0 1 7 (-157199288622897) false = box27686_3_gram22_left := by decide +kernel

private def box27686_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram21_left 0 0 1 7 (-157199288622897) true).map Grid.toRows)
private def box27686_3_gram22_right : Option (Grid 12) := box27686_3_gram22_rightRows.map Grid.ofRows
private theorem box27686_3_gram22_right_eq : splitChild? row27686Orientation.signs box27686_3_gram21_left 0 0 1 7 (-157199288622897) true = box27686_3_gram22_right := by decide +kernel

private def box27686_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram22_left.bind (run row27686Orientation.signs 6 0x439191745471974075417031))).map Grid.toRows)
private def box27686_3_gram23_run0 : Option (Grid 12) := box27686_3_gram23_run0Rows.map Grid.ofRows
private theorem box27686_3_gram23_run0_eq : (box27686_3_gram22_left.bind (run row27686Orientation.signs 6 0x439191745471974075417031)) = box27686_3_gram23_run0 := by decide +kernel

private theorem box27686_3_gram23_run : box27686_3_gram22_left.bind (run row27686Orientation.signs 6 0x439191745471974075417031) = box27686_3_gram23_run0 :=
  box27686_3_gram23_run0_eq

private def box27686_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram23_run0 0 0 1 10 (62544355963930) false).map Grid.toRows)
private def box27686_3_gram23_left : Option (Grid 12) := box27686_3_gram23_leftRows.map Grid.ofRows
private theorem box27686_3_gram23_left_eq : splitChild? row27686Orientation.signs box27686_3_gram23_run0 0 0 1 10 (62544355963930) false = box27686_3_gram23_left := by decide +kernel

private def box27686_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram23_run0 0 0 1 10 (62544355963930) true).map Grid.toRows)
private def box27686_3_gram23_right : Option (Grid 12) := box27686_3_gram23_rightRows.map Grid.ofRows
private theorem box27686_3_gram23_right_eq : splitChild? row27686Orientation.signs box27686_3_gram23_run0 0 0 1 10 (62544355963930) true = box27686_3_gram23_right := by decide +kernel

private def box27686_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram23_left.bind (run row27686Orientation.signs 17 0x73a88793a34173419831974091734391a47171a4a1749173a4717341703171a4a451))).map Grid.toRows)
private def box27686_3_gram24_run0 : Option (Grid 12) := box27686_3_gram24_run0Rows.map Grid.ofRows
private theorem box27686_3_gram24_run0_eq : (box27686_3_gram23_left.bind (run row27686Orientation.signs 17 0x73a88793a34173419831974091734391a47171a4a1749173a4717341703171a4a451)) = box27686_3_gram24_run0 := by decide +kernel

private theorem box27686_3_gram24_run : box27686_3_gram23_left.bind (run row27686Orientation.signs 17 0x73a88793a34173419831974091734391a47171a4a1749173a4717341703171a4a451) = box27686_3_gram24_run0 :=
  box27686_3_gram24_run0_eq

def box27686_3_gram24 : Tree 12 := .close 17 0x73a88793a34173419831974091734391a47171a4a1749173a4717341703171a4a451
private theorem box27686_3_gram24_checked : box27686_3_gram24.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram23_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram24_run (by decide +kernel)

private def box27686_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram23_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_3_gram25_run0 : Option (Grid 12) := box27686_3_gram25_run0Rows.map Grid.ofRows
private theorem box27686_3_gram25_run0_eq : (box27686_3_gram23_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_3_gram25_run0 := by decide +kernel

private theorem box27686_3_gram25_run : box27686_3_gram23_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_3_gram25_run0 :=
  box27686_3_gram25_run0_eq

private def box27686_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram25_run0 0 0 3 7 (-62045199766556) false).map Grid.toRows)
private def box27686_3_gram25_left : Option (Grid 12) := box27686_3_gram25_leftRows.map Grid.ofRows
private theorem box27686_3_gram25_left_eq : splitChild? row27686Orientation.signs box27686_3_gram25_run0 0 0 3 7 (-62045199766556) false = box27686_3_gram25_left := by decide +kernel

private def box27686_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram25_run0 0 0 3 7 (-62045199766556) true).map Grid.toRows)
private def box27686_3_gram25_right : Option (Grid 12) := box27686_3_gram25_rightRows.map Grid.ofRows
private theorem box27686_3_gram25_right_eq : splitChild? row27686Orientation.signs box27686_3_gram25_run0 0 0 3 7 (-62045199766556) true = box27686_3_gram25_right := by decide +kernel

private def box27686_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram25_left.bind (run row27686Orientation.signs 7 0x73a88793a3417341983143919173))).map Grid.toRows)
private def box27686_3_gram26_run0 : Option (Grid 12) := box27686_3_gram26_run0Rows.map Grid.ofRows
private theorem box27686_3_gram26_run0_eq : (box27686_3_gram25_left.bind (run row27686Orientation.signs 7 0x73a88793a3417341983143919173)) = box27686_3_gram26_run0 := by decide +kernel

private theorem box27686_3_gram26_run : box27686_3_gram25_left.bind (run row27686Orientation.signs 7 0x73a88793a3417341983143919173) = box27686_3_gram26_run0 :=
  box27686_3_gram26_run0_eq

def box27686_3_gram26 : Tree 12 := .close 7 0x73a88793a3417341983143919173
private theorem box27686_3_gram26_checked : box27686_3_gram26.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram26_run (by decide +kernel)

private def box27686_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram25_right.bind (run row27686Orientation.signs 11 0x91739073974090734031437097404031437170314370))).map Grid.toRows)
private def box27686_3_gram27_run0 : Option (Grid 12) := box27686_3_gram27_run0Rows.map Grid.ofRows
private theorem box27686_3_gram27_run0_eq : (box27686_3_gram25_right.bind (run row27686Orientation.signs 11 0x91739073974090734031437097404031437170314370)) = box27686_3_gram27_run0 := by decide +kernel

private theorem box27686_3_gram27_run : box27686_3_gram25_right.bind (run row27686Orientation.signs 11 0x91739073974090734031437097404031437170314370) = box27686_3_gram27_run0 :=
  box27686_3_gram27_run0_eq

private def box27686_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram27_run0 0 0 1 10 (86208089128671) false).map Grid.toRows)
private def box27686_3_gram27_left : Option (Grid 12) := box27686_3_gram27_leftRows.map Grid.ofRows
private theorem box27686_3_gram27_left_eq : splitChild? row27686Orientation.signs box27686_3_gram27_run0 0 0 1 10 (86208089128671) false = box27686_3_gram27_left := by decide +kernel

private def box27686_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram27_run0 0 0 1 10 (86208089128671) true).map Grid.toRows)
private def box27686_3_gram27_right : Option (Grid 12) := box27686_3_gram27_rightRows.map Grid.ofRows
private theorem box27686_3_gram27_right_eq : splitChild? row27686Orientation.signs box27686_3_gram27_run0 0 0 1 10 (86208089128671) true = box27686_3_gram27_right := by decide +kernel

private def box27686_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram27_left.bind (run row27686Orientation.signs 3 0xa341a4719831))).map Grid.toRows)
private def box27686_3_gram28_run0 : Option (Grid 12) := box27686_3_gram28_run0Rows.map Grid.ofRows
private theorem box27686_3_gram28_run0_eq : (box27686_3_gram27_left.bind (run row27686Orientation.signs 3 0xa341a4719831)) = box27686_3_gram28_run0 := by decide +kernel

private theorem box27686_3_gram28_run : box27686_3_gram27_left.bind (run row27686Orientation.signs 3 0xa341a4719831) = box27686_3_gram28_run0 :=
  box27686_3_gram28_run0_eq

private def box27686_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram28_run0 0 0 1 7 (-180863021787638) false).map Grid.toRows)
private def box27686_3_gram28_left : Option (Grid 12) := box27686_3_gram28_leftRows.map Grid.ofRows
private theorem box27686_3_gram28_left_eq : splitChild? row27686Orientation.signs box27686_3_gram28_run0 0 0 1 7 (-180863021787638) false = box27686_3_gram28_left := by decide +kernel

private def box27686_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram28_run0 0 0 1 7 (-180863021787638) true).map Grid.toRows)
private def box27686_3_gram28_right : Option (Grid 12) := box27686_3_gram28_rightRows.map Grid.ofRows
private theorem box27686_3_gram28_right_eq : splitChild? row27686Orientation.signs box27686_3_gram28_run0 0 0 1 7 (-180863021787638) true = box27686_3_gram28_right := by decide +kernel

private def box27686_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram28_left.bind (run row27686Orientation.signs 15 0x82a182919271a2519170974092307130321082a721a7a271a25170312170))).map Grid.toRows)
private def box27686_3_gram29_run0 : Option (Grid 12) := box27686_3_gram29_run0Rows.map Grid.ofRows
private theorem box27686_3_gram29_run0_eq : (box27686_3_gram28_left.bind (run row27686Orientation.signs 15 0x82a182919271a2519170974092307130321082a721a7a271a25170312170)) = box27686_3_gram29_run0 := by decide +kernel

private theorem box27686_3_gram29_run : box27686_3_gram28_left.bind (run row27686Orientation.signs 15 0x82a182919271a2519170974092307130321082a721a7a271a25170312170) = box27686_3_gram29_run0 :=
  box27686_3_gram29_run0_eq

def box27686_3_gram29 : Tree 12 := .close 15 0x82a182919271a2519170974092307130321082a721a7a271a25170312170
private theorem box27686_3_gram29_checked : box27686_3_gram29.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram28_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram29_run (by decide +kernel)

private def box27686_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram28_right.bind (run row27686Orientation.signs 3 0x73a887937341))).map Grid.toRows)
private def box27686_3_gram30_run0 : Option (Grid 12) := box27686_3_gram30_run0Rows.map Grid.ofRows
private theorem box27686_3_gram30_run0_eq : (box27686_3_gram28_right.bind (run row27686Orientation.signs 3 0x73a887937341)) = box27686_3_gram30_run0 := by decide +kernel

private theorem box27686_3_gram30_run : box27686_3_gram28_right.bind (run row27686Orientation.signs 3 0x73a887937341) = box27686_3_gram30_run0 :=
  box27686_3_gram30_run0_eq

def box27686_3_gram30 : Tree 12 := .close 3 0x73a887937341
private theorem box27686_3_gram30_checked : box27686_3_gram30.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram28_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram30_run (by decide +kernel)

def box27686_3_gram28 : Tree 12 := .split 3 0xa341a4719831 1 7 (-180863021787638) box27686_3_gram29 box27686_3_gram30
private theorem box27686_3_gram28_checked : box27686_3_gram28.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram27_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram28_run box27686_3_gram28_left_eq box27686_3_gram28_right_eq box27686_3_gram29_checked box27686_3_gram30_checked

private def box27686_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram27_right.bind (run row27686Orientation.signs 32 0x87a3a341a041a470a051a0415041a47054a1a051a0415041a47054a1a051a0415041a47054a1a051a0415041a47054a1a051a0415041a47054a1a041a470a041a470a051a0415041a97454a18091a471403143709140))).map Grid.toRows)
private def box27686_3_gram31_run0 : Option (Grid 12) := box27686_3_gram31_run0Rows.map Grid.ofRows
private theorem box27686_3_gram31_run0_eq : (box27686_3_gram27_right.bind (run row27686Orientation.signs 32 0x87a3a341a041a470a051a0415041a47054a1a051a0415041a47054a1a051a0415041a47054a1a051a0415041a47054a1a051a0415041a47054a1a041a470a041a470a051a0415041a97454a18091a471403143709140)) = box27686_3_gram31_run0 := by decide +kernel

private def box27686_3_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram31_run0.bind (run row27686Orientation.signs 11 0x87a3a341a041a470a051a0415041a47054a1a051a041))).map Grid.toRows)
private def box27686_3_gram31_run32 : Option (Grid 12) := box27686_3_gram31_run32Rows.map Grid.ofRows
private theorem box27686_3_gram31_run32_eq : (box27686_3_gram31_run0.bind (run row27686Orientation.signs 11 0x87a3a341a041a470a051a0415041a47054a1a051a041)) = box27686_3_gram31_run32 := by decide +kernel

private theorem box27686_3_gram31_run : box27686_3_gram27_right.bind (run row27686Orientation.signs 43 0x87a3a341a041a470a051a0415041a47054a1a051a0415041a47054a1a051a0415041a47054a1a051a0415041a47054a1a051a0415041a47054a1a041a470a041a470a051a0415041a97454a18091a471403143709140) = box27686_3_gram31_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x87a3a341a041a470a051a0415041a47054a1a051a0415041a47054a1a051a0415041a47054a1a051a0415041a47054a1a051a0415041a47054a1a041a470a041a470a051a0415041a97454a18091a471403143709140 box27686_3_gram31_run0_eq (box27686_3_gram31_run32_eq)

private def box27686_3_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram31_run32 0 0 1 7 (-180863021787638) false).map Grid.toRows)
private def box27686_3_gram31_left : Option (Grid 12) := box27686_3_gram31_leftRows.map Grid.ofRows
private theorem box27686_3_gram31_left_eq : splitChild? row27686Orientation.signs box27686_3_gram31_run32 0 0 1 7 (-180863021787638) false = box27686_3_gram31_left := by decide +kernel

private def box27686_3_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram31_run32 0 0 1 7 (-180863021787638) true).map Grid.toRows)
private def box27686_3_gram31_right : Option (Grid 12) := box27686_3_gram31_rightRows.map Grid.ofRows
private theorem box27686_3_gram31_right_eq : splitChild? row27686Orientation.signs box27686_3_gram31_run32 0 0 1 7 (-180863021787638) true = box27686_3_gram31_right := by decide +kernel

private def box27686_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram31_left.bind (run row27686Orientation.signs 10 0xa041a470a097a094a9839073a4717031a9709870))).map Grid.toRows)
private def box27686_3_gram32_run0 : Option (Grid 12) := box27686_3_gram32_run0Rows.map Grid.ofRows
private theorem box27686_3_gram32_run0_eq : (box27686_3_gram31_left.bind (run row27686Orientation.signs 10 0xa041a470a097a094a9839073a4717031a9709870)) = box27686_3_gram32_run0 := by decide +kernel

private theorem box27686_3_gram32_run : box27686_3_gram31_left.bind (run row27686Orientation.signs 10 0xa041a470a097a094a9839073a4717031a9709870) = box27686_3_gram32_run0 :=
  box27686_3_gram32_run0_eq

def box27686_3_gram32 : Tree 12 := .close 10 0xa041a470a097a094a9839073a4717031a9709870
private theorem box27686_3_gram32_checked : box27686_3_gram32.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram31_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram32_run (by decide +kernel)

private def box27686_3_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram31_right.bind (run row27686Orientation.signs 13 0x4173439173a891a78793a98391734371a3417341a9709870a470))).map Grid.toRows)
private def box27686_3_gram33_run0 : Option (Grid 12) := box27686_3_gram33_run0Rows.map Grid.ofRows
private theorem box27686_3_gram33_run0_eq : (box27686_3_gram31_right.bind (run row27686Orientation.signs 13 0x4173439173a891a78793a98391734371a3417341a9709870a470)) = box27686_3_gram33_run0 := by decide +kernel

private theorem box27686_3_gram33_run : box27686_3_gram31_right.bind (run row27686Orientation.signs 13 0x4173439173a891a78793a98391734371a3417341a9709870a470) = box27686_3_gram33_run0 :=
  box27686_3_gram33_run0_eq

def box27686_3_gram33 : Tree 12 := .close 13 0x4173439173a891a78793a98391734371a3417341a9709870a470
private theorem box27686_3_gram33_checked : box27686_3_gram33.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram31_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram33_run (by decide +kernel)

def box27686_3_gram31 : Tree 12 := .split 43 0x87a3a341a041a470a051a0415041a47054a1a051a0415041a47054a1a051a0415041a47054a1a051a0415041a47054a1a051a0415041a47054a1a041a470a041a470a051a0415041a97454a18091a471403143709140 1 7 (-180863021787638) box27686_3_gram32 box27686_3_gram33
private theorem box27686_3_gram31_checked : box27686_3_gram31.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram27_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram31_run box27686_3_gram31_left_eq box27686_3_gram31_right_eq box27686_3_gram32_checked box27686_3_gram33_checked

def box27686_3_gram27 : Tree 12 := .split 11 0x91739073974090734031437097404031437170314370 1 10 (86208089128671) box27686_3_gram28 box27686_3_gram31
private theorem box27686_3_gram27_checked : box27686_3_gram27.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram25_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram27_run box27686_3_gram27_left_eq box27686_3_gram27_right_eq box27686_3_gram28_checked box27686_3_gram31_checked

def box27686_3_gram25 : Tree 12 := .split 1 0xa471 3 7 (-62045199766556) box27686_3_gram26 box27686_3_gram27
private theorem box27686_3_gram25_checked : box27686_3_gram25.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram23_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram25_run box27686_3_gram25_left_eq box27686_3_gram25_right_eq box27686_3_gram26_checked box27686_3_gram27_checked

def box27686_3_gram23 : Tree 12 := .split 6 0x439191745471974075417031 1 10 (62544355963930) box27686_3_gram24 box27686_3_gram25
private theorem box27686_3_gram23_checked : box27686_3_gram23.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram22_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram23_run box27686_3_gram23_left_eq box27686_3_gram23_right_eq box27686_3_gram24_checked box27686_3_gram25_checked

private def box27686_3_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram22_right.bind (run row27686Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27686_3_gram34_run0 : Option (Grid 12) := box27686_3_gram34_run0Rows.map Grid.ofRows
private theorem box27686_3_gram34_run0_eq : (box27686_3_gram22_right.bind (run row27686Orientation.signs 1 0x5471)) = box27686_3_gram34_run0 := by decide +kernel

private theorem box27686_3_gram34_run : box27686_3_gram22_right.bind (run row27686Orientation.signs 1 0x5471) = box27686_3_gram34_run0 :=
  box27686_3_gram34_run0_eq

private def box27686_3_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram34_run0 0 0 1 10 (62544355963930) false).map Grid.toRows)
private def box27686_3_gram34_left : Option (Grid 12) := box27686_3_gram34_leftRows.map Grid.ofRows
private theorem box27686_3_gram34_left_eq : splitChild? row27686Orientation.signs box27686_3_gram34_run0 0 0 1 10 (62544355963930) false = box27686_3_gram34_left := by decide +kernel

private def box27686_3_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram34_run0 0 0 1 10 (62544355963930) true).map Grid.toRows)
private def box27686_3_gram34_right : Option (Grid 12) := box27686_3_gram34_rightRows.map Grid.ofRows
private theorem box27686_3_gram34_right_eq : splitChild? row27686Orientation.signs box27686_3_gram34_run0 0 0 1 10 (62544355963930) true = box27686_3_gram34_right := by decide +kernel

private def box27686_3_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram34_left.bind (run row27686Orientation.signs 3 0x437575a154a1))).map Grid.toRows)
private def box27686_3_gram35_run0 : Option (Grid 12) := box27686_3_gram35_run0Rows.map Grid.ofRows
private theorem box27686_3_gram35_run0_eq : (box27686_3_gram34_left.bind (run row27686Orientation.signs 3 0x437575a154a1)) = box27686_3_gram35_run0 := by decide +kernel

private theorem box27686_3_gram35_run : box27686_3_gram34_left.bind (run row27686Orientation.signs 3 0x437575a154a1) = box27686_3_gram35_run0 :=
  box27686_3_gram35_run0_eq

private def box27686_3_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram35_run0 0 0 1 7 (-133535555458156) false).map Grid.toRows)
private def box27686_3_gram35_left : Option (Grid 12) := box27686_3_gram35_leftRows.map Grid.ofRows
private theorem box27686_3_gram35_left_eq : splitChild? row27686Orientation.signs box27686_3_gram35_run0 0 0 1 7 (-133535555458156) false = box27686_3_gram35_left := by decide +kernel

private def box27686_3_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram35_run0 0 0 1 7 (-133535555458156) true).map Grid.toRows)
private def box27686_3_gram35_right : Option (Grid 12) := box27686_3_gram35_rightRows.map Grid.ofRows
private theorem box27686_3_gram35_right_eq : splitChild? row27686Orientation.signs box27686_3_gram35_run0 0 0 1 7 (-133535555458156) true = box27686_3_gram35_right := by decide +kernel

private def box27686_3_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram35_left.bind (run row27686Orientation.signs 3 0x417343717341))).map Grid.toRows)
private def box27686_3_gram36_run0 : Option (Grid 12) := box27686_3_gram36_run0Rows.map Grid.ofRows
private theorem box27686_3_gram36_run0_eq : (box27686_3_gram35_left.bind (run row27686Orientation.signs 3 0x417343717341)) = box27686_3_gram36_run0 := by decide +kernel

private theorem box27686_3_gram36_run : box27686_3_gram35_left.bind (run row27686Orientation.signs 3 0x417343717341) = box27686_3_gram36_run0 :=
  box27686_3_gram36_run0_eq

def box27686_3_gram36 : Tree 12 := .close 3 0x417343717341
private theorem box27686_3_gram36_checked : box27686_3_gram36.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram35_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram36_run (by decide +kernel)

private def box27686_3_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram35_right.bind (run row27686Orientation.signs 4 0x7143437143757341))).map Grid.toRows)
private def box27686_3_gram37_run0 : Option (Grid 12) := box27686_3_gram37_run0Rows.map Grid.ofRows
private theorem box27686_3_gram37_run0_eq : (box27686_3_gram35_right.bind (run row27686Orientation.signs 4 0x7143437143757341)) = box27686_3_gram37_run0 := by decide +kernel

private theorem box27686_3_gram37_run : box27686_3_gram35_right.bind (run row27686Orientation.signs 4 0x7143437143757341) = box27686_3_gram37_run0 :=
  box27686_3_gram37_run0_eq

def box27686_3_gram37 : Tree 12 := .close 4 0x7143437143757341
private theorem box27686_3_gram37_checked : box27686_3_gram37.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram35_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram37_run (by decide +kernel)

def box27686_3_gram35 : Tree 12 := .split 3 0x437575a154a1 1 7 (-133535555458156) box27686_3_gram36 box27686_3_gram37
private theorem box27686_3_gram35_checked : box27686_3_gram35.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram34_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram35_run box27686_3_gram35_left_eq box27686_3_gram35_right_eq box27686_3_gram36_checked box27686_3_gram37_checked

private theorem box27686_3_gram38_run : box27686_3_gram34_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram34_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram34_right

private def box27686_3_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram34_right 0 0 1 7 (-133535555458156) false).map Grid.toRows)
private def box27686_3_gram38_left : Option (Grid 12) := box27686_3_gram38_leftRows.map Grid.ofRows
private theorem box27686_3_gram38_left_eq : splitChild? row27686Orientation.signs box27686_3_gram34_right 0 0 1 7 (-133535555458156) false = box27686_3_gram38_left := by decide +kernel

private def box27686_3_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram34_right 0 0 1 7 (-133535555458156) true).map Grid.toRows)
private def box27686_3_gram38_right : Option (Grid 12) := box27686_3_gram38_rightRows.map Grid.ofRows
private theorem box27686_3_gram38_right_eq : splitChild? row27686Orientation.signs box27686_3_gram34_right 0 0 1 7 (-133535555458156) true = box27686_3_gram38_right := by decide +kernel

private def box27686_3_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram38_left.bind (run row27686Orientation.signs 6 0x417343717341437575a15471))).map Grid.toRows)
private def box27686_3_gram39_run0 : Option (Grid 12) := box27686_3_gram39_run0Rows.map Grid.ofRows
private theorem box27686_3_gram39_run0_eq : (box27686_3_gram38_left.bind (run row27686Orientation.signs 6 0x417343717341437575a15471)) = box27686_3_gram39_run0 := by decide +kernel

private theorem box27686_3_gram39_run : box27686_3_gram38_left.bind (run row27686Orientation.signs 6 0x417343717341437575a15471) = box27686_3_gram39_run0 :=
  box27686_3_gram39_run0_eq

def box27686_3_gram39 : Tree 12 := .close 6 0x417343717341437575a15471
private theorem box27686_3_gram39_checked : box27686_3_gram39.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram38_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram39_run (by decide +kernel)

private def box27686_3_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram38_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471))).map Grid.toRows)
private def box27686_3_gram40_run0 : Option (Grid 12) := box27686_3_gram40_run0Rows.map Grid.ofRows
private theorem box27686_3_gram40_run0_eq : (box27686_3_gram38_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471)) = box27686_3_gram40_run0 := by decide +kernel

private theorem box27686_3_gram40_run : box27686_3_gram38_right.bind (run row27686Orientation.signs 5 0x7341437575a154a1a471) = box27686_3_gram40_run0 :=
  box27686_3_gram40_run0_eq

def box27686_3_gram40 : Tree 12 := .close 5 0x7341437575a154a1a471
private theorem box27686_3_gram40_checked : box27686_3_gram40.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram38_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram40_run (by decide +kernel)

def box27686_3_gram38 : Tree 12 := .split 0 0x0 1 7 (-133535555458156) box27686_3_gram39 box27686_3_gram40
private theorem box27686_3_gram38_checked : box27686_3_gram38.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram34_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram38_run box27686_3_gram38_left_eq box27686_3_gram38_right_eq box27686_3_gram39_checked box27686_3_gram40_checked

def box27686_3_gram34 : Tree 12 := .split 1 0x5471 1 10 (62544355963930) box27686_3_gram35 box27686_3_gram38
private theorem box27686_3_gram34_checked : box27686_3_gram34.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram22_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram34_run box27686_3_gram34_left_eq box27686_3_gram34_right_eq box27686_3_gram35_checked box27686_3_gram38_checked

def box27686_3_gram22 : Tree 12 := .split 0 0x0 1 7 (-157199288622897) box27686_3_gram23 box27686_3_gram34
private theorem box27686_3_gram22_checked : box27686_3_gram22.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram21_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram22_run box27686_3_gram22_left_eq box27686_3_gram22_right_eq box27686_3_gram23_checked box27686_3_gram34_checked

private theorem box27686_3_gram41_run : box27686_3_gram21_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram21_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram21_right

private def box27686_3_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram21_right 0 0 1 7 (-157199288622897) false).map Grid.toRows)
private def box27686_3_gram41_left : Option (Grid 12) := box27686_3_gram41_leftRows.map Grid.ofRows
private theorem box27686_3_gram41_left_eq : splitChild? row27686Orientation.signs box27686_3_gram21_right 0 0 1 7 (-157199288622897) false = box27686_3_gram41_left := by decide +kernel

private def box27686_3_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram21_right 0 0 1 7 (-157199288622897) true).map Grid.toRows)
private def box27686_3_gram41_right : Option (Grid 12) := box27686_3_gram41_rightRows.map Grid.ofRows
private theorem box27686_3_gram41_right_eq : splitChild? row27686Orientation.signs box27686_3_gram21_right 0 0 1 7 (-157199288622897) true = box27686_3_gram41_right := by decide +kernel

private def box27686_3_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram41_left.bind (run row27686Orientation.signs 3 0x547197417541))).map Grid.toRows)
private def box27686_3_gram42_run0 : Option (Grid 12) := box27686_3_gram42_run0Rows.map Grid.ofRows
private theorem box27686_3_gram42_run0_eq : (box27686_3_gram41_left.bind (run row27686Orientation.signs 3 0x547197417541)) = box27686_3_gram42_run0 := by decide +kernel

private theorem box27686_3_gram42_run : box27686_3_gram41_left.bind (run row27686Orientation.signs 3 0x547197417541) = box27686_3_gram42_run0 :=
  box27686_3_gram42_run0_eq

private def box27686_3_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram42_run0 0 0 1 10 (62544355963930) false).map Grid.toRows)
private def box27686_3_gram42_left : Option (Grid 12) := box27686_3_gram42_leftRows.map Grid.ofRows
private theorem box27686_3_gram42_left_eq : splitChild? row27686Orientation.signs box27686_3_gram42_run0 0 0 1 10 (62544355963930) false = box27686_3_gram42_left := by decide +kernel

private def box27686_3_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram42_run0 0 0 1 10 (62544355963930) true).map Grid.toRows)
private def box27686_3_gram42_right : Option (Grid 12) := box27686_3_gram42_rightRows.map Grid.ofRows
private theorem box27686_3_gram42_right_eq : splitChild? row27686Orientation.signs box27686_3_gram42_run0 0 0 1 10 (62544355963930) true = box27686_3_gram42_right := by decide +kernel

private def box27686_3_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram42_left.bind (run row27686Orientation.signs 24 0x703171a491749073967097407653635275a1a4717031321052a721a771a475a1a471a2716320321021a771a4a174a451))).map Grid.toRows)
private def box27686_3_gram43_run0 : Option (Grid 12) := box27686_3_gram43_run0Rows.map Grid.ofRows
private theorem box27686_3_gram43_run0_eq : (box27686_3_gram42_left.bind (run row27686Orientation.signs 24 0x703171a491749073967097407653635275a1a4717031321052a721a771a475a1a471a2716320321021a771a4a174a451)) = box27686_3_gram43_run0 := by decide +kernel

private theorem box27686_3_gram43_run : box27686_3_gram42_left.bind (run row27686Orientation.signs 24 0x703171a491749073967097407653635275a1a4717031321052a721a771a475a1a471a2716320321021a771a4a174a451) = box27686_3_gram43_run0 :=
  box27686_3_gram43_run0_eq

private def box27686_3_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram43_run0 0 0 3 7 (-13577571635840) false).map Grid.toRows)
private def box27686_3_gram43_left : Option (Grid 12) := box27686_3_gram43_leftRows.map Grid.ofRows
private theorem box27686_3_gram43_left_eq : splitChild? row27686Orientation.signs box27686_3_gram43_run0 0 0 3 7 (-13577571635840) false = box27686_3_gram43_left := by decide +kernel

private def box27686_3_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram43_run0 0 0 3 7 (-13577571635840) true).map Grid.toRows)
private def box27686_3_gram43_right : Option (Grid 12) := box27686_3_gram43_rightRows.map Grid.ofRows
private theorem box27686_3_gram43_right_eq : splitChild? row27686Orientation.signs box27686_3_gram43_run0 0 0 3 7 (-13577571635840) true = box27686_3_gram43_right := by decide +kernel

private def box27686_3_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram43_left.bind (run row27686Orientation.signs 19 0x8793983191739740914071a49073a47170314031974071a4a471437171a4a174a47170314370))).map Grid.toRows)
private def box27686_3_gram44_run0 : Option (Grid 12) := box27686_3_gram44_run0Rows.map Grid.ofRows
private theorem box27686_3_gram44_run0_eq : (box27686_3_gram43_left.bind (run row27686Orientation.signs 19 0x8793983191739740914071a49073a47170314031974071a4a471437171a4a174a47170314370)) = box27686_3_gram44_run0 := by decide +kernel

private theorem box27686_3_gram44_run : box27686_3_gram43_left.bind (run row27686Orientation.signs 19 0x8793983191739740914071a49073a47170314031974071a4a471437171a4a174a47170314370) = box27686_3_gram44_run0 :=
  box27686_3_gram44_run0_eq

private def box27686_3_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram44_run0 0 0 1 10 (41031067012427) false).map Grid.toRows)
private def box27686_3_gram44_left : Option (Grid 12) := box27686_3_gram44_leftRows.map Grid.ofRows
private theorem box27686_3_gram44_left_eq : splitChild? row27686Orientation.signs box27686_3_gram44_run0 0 0 1 10 (41031067012427) false = box27686_3_gram44_left := by decide +kernel

private def box27686_3_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram44_run0 0 0 1 10 (41031067012427) true).map Grid.toRows)
private def box27686_3_gram44_right : Option (Grid 12) := box27686_3_gram44_rightRows.map Grid.ofRows
private theorem box27686_3_gram44_right_eq : splitChild? row27686Orientation.signs box27686_3_gram44_run0 0 0 1 10 (41031067012427) true = box27686_3_gram44_right := by decide +kernel

private def box27686_3_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram44_left.bind (run row27686Orientation.signs 3 0xa75275a1a271))).map Grid.toRows)
private def box27686_3_gram45_run0 : Option (Grid 12) := box27686_3_gram45_run0Rows.map Grid.ofRows
private theorem box27686_3_gram45_run0_eq : (box27686_3_gram44_left.bind (run row27686Orientation.signs 3 0xa75275a1a271)) = box27686_3_gram45_run0 := by decide +kernel

private theorem box27686_3_gram45_run : box27686_3_gram44_left.bind (run row27686Orientation.signs 3 0xa75275a1a271) = box27686_3_gram45_run0 :=
  box27686_3_gram45_run0_eq

def box27686_3_gram45 : Tree 12 := .close 3 0xa75275a1a271
private theorem box27686_3_gram45_checked : box27686_3_gram45.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram44_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram45_run (by decide +kernel)

private def box27686_3_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram44_right.bind (run row27686Orientation.signs 16 0x87a3879398a1a341987073a8a97487a380a3a983a471a071a341a04171a4a471))).map Grid.toRows)
private def box27686_3_gram46_run0 : Option (Grid 12) := box27686_3_gram46_run0Rows.map Grid.ofRows
private theorem box27686_3_gram46_run0_eq : (box27686_3_gram44_right.bind (run row27686Orientation.signs 16 0x87a3879398a1a341987073a8a97487a380a3a983a471a071a341a04171a4a471)) = box27686_3_gram46_run0 := by decide +kernel

private theorem box27686_3_gram46_run : box27686_3_gram44_right.bind (run row27686Orientation.signs 16 0x87a3879398a1a341987073a8a97487a380a3a983a471a071a341a04171a4a471) = box27686_3_gram46_run0 :=
  box27686_3_gram46_run0_eq

def box27686_3_gram46 : Tree 12 := .close 16 0x87a3879398a1a341987073a8a97487a380a3a983a471a071a341a04171a4a471
private theorem box27686_3_gram46_checked : box27686_3_gram46.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram44_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram46_run (by decide +kernel)

def box27686_3_gram44 : Tree 12 := .split 19 0x8793983191739740914071a49073a47170314031974071a4a471437171a4a174a47170314370 1 10 (41031067012427) box27686_3_gram45 box27686_3_gram46
private theorem box27686_3_gram44_checked : box27686_3_gram44.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram43_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram44_run box27686_3_gram44_left_eq box27686_3_gram44_right_eq box27686_3_gram45_checked box27686_3_gram46_checked

private def box27686_3_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram43_right.bind (run row27686Orientation.signs 32 0x73a887939863a321321073a863978793967398637653a25121306320321063979673a3219740213063203210639790736073765375a1a271a25163709740213063203210639771a4a17421736073765375a1a471327170319740))).map Grid.toRows)
private def box27686_3_gram47_run0 : Option (Grid 12) := box27686_3_gram47_run0Rows.map Grid.ofRows
private theorem box27686_3_gram47_run0_eq : (box27686_3_gram43_right.bind (run row27686Orientation.signs 32 0x73a887939863a321321073a863978793967398637653a25121306320321063979673a3219740213063203210639790736073765375a1a271a25163709740213063203210639771a4a17421736073765375a1a471327170319740)) = box27686_3_gram47_run0 := by decide +kernel

private def box27686_3_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram47_run0.bind (run row27686Orientation.signs 13 0x73a887939863a321321073a863978793967398637653a2512130))).map Grid.toRows)
private def box27686_3_gram47_run32 : Option (Grid 12) := box27686_3_gram47_run32Rows.map Grid.ofRows
private theorem box27686_3_gram47_run32_eq : (box27686_3_gram47_run0.bind (run row27686Orientation.signs 13 0x73a887939863a321321073a863978793967398637653a2512130)) = box27686_3_gram47_run32 := by decide +kernel

private theorem box27686_3_gram47_run : box27686_3_gram43_right.bind (run row27686Orientation.signs 45 0x73a887939863a321321073a863978793967398637653a25121306320321063979673a3219740213063203210639790736073765375a1a271a25163709740213063203210639771a4a17421736073765375a1a471327170319740) = box27686_3_gram47_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x73a887939863a321321073a863978793967398637653a25121306320321063979673a3219740213063203210639790736073765375a1a271a25163709740213063203210639771a4a17421736073765375a1a471327170319740 box27686_3_gram47_run0_eq (box27686_3_gram47_run32_eq)

def box27686_3_gram47 : Tree 12 := .close 45 0x73a887939863a321321073a863978793967398637653a25121306320321063979673a3219740213063203210639790736073765375a1a271a25163709740213063203210639771a4a17421736073765375a1a471327170319740
private theorem box27686_3_gram47_checked : box27686_3_gram47.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram43_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram47_run (by decide +kernel)

def box27686_3_gram43 : Tree 12 := .split 24 0x703171a491749073967097407653635275a1a4717031321052a721a771a475a1a471a2716320321021a771a4a174a451 3 7 (-13577571635840) box27686_3_gram44 box27686_3_gram47
private theorem box27686_3_gram43_checked : box27686_3_gram43.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram42_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram43_run box27686_3_gram43_left_eq box27686_3_gram43_right_eq box27686_3_gram44_checked box27686_3_gram47_checked

private def box27686_3_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram42_right.bind (run row27686Orientation.signs 2 0xa974a471))).map Grid.toRows)
private def box27686_3_gram48_run0 : Option (Grid 12) := box27686_3_gram48_run0Rows.map Grid.ofRows
private theorem box27686_3_gram48_run0_eq : (box27686_3_gram42_right.bind (run row27686Orientation.signs 2 0xa974a471)) = box27686_3_gram48_run0 := by decide +kernel

private theorem box27686_3_gram48_run : box27686_3_gram42_right.bind (run row27686Orientation.signs 2 0xa974a471) = box27686_3_gram48_run0 :=
  box27686_3_gram48_run0_eq

private def box27686_3_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram48_run0 0 0 3 7 (-13577571635840) false).map Grid.toRows)
private def box27686_3_gram48_left : Option (Grid 12) := box27686_3_gram48_leftRows.map Grid.ofRows
private theorem box27686_3_gram48_left_eq : splitChild? row27686Orientation.signs box27686_3_gram48_run0 0 0 3 7 (-13577571635840) false = box27686_3_gram48_left := by decide +kernel

private def box27686_3_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram48_run0 0 0 3 7 (-13577571635840) true).map Grid.toRows)
private def box27686_3_gram48_right : Option (Grid 12) := box27686_3_gram48_rightRows.map Grid.ofRows
private theorem box27686_3_gram48_right_eq : splitChild? row27686Orientation.signs box27686_3_gram48_run0 0 0 3 7 (-13577571635840) true = box27686_3_gram48_right := by decide +kernel

private def box27686_3_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram48_left.bind (run row27686Orientation.signs 7 0x4370974090737031974071307031))).map Grid.toRows)
private def box27686_3_gram49_run0 : Option (Grid 12) := box27686_3_gram49_run0Rows.map Grid.ofRows
private theorem box27686_3_gram49_run0_eq : (box27686_3_gram48_left.bind (run row27686Orientation.signs 7 0x4370974090737031974071307031)) = box27686_3_gram49_run0 := by decide +kernel

private theorem box27686_3_gram49_run : box27686_3_gram48_left.bind (run row27686Orientation.signs 7 0x4370974090737031974071307031) = box27686_3_gram49_run0 :=
  box27686_3_gram49_run0_eq

private def box27686_3_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram49_run0 0 0 1 10 (86208089128671) false).map Grid.toRows)
private def box27686_3_gram49_left : Option (Grid 12) := box27686_3_gram49_leftRows.map Grid.ofRows
private theorem box27686_3_gram49_left_eq : splitChild? row27686Orientation.signs box27686_3_gram49_run0 0 0 1 10 (86208089128671) false = box27686_3_gram49_left := by decide +kernel

private def box27686_3_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram49_run0 0 0 1 10 (86208089128671) true).map Grid.toRows)
private def box27686_3_gram49_right : Option (Grid 12) := box27686_3_gram49_rightRows.map Grid.ofRows
private theorem box27686_3_gram49_right_eq : splitChild? row27686Orientation.signs box27686_3_gram49_run0 0 0 1 10 (86208089128671) true = box27686_3_gram49_right := by decide +kernel

private def box27686_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram49_left.bind (run row27686Orientation.signs 6 0x73a88793987087a3a341a471))).map Grid.toRows)
private def box27686_3_gram50_run0 : Option (Grid 12) := box27686_3_gram50_run0Rows.map Grid.ofRows
private theorem box27686_3_gram50_run0_eq : (box27686_3_gram49_left.bind (run row27686Orientation.signs 6 0x73a88793987087a3a341a471)) = box27686_3_gram50_run0 := by decide +kernel

private theorem box27686_3_gram50_run : box27686_3_gram49_left.bind (run row27686Orientation.signs 6 0x73a88793987087a3a341a471) = box27686_3_gram50_run0 :=
  box27686_3_gram50_run0_eq

def box27686_3_gram50 : Tree 12 := .close 6 0x73a88793987087a3a341a471
private theorem box27686_3_gram50_checked : box27686_3_gram50.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram49_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram50_run (by decide +kernel)

private def box27686_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram49_right.bind (run row27686Orientation.signs 2 0x321021a7))).map Grid.toRows)
private def box27686_3_gram51_run0 : Option (Grid 12) := box27686_3_gram51_run0Rows.map Grid.ofRows
private theorem box27686_3_gram51_run0_eq : (box27686_3_gram49_right.bind (run row27686Orientation.signs 2 0x321021a7)) = box27686_3_gram51_run0 := by decide +kernel

private theorem box27686_3_gram51_run : box27686_3_gram49_right.bind (run row27686Orientation.signs 2 0x321021a7) = box27686_3_gram51_run0 :=
  box27686_3_gram51_run0_eq

private def box27686_3_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram51_run0 0 0 1 7 (-179132214652879) false).map Grid.toRows)
private def box27686_3_gram51_left : Option (Grid 12) := box27686_3_gram51_leftRows.map Grid.ofRows
private theorem box27686_3_gram51_left_eq : splitChild? row27686Orientation.signs box27686_3_gram51_run0 0 0 1 7 (-179132214652879) false = box27686_3_gram51_left := by decide +kernel

private def box27686_3_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram51_run0 0 0 1 7 (-179132214652879) true).map Grid.toRows)
private def box27686_3_gram51_right : Option (Grid 12) := box27686_3_gram51_rightRows.map Grid.ofRows
private theorem box27686_3_gram51_right_eq : splitChild? row27686Orientation.signs box27686_3_gram51_run0 0 0 1 7 (-179132214652879) true = box27686_3_gram51_right := by decide +kernel

private def box27686_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram51_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_3_gram52_run0 : Option (Grid 12) := box27686_3_gram52_run0Rows.map Grid.ofRows
private theorem box27686_3_gram52_run0_eq : (box27686_3_gram51_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_3_gram52_run0 := by decide +kernel

private theorem box27686_3_gram52_run : box27686_3_gram51_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_3_gram52_run0 :=
  box27686_3_gram52_run0_eq

def box27686_3_gram52 : Tree 12 := .close 3 0x321021733271
private theorem box27686_3_gram52_checked : box27686_3_gram52.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram51_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram52_run (by decide +kernel)

private def box27686_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram51_right.bind (run row27686Orientation.signs 9 0xa094a983a083a341a04198319173a4714371))).map Grid.toRows)
private def box27686_3_gram53_run0 : Option (Grid 12) := box27686_3_gram53_run0Rows.map Grid.ofRows
private theorem box27686_3_gram53_run0_eq : (box27686_3_gram51_right.bind (run row27686Orientation.signs 9 0xa094a983a083a341a04198319173a4714371)) = box27686_3_gram53_run0 := by decide +kernel

private theorem box27686_3_gram53_run : box27686_3_gram51_right.bind (run row27686Orientation.signs 9 0xa094a983a083a341a04198319173a4714371) = box27686_3_gram53_run0 :=
  box27686_3_gram53_run0_eq

def box27686_3_gram53 : Tree 12 := .close 9 0xa094a983a083a341a04198319173a4714371
private theorem box27686_3_gram53_checked : box27686_3_gram53.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram51_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram53_run (by decide +kernel)

def box27686_3_gram51 : Tree 12 := .split 2 0x321021a7 1 7 (-179132214652879) box27686_3_gram52 box27686_3_gram53
private theorem box27686_3_gram51_checked : box27686_3_gram51.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram49_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram51_run box27686_3_gram51_left_eq box27686_3_gram51_right_eq box27686_3_gram52_checked box27686_3_gram53_checked

def box27686_3_gram49 : Tree 12 := .split 7 0x4370974090737031974071307031 1 10 (86208089128671) box27686_3_gram50 box27686_3_gram51
private theorem box27686_3_gram49_checked : box27686_3_gram49.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram48_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram49_run box27686_3_gram49_left_eq box27686_3_gram49_right_eq box27686_3_gram50_checked box27686_3_gram51_checked

private def box27686_3_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram48_right.bind (run row27686Orientation.signs 21 0x502143702130321080939073a47170319740713021309073703197407130321070317130213032717031))).map Grid.toRows)
private def box27686_3_gram54_run0 : Option (Grid 12) := box27686_3_gram54_run0Rows.map Grid.ofRows
private theorem box27686_3_gram54_run0_eq : (box27686_3_gram48_right.bind (run row27686Orientation.signs 21 0x502143702130321080939073a47170319740713021309073703197407130321070317130213032717031)) = box27686_3_gram54_run0 := by decide +kernel

private theorem box27686_3_gram54_run : box27686_3_gram48_right.bind (run row27686Orientation.signs 21 0x502143702130321080939073a47170319740713021309073703197407130321070317130213032717031) = box27686_3_gram54_run0 :=
  box27686_3_gram54_run0_eq

private def box27686_3_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram54_run0 0 0 1 10 (86208089128671) false).map Grid.toRows)
private def box27686_3_gram54_left : Option (Grid 12) := box27686_3_gram54_leftRows.map Grid.ofRows
private theorem box27686_3_gram54_left_eq : splitChild? row27686Orientation.signs box27686_3_gram54_run0 0 0 1 10 (86208089128671) false = box27686_3_gram54_left := by decide +kernel

private def box27686_3_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram54_run0 0 0 1 10 (86208089128671) true).map Grid.toRows)
private def box27686_3_gram54_right : Option (Grid 12) := box27686_3_gram54_rightRows.map Grid.ofRows
private theorem box27686_3_gram54_right_eq : splitChild? row27686Orientation.signs box27686_3_gram54_run0 0 0 1 10 (86208089128671) true = box27686_3_gram54_right := by decide +kernel

private def box27686_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram54_left.bind (run row27686Orientation.signs 7 0xa983a970987087a380a3a073a341))).map Grid.toRows)
private def box27686_3_gram55_run0 : Option (Grid 12) := box27686_3_gram55_run0Rows.map Grid.ofRows
private theorem box27686_3_gram55_run0_eq : (box27686_3_gram54_left.bind (run row27686Orientation.signs 7 0xa983a970987087a380a3a073a341)) = box27686_3_gram55_run0 := by decide +kernel

private theorem box27686_3_gram55_run : box27686_3_gram54_left.bind (run row27686Orientation.signs 7 0xa983a970987087a380a3a073a341) = box27686_3_gram55_run0 :=
  box27686_3_gram55_run0_eq

def box27686_3_gram55 : Tree 12 := .close 7 0xa983a970987087a380a3a073a341
private theorem box27686_3_gram55_checked : box27686_3_gram55.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram54_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram55_run (by decide +kernel)

private def box27686_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram54_right.bind (run row27686Orientation.signs 21 0xa983a341a490a9709870873080a9a9838073a051a041a970987087a380a3a073507375a1a471a051a341))).map Grid.toRows)
private def box27686_3_gram56_run0 : Option (Grid 12) := box27686_3_gram56_run0Rows.map Grid.ofRows
private theorem box27686_3_gram56_run0_eq : (box27686_3_gram54_right.bind (run row27686Orientation.signs 21 0xa983a341a490a9709870873080a9a9838073a051a041a970987087a380a3a073507375a1a471a051a341)) = box27686_3_gram56_run0 := by decide +kernel

private theorem box27686_3_gram56_run : box27686_3_gram54_right.bind (run row27686Orientation.signs 21 0xa983a341a490a9709870873080a9a9838073a051a041a970987087a380a3a073507375a1a471a051a341) = box27686_3_gram56_run0 :=
  box27686_3_gram56_run0_eq

def box27686_3_gram56 : Tree 12 := .close 21 0xa983a341a490a9709870873080a9a9838073a051a041a970987087a380a3a073507375a1a471a051a341
private theorem box27686_3_gram56_checked : box27686_3_gram56.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram54_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram56_run (by decide +kernel)

def box27686_3_gram54 : Tree 12 := .split 21 0x502143702130321080939073a47170319740713021309073703197407130321070317130213032717031 1 10 (86208089128671) box27686_3_gram55 box27686_3_gram56
private theorem box27686_3_gram54_checked : box27686_3_gram54.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram48_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram54_run box27686_3_gram54_left_eq box27686_3_gram54_right_eq box27686_3_gram55_checked box27686_3_gram56_checked

def box27686_3_gram48 : Tree 12 := .split 2 0xa974a471 3 7 (-13577571635840) box27686_3_gram49 box27686_3_gram54
private theorem box27686_3_gram48_checked : box27686_3_gram48.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram42_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram48_run box27686_3_gram48_left_eq box27686_3_gram48_right_eq box27686_3_gram49_checked box27686_3_gram54_checked

def box27686_3_gram42 : Tree 12 := .split 3 0x547197417541 1 10 (62544355963930) box27686_3_gram43 box27686_3_gram48
private theorem box27686_3_gram42_checked : box27686_3_gram42.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram41_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram42_run box27686_3_gram42_left_eq box27686_3_gram42_right_eq box27686_3_gram43_checked box27686_3_gram48_checked

private theorem box27686_3_gram57_run : box27686_3_gram41_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram41_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram41_right

private def box27686_3_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram41_right 0 0 1 10 (62544355963930) false).map Grid.toRows)
private def box27686_3_gram57_left : Option (Grid 12) := box27686_3_gram57_leftRows.map Grid.ofRows
private theorem box27686_3_gram57_left_eq : splitChild? row27686Orientation.signs box27686_3_gram41_right 0 0 1 10 (62544355963930) false = box27686_3_gram57_left := by decide +kernel

private def box27686_3_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram41_right 0 0 1 10 (62544355963930) true).map Grid.toRows)
private def box27686_3_gram57_right : Option (Grid 12) := box27686_3_gram57_rightRows.map Grid.ofRows
private theorem box27686_3_gram57_right_eq : splitChild? row27686Orientation.signs box27686_3_gram41_right 0 0 1 10 (62544355963930) true = box27686_3_gram57_right := by decide +kernel

private theorem box27686_3_gram58_run : box27686_3_gram57_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram57_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram57_left

private def box27686_3_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram57_left 0 0 3 7 (-13577571635840) false).map Grid.toRows)
private def box27686_3_gram58_left : Option (Grid 12) := box27686_3_gram58_leftRows.map Grid.ofRows
private theorem box27686_3_gram58_left_eq : splitChild? row27686Orientation.signs box27686_3_gram57_left 0 0 3 7 (-13577571635840) false = box27686_3_gram58_left := by decide +kernel

private def box27686_3_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram57_left 0 0 3 7 (-13577571635840) true).map Grid.toRows)
private def box27686_3_gram58_right : Option (Grid 12) := box27686_3_gram58_rightRows.map Grid.ofRows
private theorem box27686_3_gram58_right_eq : splitChild? row27686Orientation.signs box27686_3_gram57_left 0 0 3 7 (-13577571635840) true = box27686_3_gram58_right := by decide +kernel

private theorem box27686_3_gram59_run : box27686_3_gram58_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram58_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram58_left

private def box27686_3_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram58_left 0 0 1 7 (-133535555458156) false).map Grid.toRows)
private def box27686_3_gram59_left : Option (Grid 12) := box27686_3_gram59_leftRows.map Grid.ofRows
private theorem box27686_3_gram59_left_eq : splitChild? row27686Orientation.signs box27686_3_gram58_left 0 0 1 7 (-133535555458156) false = box27686_3_gram59_left := by decide +kernel

private def box27686_3_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram58_left 0 0 1 7 (-133535555458156) true).map Grid.toRows)
private def box27686_3_gram59_right : Option (Grid 12) := box27686_3_gram59_rightRows.map Grid.ofRows
private theorem box27686_3_gram59_right_eq : splitChild? row27686Orientation.signs box27686_3_gram58_left 0 0 1 7 (-133535555458156) true = box27686_3_gram59_right := by decide +kernel

private def box27686_3_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram59_left.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031))).map Grid.toRows)
private def box27686_3_gram60_run0 : Option (Grid 12) := box27686_3_gram60_run0Rows.map Grid.ofRows
private theorem box27686_3_gram60_run0_eq : (box27686_3_gram59_left.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031)) = box27686_3_gram60_run0 := by decide +kernel

private theorem box27686_3_gram60_run : box27686_3_gram59_left.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031) = box27686_3_gram60_run0 :=
  box27686_3_gram60_run0_eq

def box27686_3_gram60 : Tree 12 := .close 7 0x73a8879191739740a37197417031
private theorem box27686_3_gram60_checked : box27686_3_gram60.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram59_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram60_run (by decide +kernel)

private def box27686_3_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram59_right.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031))).map Grid.toRows)
private def box27686_3_gram61_run0 : Option (Grid 12) := box27686_3_gram61_run0Rows.map Grid.ofRows
private theorem box27686_3_gram61_run0_eq : (box27686_3_gram59_right.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031)) = box27686_3_gram61_run0 := by decide +kernel

private theorem box27686_3_gram61_run : box27686_3_gram59_right.bind (run row27686Orientation.signs 7 0x73a8879191739740a37197417031) = box27686_3_gram61_run0 :=
  box27686_3_gram61_run0_eq

def box27686_3_gram61 : Tree 12 := .close 7 0x73a8879191739740a37197417031
private theorem box27686_3_gram61_checked : box27686_3_gram61.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram59_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram61_run (by decide +kernel)

def box27686_3_gram59 : Tree 12 := .split 0 0x0 1 7 (-133535555458156) box27686_3_gram60 box27686_3_gram61
private theorem box27686_3_gram59_checked : box27686_3_gram59.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram58_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram59_run box27686_3_gram59_left_eq box27686_3_gram59_right_eq box27686_3_gram60_checked box27686_3_gram61_checked

private theorem box27686_3_gram62_run : box27686_3_gram58_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram58_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram58_right

private def box27686_3_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram58_right 0 0 1 7 (-133535555458156) false).map Grid.toRows)
private def box27686_3_gram62_left : Option (Grid 12) := box27686_3_gram62_leftRows.map Grid.ofRows
private theorem box27686_3_gram62_left_eq : splitChild? row27686Orientation.signs box27686_3_gram58_right 0 0 1 7 (-133535555458156) false = box27686_3_gram62_left := by decide +kernel

private def box27686_3_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram58_right 0 0 1 7 (-133535555458156) true).map Grid.toRows)
private def box27686_3_gram62_right : Option (Grid 12) := box27686_3_gram62_rightRows.map Grid.ofRows
private theorem box27686_3_gram62_right_eq : splitChild? row27686Orientation.signs box27686_3_gram58_right 0 0 1 7 (-133535555458156) true = box27686_3_gram62_right := by decide +kernel

private def box27686_3_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram62_left.bind (run row27686Orientation.signs 8 0x87919173437143709740a47197417031))).map Grid.toRows)
private def box27686_3_gram63_run0 : Option (Grid 12) := box27686_3_gram63_run0Rows.map Grid.ofRows
private theorem box27686_3_gram63_run0_eq : (box27686_3_gram62_left.bind (run row27686Orientation.signs 8 0x87919173437143709740a47197417031)) = box27686_3_gram63_run0 := by decide +kernel

private theorem box27686_3_gram63_run : box27686_3_gram62_left.bind (run row27686Orientation.signs 8 0x87919173437143709740a47197417031) = box27686_3_gram63_run0 :=
  box27686_3_gram63_run0_eq

private def box27686_3_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram63_run0 0 0 1 10 (38880622799189) false).map Grid.toRows)
private def box27686_3_gram63_left : Option (Grid 12) := box27686_3_gram63_leftRows.map Grid.ofRows
private theorem box27686_3_gram63_left_eq : splitChild? row27686Orientation.signs box27686_3_gram63_run0 0 0 1 10 (38880622799189) false = box27686_3_gram63_left := by decide +kernel

private def box27686_3_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram63_run0 0 0 1 10 (38880622799189) true).map Grid.toRows)
private def box27686_3_gram63_right : Option (Grid 12) := box27686_3_gram63_rightRows.map Grid.ofRows
private theorem box27686_3_gram63_right_eq : splitChild? row27686Orientation.signs box27686_3_gram63_run0 0 0 1 10 (38880622799189) true = box27686_3_gram63_right := by decide +kernel

private def box27686_3_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram63_left.bind (run row27686Orientation.signs 3 0x73a8a341a471))).map Grid.toRows)
private def box27686_3_gram64_run0 : Option (Grid 12) := box27686_3_gram64_run0Rows.map Grid.ofRows
private theorem box27686_3_gram64_run0_eq : (box27686_3_gram63_left.bind (run row27686Orientation.signs 3 0x73a8a341a471)) = box27686_3_gram64_run0 := by decide +kernel

private theorem box27686_3_gram64_run : box27686_3_gram63_left.bind (run row27686Orientation.signs 3 0x73a8a341a471) = box27686_3_gram64_run0 :=
  box27686_3_gram64_run0_eq

def box27686_3_gram64 : Tree 12 := .close 3 0x73a8a341a471
private theorem box27686_3_gram64_checked : box27686_3_gram64.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram63_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram64_run (by decide +kernel)

private def box27686_3_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram63_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_3_gram65_run0 : Option (Grid 12) := box27686_3_gram65_run0Rows.map Grid.ofRows
private theorem box27686_3_gram65_run0_eq : (box27686_3_gram63_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_3_gram65_run0 := by decide +kernel

private theorem box27686_3_gram65_run : box27686_3_gram63_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_3_gram65_run0 :=
  box27686_3_gram65_run0_eq

def box27686_3_gram65 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_3_gram65_checked : box27686_3_gram65.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram63_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram65_run (by decide +kernel)

def box27686_3_gram63 : Tree 12 := .split 8 0x87919173437143709740a47197417031 1 10 (38880622799189) box27686_3_gram64 box27686_3_gram65
private theorem box27686_3_gram63_checked : box27686_3_gram63.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram62_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram63_run box27686_3_gram63_left_eq box27686_3_gram63_right_eq box27686_3_gram64_checked box27686_3_gram65_checked

private def box27686_3_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram62_right.bind (run row27686Orientation.signs 12 0x9831917397404031437143919173a9419740a47197417031))).map Grid.toRows)
private def box27686_3_gram66_run0 : Option (Grid 12) := box27686_3_gram66_run0Rows.map Grid.ofRows
private theorem box27686_3_gram66_run0_eq : (box27686_3_gram62_right.bind (run row27686Orientation.signs 12 0x9831917397404031437143919173a9419740a47197417031)) = box27686_3_gram66_run0 := by decide +kernel

private theorem box27686_3_gram66_run : box27686_3_gram62_right.bind (run row27686Orientation.signs 12 0x9831917397404031437143919173a9419740a47197417031) = box27686_3_gram66_run0 :=
  box27686_3_gram66_run0_eq

private def box27686_3_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram66_run0 0 0 1 10 (38880622799189) false).map Grid.toRows)
private def box27686_3_gram66_left : Option (Grid 12) := box27686_3_gram66_leftRows.map Grid.ofRows
private theorem box27686_3_gram66_left_eq : splitChild? row27686Orientation.signs box27686_3_gram66_run0 0 0 1 10 (38880622799189) false = box27686_3_gram66_left := by decide +kernel

private def box27686_3_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram66_run0 0 0 1 10 (38880622799189) true).map Grid.toRows)
private def box27686_3_gram66_right : Option (Grid 12) := box27686_3_gram66_rightRows.map Grid.ofRows
private theorem box27686_3_gram66_right_eq : splitChild? row27686Orientation.signs box27686_3_gram66_run0 0 0 1 10 (38880622799189) true = box27686_3_gram66_right := by decide +kernel

private def box27686_3_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram66_left.bind (run row27686Orientation.signs 6 0x987398a187a187a3a983a341))).map Grid.toRows)
private def box27686_3_gram67_run0 : Option (Grid 12) := box27686_3_gram67_run0Rows.map Grid.ofRows
private theorem box27686_3_gram67_run0_eq : (box27686_3_gram66_left.bind (run row27686Orientation.signs 6 0x987398a187a187a3a983a341)) = box27686_3_gram67_run0 := by decide +kernel

private theorem box27686_3_gram67_run : box27686_3_gram66_left.bind (run row27686Orientation.signs 6 0x987398a187a187a3a983a341) = box27686_3_gram67_run0 :=
  box27686_3_gram67_run0_eq

def box27686_3_gram67 : Tree 12 := .close 6 0x987398a187a187a3a983a341
private theorem box27686_3_gram67_checked : box27686_3_gram67.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram66_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram67_run (by decide +kernel)

private def box27686_3_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram66_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_3_gram68_run0 : Option (Grid 12) := box27686_3_gram68_run0Rows.map Grid.ofRows
private theorem box27686_3_gram68_run0_eq : (box27686_3_gram66_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_3_gram68_run0 := by decide +kernel

private theorem box27686_3_gram68_run : box27686_3_gram66_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_3_gram68_run0 :=
  box27686_3_gram68_run0_eq

def box27686_3_gram68 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_3_gram68_checked : box27686_3_gram68.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram66_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram68_run (by decide +kernel)

def box27686_3_gram66 : Tree 12 := .split 12 0x9831917397404031437143919173a9419740a47197417031 1 10 (38880622799189) box27686_3_gram67 box27686_3_gram68
private theorem box27686_3_gram66_checked : box27686_3_gram66.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram62_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram66_run box27686_3_gram66_left_eq box27686_3_gram66_right_eq box27686_3_gram67_checked box27686_3_gram68_checked

def box27686_3_gram62 : Tree 12 := .split 0 0x0 1 7 (-133535555458156) box27686_3_gram63 box27686_3_gram66
private theorem box27686_3_gram62_checked : box27686_3_gram62.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram58_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram62_run box27686_3_gram62_left_eq box27686_3_gram62_right_eq box27686_3_gram63_checked box27686_3_gram66_checked

def box27686_3_gram58 : Tree 12 := .split 0 0x0 3 7 (-13577571635840) box27686_3_gram59 box27686_3_gram62
private theorem box27686_3_gram58_checked : box27686_3_gram58.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram57_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram58_run box27686_3_gram58_left_eq box27686_3_gram58_right_eq box27686_3_gram59_checked box27686_3_gram62_checked

private def box27686_3_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram57_right.bind (run row27686Orientation.signs 2 0xa941a471))).map Grid.toRows)
private def box27686_3_gram69_run0 : Option (Grid 12) := box27686_3_gram69_run0Rows.map Grid.ofRows
private theorem box27686_3_gram69_run0_eq : (box27686_3_gram57_right.bind (run row27686Orientation.signs 2 0xa941a471)) = box27686_3_gram69_run0 := by decide +kernel

private theorem box27686_3_gram69_run : box27686_3_gram57_right.bind (run row27686Orientation.signs 2 0xa941a471) = box27686_3_gram69_run0 :=
  box27686_3_gram69_run0_eq

private def box27686_3_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram69_run0 0 0 3 7 (-13577571635840) false).map Grid.toRows)
private def box27686_3_gram69_left : Option (Grid 12) := box27686_3_gram69_leftRows.map Grid.ofRows
private theorem box27686_3_gram69_left_eq : splitChild? row27686Orientation.signs box27686_3_gram69_run0 0 0 3 7 (-13577571635840) false = box27686_3_gram69_left := by decide +kernel

private def box27686_3_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram69_run0 0 0 3 7 (-13577571635840) true).map Grid.toRows)
private def box27686_3_gram69_right : Option (Grid 12) := box27686_3_gram69_rightRows.map Grid.ofRows
private theorem box27686_3_gram69_right_eq : splitChild? row27686Orientation.signs box27686_3_gram69_run0 0 0 3 7 (-13577571635840) true = box27686_3_gram69_right := by decide +kernel

private theorem box27686_3_gram70_run : box27686_3_gram69_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram69_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram69_left

private def box27686_3_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram69_left 0 0 1 7 (-133535555458156) false).map Grid.toRows)
private def box27686_3_gram70_left : Option (Grid 12) := box27686_3_gram70_leftRows.map Grid.ofRows
private theorem box27686_3_gram70_left_eq : splitChild? row27686Orientation.signs box27686_3_gram69_left 0 0 1 7 (-133535555458156) false = box27686_3_gram70_left := by decide +kernel

private def box27686_3_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram69_left 0 0 1 7 (-133535555458156) true).map Grid.toRows)
private def box27686_3_gram70_right : Option (Grid 12) := box27686_3_gram70_rightRows.map Grid.ofRows
private theorem box27686_3_gram70_right_eq : splitChild? row27686Orientation.signs box27686_3_gram69_left 0 0 1 7 (-133535555458156) true = box27686_3_gram70_right := by decide +kernel

private def box27686_3_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram70_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031))).map Grid.toRows)
private def box27686_3_gram71_run0 : Option (Grid 12) := box27686_3_gram71_run0Rows.map Grid.ofRows
private theorem box27686_3_gram71_run0_eq : (box27686_3_gram70_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031)) = box27686_3_gram71_run0 := by decide +kernel

private theorem box27686_3_gram71_run : box27686_3_gram70_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031) = box27686_3_gram71_run0 :=
  box27686_3_gram71_run0_eq

def box27686_3_gram71 : Tree 12 := .close 8 0x73a88793983191739740a37197417031
private theorem box27686_3_gram71_checked : box27686_3_gram71.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram70_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram71_run (by decide +kernel)

private def box27686_3_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram70_right.bind (run row27686Orientation.signs 8 0x73a88793a37198319173974097417031))).map Grid.toRows)
private def box27686_3_gram72_run0 : Option (Grid 12) := box27686_3_gram72_run0Rows.map Grid.ofRows
private theorem box27686_3_gram72_run0_eq : (box27686_3_gram70_right.bind (run row27686Orientation.signs 8 0x73a88793a37198319173974097417031)) = box27686_3_gram72_run0 := by decide +kernel

private theorem box27686_3_gram72_run : box27686_3_gram70_right.bind (run row27686Orientation.signs 8 0x73a88793a37198319173974097417031) = box27686_3_gram72_run0 :=
  box27686_3_gram72_run0_eq

def box27686_3_gram72 : Tree 12 := .close 8 0x73a88793a37198319173974097417031
private theorem box27686_3_gram72_checked : box27686_3_gram72.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram70_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram72_run (by decide +kernel)

def box27686_3_gram70 : Tree 12 := .split 0 0x0 1 7 (-133535555458156) box27686_3_gram71 box27686_3_gram72
private theorem box27686_3_gram70_checked : box27686_3_gram70.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram69_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram70_run box27686_3_gram70_left_eq box27686_3_gram70_right_eq box27686_3_gram71_checked box27686_3_gram72_checked

private theorem box27686_3_gram73_run : box27686_3_gram69_right.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram69_right :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram69_right

private def box27686_3_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram69_right 0 0 1 7 (-133535555458156) false).map Grid.toRows)
private def box27686_3_gram73_left : Option (Grid 12) := box27686_3_gram73_leftRows.map Grid.ofRows
private theorem box27686_3_gram73_left_eq : splitChild? row27686Orientation.signs box27686_3_gram69_right 0 0 1 7 (-133535555458156) false = box27686_3_gram73_left := by decide +kernel

private def box27686_3_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram69_right 0 0 1 7 (-133535555458156) true).map Grid.toRows)
private def box27686_3_gram73_right : Option (Grid 12) := box27686_3_gram73_rightRows.map Grid.ofRows
private theorem box27686_3_gram73_right_eq : splitChild? row27686Orientation.signs box27686_3_gram69_right 0 0 1 7 (-133535555458156) true = box27686_3_gram73_right := by decide +kernel

private def box27686_3_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram73_left.bind (run row27686Orientation.signs 9 0x9073437143709740507375a1a47197417031))).map Grid.toRows)
private def box27686_3_gram74_run0 : Option (Grid 12) := box27686_3_gram74_run0Rows.map Grid.ofRows
private theorem box27686_3_gram74_run0_eq : (box27686_3_gram73_left.bind (run row27686Orientation.signs 9 0x9073437143709740507375a1a47197417031)) = box27686_3_gram74_run0 := by decide +kernel

private theorem box27686_3_gram74_run : box27686_3_gram73_left.bind (run row27686Orientation.signs 9 0x9073437143709740507375a1a47197417031) = box27686_3_gram74_run0 :=
  box27686_3_gram74_run0_eq

private def box27686_3_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram74_run0 0 0 1 10 (86208089128671) false).map Grid.toRows)
private def box27686_3_gram74_left : Option (Grid 12) := box27686_3_gram74_leftRows.map Grid.ofRows
private theorem box27686_3_gram74_left_eq : splitChild? row27686Orientation.signs box27686_3_gram74_run0 0 0 1 10 (86208089128671) false = box27686_3_gram74_left := by decide +kernel

private def box27686_3_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram74_run0 0 0 1 10 (86208089128671) true).map Grid.toRows)
private def box27686_3_gram74_right : Option (Grid 12) := box27686_3_gram74_rightRows.map Grid.ofRows
private theorem box27686_3_gram74_right_eq : splitChild? row27686Orientation.signs box27686_3_gram74_run0 0 0 1 10 (86208089128671) true = box27686_3_gram74_right := by decide +kernel

private def box27686_3_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram74_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341))).map Grid.toRows)
private def box27686_3_gram75_run0 : Option (Grid 12) := box27686_3_gram75_run0Rows.map Grid.ofRows
private theorem box27686_3_gram75_run0_eq : (box27686_3_gram74_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341)) = box27686_3_gram75_run0 := by decide +kernel

private theorem box27686_3_gram75_run : box27686_3_gram74_left.bind (run row27686Orientation.signs 5 0x987387a1987087a3a341) = box27686_3_gram75_run0 :=
  box27686_3_gram75_run0_eq

def box27686_3_gram75 : Tree 12 := .close 5 0x987387a1987087a3a341
private theorem box27686_3_gram75_checked : box27686_3_gram75.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram74_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram75_run (by decide +kernel)

private def box27686_3_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram74_right.bind (run row27686Orientation.signs 11 0xa094a983a341a041987087a380a3a471a051a341a041))).map Grid.toRows)
private def box27686_3_gram76_run0 : Option (Grid 12) := box27686_3_gram76_run0Rows.map Grid.ofRows
private theorem box27686_3_gram76_run0_eq : (box27686_3_gram74_right.bind (run row27686Orientation.signs 11 0xa094a983a341a041987087a380a3a471a051a341a041)) = box27686_3_gram76_run0 := by decide +kernel

private theorem box27686_3_gram76_run : box27686_3_gram74_right.bind (run row27686Orientation.signs 11 0xa094a983a341a041987087a380a3a471a051a341a041) = box27686_3_gram76_run0 :=
  box27686_3_gram76_run0_eq

def box27686_3_gram76 : Tree 12 := .close 11 0xa094a983a341a041987087a380a3a471a051a341a041
private theorem box27686_3_gram76_checked : box27686_3_gram76.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram74_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram76_run (by decide +kernel)

def box27686_3_gram74 : Tree 12 := .split 9 0x9073437143709740507375a1a47197417031 1 10 (86208089128671) box27686_3_gram75 box27686_3_gram76
private theorem box27686_3_gram74_checked : box27686_3_gram74.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram73_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram74_run box27686_3_gram74_left_eq box27686_3_gram74_right_eq box27686_3_gram75_checked box27686_3_gram76_checked

private def box27686_3_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram73_right.bind (run row27686Orientation.signs 9 0x917343719740437575a154a1a47197417031))).map Grid.toRows)
private def box27686_3_gram77_run0 : Option (Grid 12) := box27686_3_gram77_run0Rows.map Grid.ofRows
private theorem box27686_3_gram77_run0_eq : (box27686_3_gram73_right.bind (run row27686Orientation.signs 9 0x917343719740437575a154a1a47197417031)) = box27686_3_gram77_run0 := by decide +kernel

private theorem box27686_3_gram77_run : box27686_3_gram73_right.bind (run row27686Orientation.signs 9 0x917343719740437575a154a1a47197417031) = box27686_3_gram77_run0 :=
  box27686_3_gram77_run0_eq

private def box27686_3_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram77_run0 0 0 1 10 (86208089128671) false).map Grid.toRows)
private def box27686_3_gram77_left : Option (Grid 12) := box27686_3_gram77_leftRows.map Grid.ofRows
private theorem box27686_3_gram77_left_eq : splitChild? row27686Orientation.signs box27686_3_gram77_run0 0 0 1 10 (86208089128671) false = box27686_3_gram77_left := by decide +kernel

private def box27686_3_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram77_run0 0 0 1 10 (86208089128671) true).map Grid.toRows)
private def box27686_3_gram77_right : Option (Grid 12) := box27686_3_gram77_rightRows.map Grid.ofRows
private theorem box27686_3_gram77_right_eq : splitChild? row27686Orientation.signs box27686_3_gram77_run0 0 0 1 10 (86208089128671) true = box27686_3_gram77_right := by decide +kernel

private def box27686_3_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram77_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_3_gram78_run0 : Option (Grid 12) := box27686_3_gram78_run0Rows.map Grid.ofRows
private theorem box27686_3_gram78_run0_eq : (box27686_3_gram77_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_3_gram78_run0 := by decide +kernel

private theorem box27686_3_gram78_run : box27686_3_gram77_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_3_gram78_run0 :=
  box27686_3_gram78_run0_eq

def box27686_3_gram78 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_3_gram78_checked : box27686_3_gram78.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram77_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram78_run (by decide +kernel)

private def box27686_3_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram77_right.bind (run row27686Orientation.signs 8 0x90749783987387a1987187a3a341a471))).map Grid.toRows)
private def box27686_3_gram79_run0 : Option (Grid 12) := box27686_3_gram79_run0Rows.map Grid.ofRows
private theorem box27686_3_gram79_run0_eq : (box27686_3_gram77_right.bind (run row27686Orientation.signs 8 0x90749783987387a1987187a3a341a471)) = box27686_3_gram79_run0 := by decide +kernel

private theorem box27686_3_gram79_run : box27686_3_gram77_right.bind (run row27686Orientation.signs 8 0x90749783987387a1987187a3a341a471) = box27686_3_gram79_run0 :=
  box27686_3_gram79_run0_eq

def box27686_3_gram79 : Tree 12 := .close 8 0x90749783987387a1987187a3a341a471
private theorem box27686_3_gram79_checked : box27686_3_gram79.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram77_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram79_run (by decide +kernel)

def box27686_3_gram77 : Tree 12 := .split 9 0x917343719740437575a154a1a47197417031 1 10 (86208089128671) box27686_3_gram78 box27686_3_gram79
private theorem box27686_3_gram77_checked : box27686_3_gram77.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram73_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram77_run box27686_3_gram77_left_eq box27686_3_gram77_right_eq box27686_3_gram78_checked box27686_3_gram79_checked

def box27686_3_gram73 : Tree 12 := .split 0 0x0 1 7 (-133535555458156) box27686_3_gram74 box27686_3_gram77
private theorem box27686_3_gram73_checked : box27686_3_gram73.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram69_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram73_run box27686_3_gram73_left_eq box27686_3_gram73_right_eq box27686_3_gram74_checked box27686_3_gram77_checked

def box27686_3_gram69 : Tree 12 := .split 2 0xa941a471 3 7 (-13577571635840) box27686_3_gram70 box27686_3_gram73
private theorem box27686_3_gram69_checked : box27686_3_gram69.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram57_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram69_run box27686_3_gram69_left_eq box27686_3_gram69_right_eq box27686_3_gram70_checked box27686_3_gram73_checked

def box27686_3_gram57 : Tree 12 := .split 0 0x0 1 10 (62544355963930) box27686_3_gram58 box27686_3_gram69
private theorem box27686_3_gram57_checked : box27686_3_gram57.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram41_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram57_run box27686_3_gram57_left_eq box27686_3_gram57_right_eq box27686_3_gram58_checked box27686_3_gram69_checked

def box27686_3_gram41 : Tree 12 := .split 0 0x0 1 7 (-157199288622897) box27686_3_gram42 box27686_3_gram57
private theorem box27686_3_gram41_checked : box27686_3_gram41.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram21_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram41_run box27686_3_gram41_left_eq box27686_3_gram41_right_eq box27686_3_gram42_checked box27686_3_gram57_checked

def box27686_3_gram21 : Tree 12 := .split 0 0x0 3 7 (-37811385701198) box27686_3_gram22 box27686_3_gram41
theorem box27686_3_gram21_checked : box27686_3_gram21.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram20_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram21_run box27686_3_gram21_left_eq box27686_3_gram21_right_eq box27686_3_gram22_checked box27686_3_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
