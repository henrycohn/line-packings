module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_13_gram25_run : box27686_13_gram24_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram24_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram24_left

private def box27686_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram24_left 0 0 3 7 (-33223456486557) false).map Grid.toRows)
private def box27686_13_gram25_left : Option (Grid 12) := box27686_13_gram25_leftRows.map Grid.ofRows
private theorem box27686_13_gram25_left_eq : splitChild? row27686Orientation.signs box27686_13_gram24_left 0 0 3 7 (-33223456486557) false = box27686_13_gram25_left := by decide +kernel

private def box27686_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram24_left 0 0 3 7 (-33223456486557) true).map Grid.toRows)
private def box27686_13_gram25_right : Option (Grid 12) := box27686_13_gram25_rightRows.map Grid.ofRows
private theorem box27686_13_gram25_right_eq : splitChild? row27686Orientation.signs box27686_13_gram24_left 0 0 3 7 (-33223456486557) true = box27686_13_gram25_right := by decide +kernel

private theorem box27686_13_gram26_run : box27686_13_gram25_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram25_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram25_left

private def box27686_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram25_left 0 0 1 7 (-159931728949548) false).map Grid.toRows)
private def box27686_13_gram26_left : Option (Grid 12) := box27686_13_gram26_leftRows.map Grid.ofRows
private theorem box27686_13_gram26_left_eq : splitChild? row27686Orientation.signs box27686_13_gram25_left 0 0 1 7 (-159931728949548) false = box27686_13_gram26_left := by decide +kernel

private def box27686_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram25_left 0 0 1 7 (-159931728949548) true).map Grid.toRows)
private def box27686_13_gram26_right : Option (Grid 12) := box27686_13_gram26_rightRows.map Grid.ofRows
private theorem box27686_13_gram26_right_eq : splitChild? row27686Orientation.signs box27686_13_gram25_left 0 0 1 7 (-159931728949548) true = box27686_13_gram26_right := by decide +kernel

private def box27686_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram26_left.bind (run row27686Orientation.signs 7 0x4351974091745471974175417031))).map Grid.toRows)
private def box27686_13_gram27_run0 : Option (Grid 12) := box27686_13_gram27_run0Rows.map Grid.ofRows
private theorem box27686_13_gram27_run0_eq : (box27686_13_gram26_left.bind (run row27686Orientation.signs 7 0x4351974091745471974175417031)) = box27686_13_gram27_run0 := by decide +kernel

private theorem box27686_13_gram27_run : box27686_13_gram26_left.bind (run row27686Orientation.signs 7 0x4351974091745471974175417031) = box27686_13_gram27_run0 :=
  box27686_13_gram27_run0_eq

private def box27686_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram27_run0 0 0 1 10 (67047317874557) false).map Grid.toRows)
private def box27686_13_gram27_left : Option (Grid 12) := box27686_13_gram27_leftRows.map Grid.ofRows
private theorem box27686_13_gram27_left_eq : splitChild? row27686Orientation.signs box27686_13_gram27_run0 0 0 1 10 (67047317874557) false = box27686_13_gram27_left := by decide +kernel

private def box27686_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram27_run0 0 0 1 10 (67047317874557) true).map Grid.toRows)
private def box27686_13_gram27_right : Option (Grid 12) := box27686_13_gram27_rightRows.map Grid.ofRows
private theorem box27686_13_gram27_right_eq : splitChild? row27686Orientation.signs box27686_13_gram27_run0 0 0 1 10 (67047317874557) true = box27686_13_gram27_right := by decide +kernel

private def box27686_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram27_left.bind (run row27686Orientation.signs 32 0x21a771a470314031a4714371a2517341437021a771a4a1744391a471a2517341703121a771a491734391a471a251974021a771a4a1749173a471a251703121a771a4a174a471a25121a771a4a47171a4a174a451))).map Grid.toRows)
private def box27686_13_gram28_run0 : Option (Grid 12) := box27686_13_gram28_run0Rows.map Grid.ofRows
private theorem box27686_13_gram28_run0_eq : (box27686_13_gram27_left.bind (run row27686Orientation.signs 32 0x21a771a470314031a4714371a2517341437021a771a4a1744391a471a2517341703121a771a491734391a471a251974021a771a4a1749173a471a251703121a771a4a174a471a25121a771a4a47171a4a174a451)) = box27686_13_gram28_run0 := by decide +kernel

private def box27686_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram28_run0.bind (run row27686Orientation.signs 10 0x21a771a470314031a4714371a2517341437021a7))).map Grid.toRows)
private def box27686_13_gram28_run32 : Option (Grid 12) := box27686_13_gram28_run32Rows.map Grid.ofRows
private theorem box27686_13_gram28_run32_eq : (box27686_13_gram28_run0.bind (run row27686Orientation.signs 10 0x21a771a470314031a4714371a2517341437021a7)) = box27686_13_gram28_run32 := by decide +kernel

private theorem box27686_13_gram28_run : box27686_13_gram27_left.bind (run row27686Orientation.signs 42 0x21a771a470314031a4714371a2517341437021a771a4a1744391a471a2517341703121a771a491734391a471a251974021a771a4a1749173a471a251703121a771a4a174a471a25121a771a4a47171a4a174a451) = box27686_13_gram28_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x21a771a470314031a4714371a2517341437021a771a4a1744391a471a2517341703121a771a491734391a471a251974021a771a4a1749173a471a251703121a771a4a174a471a25121a771a4a47171a4a174a451 box27686_13_gram28_run0_eq (box27686_13_gram28_run32_eq)

private def box27686_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram28_run32 0 0 1 10 (45148980330614) false).map Grid.toRows)
private def box27686_13_gram28_left : Option (Grid 12) := box27686_13_gram28_leftRows.map Grid.ofRows
private theorem box27686_13_gram28_left_eq : splitChild? row27686Orientation.signs box27686_13_gram28_run32 0 0 1 10 (45148980330614) false = box27686_13_gram28_left := by decide +kernel

private def box27686_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram28_run32 0 0 1 10 (45148980330614) true).map Grid.toRows)
private def box27686_13_gram28_right : Option (Grid 12) := box27686_13_gram28_rightRows.map Grid.ofRows
private theorem box27686_13_gram28_right_eq : splitChild? row27686Orientation.signs box27686_13_gram28_run32 0 0 1 10 (45148980330614) true = box27686_13_gram28_right := by decide +kernel

private def box27686_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram28_left.bind (run row27686Orientation.signs 2 0x705275a1))).map Grid.toRows)
private def box27686_13_gram29_run0 : Option (Grid 12) := box27686_13_gram29_run0Rows.map Grid.ofRows
private theorem box27686_13_gram29_run0_eq : (box27686_13_gram28_left.bind (run row27686Orientation.signs 2 0x705275a1)) = box27686_13_gram29_run0 := by decide +kernel

private theorem box27686_13_gram29_run : box27686_13_gram28_left.bind (run row27686Orientation.signs 2 0x705275a1) = box27686_13_gram29_run0 :=
  box27686_13_gram29_run0_eq

def box27686_13_gram29 : Tree 12 := .close 2 0x705275a1
private theorem box27686_13_gram29_checked : box27686_13_gram29.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram29_run (by decide +kernel)

private def box27686_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram28_right.bind (run row27686Orientation.signs 32 0x10a5a094a983907398a1a471a34173417031403150219870974021a771a4a97487a380a3a983a083917390738091a4714371a251a3417341a0419831703121a771a49173a471a2519740))).map Grid.toRows)
private def box27686_13_gram30_run0 : Option (Grid 12) := box27686_13_gram30_run0Rows.map Grid.ofRows
private theorem box27686_13_gram30_run0_eq : (box27686_13_gram28_right.bind (run row27686Orientation.signs 32 0x10a5a094a983907398a1a471a34173417031403150219870974021a771a4a97487a380a3a983a083917390738091a4714371a251a3417341a0419831703121a771a49173a471a2519740)) = box27686_13_gram30_run0 := by decide +kernel

private def box27686_13_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram30_run0.bind (run row27686Orientation.signs 5 0x10a5a094a983907398a1))).map Grid.toRows)
private def box27686_13_gram30_run32 : Option (Grid 12) := box27686_13_gram30_run32Rows.map Grid.ofRows
private theorem box27686_13_gram30_run32_eq : (box27686_13_gram30_run0.bind (run row27686Orientation.signs 5 0x10a5a094a983907398a1)) = box27686_13_gram30_run32 := by decide +kernel

private theorem box27686_13_gram30_run : box27686_13_gram28_right.bind (run row27686Orientation.signs 37 0x10a5a094a983907398a1a471a34173417031403150219870974021a771a4a97487a380a3a983a083917390738091a4714371a251a3417341a0419831703121a771a49173a471a2519740) = box27686_13_gram30_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x10a5a094a983907398a1a471a34173417031403150219870974021a771a4a97487a380a3a983a083917390738091a4714371a251a3417341a0419831703121a771a49173a471a2519740 box27686_13_gram30_run0_eq (box27686_13_gram30_run32_eq)

def box27686_13_gram30 : Tree 12 := .close 37 0x10a5a094a983907398a1a471a34173417031403150219870974021a771a4a97487a380a3a983a083917390738091a4714371a251a3417341a0419831703121a771a49173a471a2519740
private theorem box27686_13_gram30_checked : box27686_13_gram30.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram30_run (by decide +kernel)

def box27686_13_gram28 : Tree 12 := .split 42 0x21a771a470314031a4714371a2517341437021a771a4a1744391a471a2517341703121a771a491734391a471a251974021a771a4a1749173a471a251703121a771a4a174a471a25121a771a4a47171a4a174a451 1 10 (45148980330614) box27686_13_gram29 box27686_13_gram30
private theorem box27686_13_gram28_checked : box27686_13_gram28.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram27_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram28_run box27686_13_gram28_left_eq box27686_13_gram28_right_eq box27686_13_gram29_checked box27686_13_gram30_checked

private def box27686_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram27_right.bind (run row27686Orientation.signs 2 0xa974a471))).map Grid.toRows)
private def box27686_13_gram31_run0 : Option (Grid 12) := box27686_13_gram31_run0Rows.map Grid.ofRows
private theorem box27686_13_gram31_run0_eq : (box27686_13_gram27_right.bind (run row27686Orientation.signs 2 0xa974a471)) = box27686_13_gram31_run0 := by decide +kernel

private theorem box27686_13_gram31_run : box27686_13_gram27_right.bind (run row27686Orientation.signs 2 0xa974a471) = box27686_13_gram31_run0 :=
  box27686_13_gram31_run0_eq

private def box27686_13_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram31_run0 0 0 3 7 (-57183195583917) false).map Grid.toRows)
private def box27686_13_gram31_left : Option (Grid 12) := box27686_13_gram31_leftRows.map Grid.ofRows
private theorem box27686_13_gram31_left_eq : splitChild? row27686Orientation.signs box27686_13_gram31_run0 0 0 3 7 (-57183195583917) false = box27686_13_gram31_left := by decide +kernel

private def box27686_13_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram31_run0 0 0 3 7 (-57183195583917) true).map Grid.toRows)
private def box27686_13_gram31_right : Option (Grid 12) := box27686_13_gram31_rightRows.map Grid.ofRows
private theorem box27686_13_gram31_right_eq : splitChild? row27686Orientation.signs box27686_13_gram31_run0 0 0 3 7 (-57183195583917) true = box27686_13_gram31_right := by decide +kernel

private def box27686_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram31_left.bind (run row27686Orientation.signs 13 0x73a88793a3417341983191734391a47197407130917370317130))).map Grid.toRows)
private def box27686_13_gram32_run0 : Option (Grid 12) := box27686_13_gram32_run0Rows.map Grid.ofRows
private theorem box27686_13_gram32_run0_eq : (box27686_13_gram31_left.bind (run row27686Orientation.signs 13 0x73a88793a3417341983191734391a47197407130917370317130)) = box27686_13_gram32_run0 := by decide +kernel

private theorem box27686_13_gram32_run : box27686_13_gram31_left.bind (run row27686Orientation.signs 13 0x73a88793a3417341983191734391a47197407130917370317130) = box27686_13_gram32_run0 :=
  box27686_13_gram32_run0_eq

def box27686_13_gram32 : Tree 12 := .close 13 0x73a88793a3417341983191734391a47197407130917370317130
private theorem box27686_13_gram32_checked : box27686_13_gram32.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram31_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram32_run (by decide +kernel)

private def box27686_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram31_right.bind (run row27686Orientation.signs 19 0x8793983191738091974091739073403197409140713090734371703140314370713070317130))).map Grid.toRows)
private def box27686_13_gram33_run0 : Option (Grid 12) := box27686_13_gram33_run0Rows.map Grid.ofRows
private theorem box27686_13_gram33_run0_eq : (box27686_13_gram31_right.bind (run row27686Orientation.signs 19 0x8793983191738091974091739073403197409140713090734371703140314370713070317130)) = box27686_13_gram33_run0 := by decide +kernel

private theorem box27686_13_gram33_run : box27686_13_gram31_right.bind (run row27686Orientation.signs 19 0x8793983191738091974091739073403197409140713090734371703140314370713070317130) = box27686_13_gram33_run0 :=
  box27686_13_gram33_run0_eq

private def box27686_13_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram33_run0 0 0 1 10 (90268420643304) false).map Grid.toRows)
private def box27686_13_gram33_left : Option (Grid 12) := box27686_13_gram33_leftRows.map Grid.ofRows
private theorem box27686_13_gram33_left_eq : splitChild? row27686Orientation.signs box27686_13_gram33_run0 0 0 1 10 (90268420643304) false = box27686_13_gram33_left := by decide +kernel

private def box27686_13_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram33_run0 0 0 1 10 (90268420643304) true).map Grid.toRows)
private def box27686_13_gram33_right : Option (Grid 12) := box27686_13_gram33_rightRows.map Grid.ofRows
private theorem box27686_13_gram33_right_eq : splitChild? row27686Orientation.signs box27686_13_gram33_run0 0 0 1 10 (90268420643304) true = box27686_13_gram33_right := by decide +kernel

private def box27686_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram33_left.bind (run row27686Orientation.signs 13 0xa097a98390737031a970987073a887a380a3a083a341a041a471))).map Grid.toRows)
private def box27686_13_gram34_run0 : Option (Grid 12) := box27686_13_gram34_run0Rows.map Grid.ofRows
private theorem box27686_13_gram34_run0_eq : (box27686_13_gram33_left.bind (run row27686Orientation.signs 13 0xa097a98390737031a970987073a887a380a3a083a341a041a471)) = box27686_13_gram34_run0 := by decide +kernel

private theorem box27686_13_gram34_run : box27686_13_gram33_left.bind (run row27686Orientation.signs 13 0xa097a98390737031a970987073a887a380a3a083a341a041a471) = box27686_13_gram34_run0 :=
  box27686_13_gram34_run0_eq

def box27686_13_gram34 : Tree 12 := .close 13 0xa097a98390737031a970987073a887a380a3a083a341a041a471
private theorem box27686_13_gram34_checked : box27686_13_gram34.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram33_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram34_run (by decide +kernel)

private def box27686_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram33_right.bind (run row27686Orientation.signs 8 0x73a88793987087a380a3a341a041a471))).map Grid.toRows)
private def box27686_13_gram35_run0 : Option (Grid 12) := box27686_13_gram35_run0Rows.map Grid.ofRows
private theorem box27686_13_gram35_run0_eq : (box27686_13_gram33_right.bind (run row27686Orientation.signs 8 0x73a88793987087a380a3a341a041a471)) = box27686_13_gram35_run0 := by decide +kernel

private theorem box27686_13_gram35_run : box27686_13_gram33_right.bind (run row27686Orientation.signs 8 0x73a88793987087a380a3a341a041a471) = box27686_13_gram35_run0 :=
  box27686_13_gram35_run0_eq

def box27686_13_gram35 : Tree 12 := .close 8 0x73a88793987087a380a3a341a041a471
private theorem box27686_13_gram35_checked : box27686_13_gram35.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram33_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram35_run (by decide +kernel)

def box27686_13_gram33 : Tree 12 := .split 19 0x8793983191738091974091739073403197409140713090734371703140314370713070317130 1 10 (90268420643304) box27686_13_gram34 box27686_13_gram35
private theorem box27686_13_gram33_checked : box27686_13_gram33.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram31_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram33_run box27686_13_gram33_left_eq box27686_13_gram33_right_eq box27686_13_gram34_checked box27686_13_gram35_checked

def box27686_13_gram31 : Tree 12 := .split 2 0xa974a471 3 7 (-57183195583917) box27686_13_gram32 box27686_13_gram33
private theorem box27686_13_gram31_checked : box27686_13_gram31.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram27_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram31_run box27686_13_gram31_left_eq box27686_13_gram31_right_eq box27686_13_gram32_checked box27686_13_gram33_checked

def box27686_13_gram27 : Tree 12 := .split 7 0x4351974091745471974175417031 1 10 (67047317874557) box27686_13_gram28 box27686_13_gram31
private theorem box27686_13_gram27_checked : box27686_13_gram27.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram26_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram27_run box27686_13_gram27_left_eq box27686_13_gram27_right_eq box27686_13_gram28_checked box27686_13_gram31_checked

private theorem box27686_13_gram36_run : box27686_13_gram26_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram26_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram26_right

private def box27686_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram26_right 0 0 1 10 (67047317874557) false).map Grid.toRows)
private def box27686_13_gram36_left : Option (Grid 12) := box27686_13_gram36_leftRows.map Grid.ofRows
private theorem box27686_13_gram36_left_eq : splitChild? row27686Orientation.signs box27686_13_gram26_right 0 0 1 10 (67047317874557) false = box27686_13_gram36_left := by decide +kernel

private def box27686_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram26_right 0 0 1 10 (67047317874557) true).map Grid.toRows)
private def box27686_13_gram36_right : Option (Grid 12) := box27686_13_gram36_rightRows.map Grid.ofRows
private theorem box27686_13_gram36_right_eq : splitChild? row27686Orientation.signs box27686_13_gram26_right 0 0 1 10 (67047317874557) true = box27686_13_gram36_right := by decide +kernel

private theorem box27686_13_gram37_run : box27686_13_gram36_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram36_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram36_left

private def box27686_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram36_left 0 0 3 7 (-57183195583917) false).map Grid.toRows)
private def box27686_13_gram37_left : Option (Grid 12) := box27686_13_gram37_leftRows.map Grid.ofRows
private theorem box27686_13_gram37_left_eq : splitChild? row27686Orientation.signs box27686_13_gram36_left 0 0 3 7 (-57183195583917) false = box27686_13_gram37_left := by decide +kernel

private def box27686_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram36_left 0 0 3 7 (-57183195583917) true).map Grid.toRows)
private def box27686_13_gram37_right : Option (Grid 12) := box27686_13_gram37_rightRows.map Grid.ofRows
private theorem box27686_13_gram37_right_eq : splitChild? row27686Orientation.signs box27686_13_gram36_left 0 0 3 7 (-57183195583917) true = box27686_13_gram37_right := by decide +kernel

private def box27686_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram37_left.bind (run row27686Orientation.signs 12 0x417371434391734191734391974091739741917497317031))).map Grid.toRows)
private def box27686_13_gram38_run0 : Option (Grid 12) := box27686_13_gram38_run0Rows.map Grid.ofRows
private theorem box27686_13_gram38_run0_eq : (box27686_13_gram37_left.bind (run row27686Orientation.signs 12 0x417371434391734191734391974091739741917497317031)) = box27686_13_gram38_run0 := by decide +kernel

private theorem box27686_13_gram38_run : box27686_13_gram37_left.bind (run row27686Orientation.signs 12 0x417371434391734191734391974091739741917497317031) = box27686_13_gram38_run0 :=
  box27686_13_gram38_run0_eq

def box27686_13_gram38 : Tree 12 := .close 12 0x417371434391734191734391974091739741917497317031
private theorem box27686_13_gram38_checked : box27686_13_gram38.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram37_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram38_run (by decide +kernel)

private theorem box27686_13_gram39_run : box27686_13_gram37_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram37_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram37_right

private def box27686_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram37_right 0 0 1 7 (-136710626180801) false).map Grid.toRows)
private def box27686_13_gram39_left : Option (Grid 12) := box27686_13_gram39_leftRows.map Grid.ofRows
private theorem box27686_13_gram39_left_eq : splitChild? row27686Orientation.signs box27686_13_gram37_right 0 0 1 7 (-136710626180801) false = box27686_13_gram39_left := by decide +kernel

private def box27686_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram37_right 0 0 1 7 (-136710626180801) true).map Grid.toRows)
private def box27686_13_gram39_right : Option (Grid 12) := box27686_13_gram39_rightRows.map Grid.ofRows
private theorem box27686_13_gram39_right_eq : splitChild? row27686Orientation.signs box27686_13_gram37_right 0 0 1 7 (-136710626180801) true = box27686_13_gram39_right := by decide +kernel

private def box27686_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram39_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031))).map Grid.toRows)
private def box27686_13_gram40_run0 : Option (Grid 12) := box27686_13_gram40_run0Rows.map Grid.ofRows
private theorem box27686_13_gram40_run0_eq : (box27686_13_gram39_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031)) = box27686_13_gram40_run0 := by decide +kernel

private theorem box27686_13_gram40_run : box27686_13_gram39_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031) = box27686_13_gram40_run0 :=
  box27686_13_gram40_run0_eq

def box27686_13_gram40 : Tree 12 := .close 8 0x73a88793983191739740a37197417031
private theorem box27686_13_gram40_checked : box27686_13_gram40.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram40_run (by decide +kernel)

private def box27686_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram39_right.bind (run row27686Orientation.signs 6 0x41737143437143a7a471a371))).map Grid.toRows)
private def box27686_13_gram41_run0 : Option (Grid 12) := box27686_13_gram41_run0Rows.map Grid.ofRows
private theorem box27686_13_gram41_run0_eq : (box27686_13_gram39_right.bind (run row27686Orientation.signs 6 0x41737143437143a7a471a371)) = box27686_13_gram41_run0 := by decide +kernel

private theorem box27686_13_gram41_run : box27686_13_gram39_right.bind (run row27686Orientation.signs 6 0x41737143437143a7a471a371) = box27686_13_gram41_run0 :=
  box27686_13_gram41_run0_eq

def box27686_13_gram41 : Tree 12 := .close 6 0x41737143437143a7a471a371
private theorem box27686_13_gram41_checked : box27686_13_gram41.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram41_run (by decide +kernel)

def box27686_13_gram39 : Tree 12 := .split 0 0x0 1 7 (-136710626180801) box27686_13_gram40 box27686_13_gram41
private theorem box27686_13_gram39_checked : box27686_13_gram39.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram39_run box27686_13_gram39_left_eq box27686_13_gram39_right_eq box27686_13_gram40_checked box27686_13_gram41_checked

def box27686_13_gram37 : Tree 12 := .split 0 0x0 3 7 (-57183195583917) box27686_13_gram38 box27686_13_gram39
private theorem box27686_13_gram37_checked : box27686_13_gram37.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram37_run box27686_13_gram37_left_eq box27686_13_gram37_right_eq box27686_13_gram38_checked box27686_13_gram39_checked

private theorem box27686_13_gram42_run : box27686_13_gram36_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram36_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram36_right

private def box27686_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram36_right 0 0 3 7 (-57183195583917) false).map Grid.toRows)
private def box27686_13_gram42_left : Option (Grid 12) := box27686_13_gram42_leftRows.map Grid.ofRows
private theorem box27686_13_gram42_left_eq : splitChild? row27686Orientation.signs box27686_13_gram36_right 0 0 3 7 (-57183195583917) false = box27686_13_gram42_left := by decide +kernel

private def box27686_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram36_right 0 0 3 7 (-57183195583917) true).map Grid.toRows)
private def box27686_13_gram42_right : Option (Grid 12) := box27686_13_gram42_rightRows.map Grid.ofRows
private theorem box27686_13_gram42_right_eq : splitChild? row27686Orientation.signs box27686_13_gram36_right 0 0 3 7 (-57183195583917) true = box27686_13_gram42_right := by decide +kernel

private def box27686_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram42_left.bind (run row27686Orientation.signs 12 0x417371434391734191734391974091739741917497317031))).map Grid.toRows)
private def box27686_13_gram43_run0 : Option (Grid 12) := box27686_13_gram43_run0Rows.map Grid.ofRows
private theorem box27686_13_gram43_run0_eq : (box27686_13_gram42_left.bind (run row27686Orientation.signs 12 0x417371434391734191734391974091739741917497317031)) = box27686_13_gram43_run0 := by decide +kernel

private theorem box27686_13_gram43_run : box27686_13_gram42_left.bind (run row27686Orientation.signs 12 0x417371434391734191734391974091739741917497317031) = box27686_13_gram43_run0 :=
  box27686_13_gram43_run0_eq

def box27686_13_gram43 : Tree 12 := .close 12 0x417371434391734191734391974091739741917497317031
private theorem box27686_13_gram43_checked : box27686_13_gram43.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram43_run (by decide +kernel)

private theorem box27686_13_gram44_run : box27686_13_gram42_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram42_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram42_right

private def box27686_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram42_right 0 0 1 7 (-136710626180801) false).map Grid.toRows)
private def box27686_13_gram44_left : Option (Grid 12) := box27686_13_gram44_leftRows.map Grid.ofRows
private theorem box27686_13_gram44_left_eq : splitChild? row27686Orientation.signs box27686_13_gram42_right 0 0 1 7 (-136710626180801) false = box27686_13_gram44_left := by decide +kernel

private def box27686_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram42_right 0 0 1 7 (-136710626180801) true).map Grid.toRows)
private def box27686_13_gram44_right : Option (Grid 12) := box27686_13_gram44_rightRows.map Grid.ofRows
private theorem box27686_13_gram44_right_eq : splitChild? row27686Orientation.signs box27686_13_gram42_right 0 0 1 7 (-136710626180801) true = box27686_13_gram44_right := by decide +kernel

private def box27686_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram44_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031))).map Grid.toRows)
private def box27686_13_gram45_run0 : Option (Grid 12) := box27686_13_gram45_run0Rows.map Grid.ofRows
private theorem box27686_13_gram45_run0_eq : (box27686_13_gram44_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031)) = box27686_13_gram45_run0 := by decide +kernel

private theorem box27686_13_gram45_run : box27686_13_gram44_left.bind (run row27686Orientation.signs 8 0x73a88793983191739740a37197417031) = box27686_13_gram45_run0 :=
  box27686_13_gram45_run0_eq

def box27686_13_gram45 : Tree 12 := .close 8 0x73a88793983191739740a37197417031
private theorem box27686_13_gram45_checked : box27686_13_gram45.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram45_run (by decide +kernel)

private def box27686_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram44_right.bind (run row27686Orientation.signs 7 0x417371434371437575a154a1a471))).map Grid.toRows)
private def box27686_13_gram46_run0 : Option (Grid 12) := box27686_13_gram46_run0Rows.map Grid.ofRows
private theorem box27686_13_gram46_run0_eq : (box27686_13_gram44_right.bind (run row27686Orientation.signs 7 0x417371434371437575a154a1a471)) = box27686_13_gram46_run0 := by decide +kernel

private theorem box27686_13_gram46_run : box27686_13_gram44_right.bind (run row27686Orientation.signs 7 0x417371434371437575a154a1a471) = box27686_13_gram46_run0 :=
  box27686_13_gram46_run0_eq

def box27686_13_gram46 : Tree 12 := .close 7 0x417371434371437575a154a1a471
private theorem box27686_13_gram46_checked : box27686_13_gram46.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram46_run (by decide +kernel)

def box27686_13_gram44 : Tree 12 := .split 0 0x0 1 7 (-136710626180801) box27686_13_gram45 box27686_13_gram46
private theorem box27686_13_gram44_checked : box27686_13_gram44.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram42_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram44_run box27686_13_gram44_left_eq box27686_13_gram44_right_eq box27686_13_gram45_checked box27686_13_gram46_checked

def box27686_13_gram42 : Tree 12 := .split 0 0x0 3 7 (-57183195583917) box27686_13_gram43 box27686_13_gram44
private theorem box27686_13_gram42_checked : box27686_13_gram42.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram36_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram42_run box27686_13_gram42_left_eq box27686_13_gram42_right_eq box27686_13_gram43_checked box27686_13_gram44_checked

def box27686_13_gram36 : Tree 12 := .split 0 0x0 1 10 (67047317874557) box27686_13_gram37 box27686_13_gram42
private theorem box27686_13_gram36_checked : box27686_13_gram36.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram26_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram36_run box27686_13_gram36_left_eq box27686_13_gram36_right_eq box27686_13_gram37_checked box27686_13_gram42_checked

def box27686_13_gram26 : Tree 12 := .split 0 0x0 1 7 (-159931728949548) box27686_13_gram27 box27686_13_gram36
private theorem box27686_13_gram26_checked : box27686_13_gram26.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram26_run box27686_13_gram26_left_eq box27686_13_gram26_right_eq box27686_13_gram27_checked box27686_13_gram36_checked

private theorem box27686_13_gram47_run : box27686_13_gram25_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram25_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram25_right

private def box27686_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram25_right 0 0 1 7 (-159931728949548) false).map Grid.toRows)
private def box27686_13_gram47_left : Option (Grid 12) := box27686_13_gram47_leftRows.map Grid.ofRows
private theorem box27686_13_gram47_left_eq : splitChild? row27686Orientation.signs box27686_13_gram25_right 0 0 1 7 (-159931728949548) false = box27686_13_gram47_left := by decide +kernel

private def box27686_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram25_right 0 0 1 7 (-159931728949548) true).map Grid.toRows)
private def box27686_13_gram47_right : Option (Grid 12) := box27686_13_gram47_rightRows.map Grid.ofRows
private theorem box27686_13_gram47_right_eq : splitChild? row27686Orientation.signs box27686_13_gram25_right 0 0 1 7 (-159931728949548) true = box27686_13_gram47_right := by decide +kernel

private def box27686_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram47_left.bind (run row27686Orientation.signs 19 0x974071302130321021303210a1749174a4719541703171302130321021a75471327170417531))).map Grid.toRows)
private def box27686_13_gram48_run0 : Option (Grid 12) := box27686_13_gram48_run0Rows.map Grid.ofRows
private theorem box27686_13_gram48_run0_eq : (box27686_13_gram47_left.bind (run row27686Orientation.signs 19 0x974071302130321021303210a1749174a4719541703171302130321021a75471327170417531)) = box27686_13_gram48_run0 := by decide +kernel

private theorem box27686_13_gram48_run : box27686_13_gram47_left.bind (run row27686Orientation.signs 19 0x974071302130321021303210a1749174a4719541703171302130321021a75471327170417531) = box27686_13_gram48_run0 :=
  box27686_13_gram48_run0_eq

private def box27686_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram48_run0 0 0 1 10 (67358659608480) false).map Grid.toRows)
private def box27686_13_gram48_left : Option (Grid 12) := box27686_13_gram48_leftRows.map Grid.ofRows
private theorem box27686_13_gram48_left_eq : splitChild? row27686Orientation.signs box27686_13_gram48_run0 0 0 1 10 (67358659608480) false = box27686_13_gram48_left := by decide +kernel

private def box27686_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram48_run0 0 0 1 10 (67358659608480) true).map Grid.toRows)
private def box27686_13_gram48_right : Option (Grid 12) := box27686_13_gram48_rightRows.map Grid.ofRows
private theorem box27686_13_gram48_right_eq : splitChild? row27686Orientation.signs box27686_13_gram48_run0 0 0 1 10 (67358659608480) true = box27686_13_gram48_right := by decide +kernel

private def box27686_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram48_left.bind (run row27686Orientation.signs 32 0x73a882a721a787939853a152a271a2518521a3217321532170219740321082a752a721a771a49573907375636352a15275a1a471a271a25173215321702197406320321052a721a771a49073a152605275a1a471a271a2517321702150219740321052a721a771a4a15275a1a471a271a25152a721a771a4a15275a1a471a271a25152a721a771a49073a15275a1a471a271a251703152a721a771a4a152a471a271a25152a721a771a4a15275a1a471a271a25152a721a771a4a174a471a271a25121a771a4a174a471a25121a771a4a17475a1a471a25121a771a4a174a471a251))).map Grid.toRows)
private def box27686_13_gram49_run0 : Option (Grid 12) := box27686_13_gram49_run0Rows.map Grid.ofRows
private theorem box27686_13_gram49_run0_eq : (box27686_13_gram48_left.bind (run row27686Orientation.signs 32 0x73a882a721a787939853a152a271a2518521a3217321532170219740321082a752a721a771a49573907375636352a15275a1a471a271a25173215321702197406320321052a721a771a49073a152605275a1a471a271a2517321702150219740321052a721a771a4a15275a1a471a271a25152a721a771a4a15275a1a471a271a25152a721a771a49073a15275a1a471a271a251703152a721a771a4a152a471a271a25152a721a771a4a15275a1a471a271a25152a721a771a4a174a471a271a25121a771a4a174a471a25121a771a4a17475a1a471a25121a771a4a174a471a251)) = box27686_13_gram49_run0 := by decide +kernel

private def box27686_13_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram49_run0.bind (run row27686Orientation.signs 32 0x73a882a721a787939853a152a271a2518521a3217321532170219740321082a752a721a771a49573907375636352a15275a1a471a271a25173215321702197406320321052a721a771a49073a152605275a1a471a271a2517321702150219740321052a721a771a4a15275a1a471a271a25152a721a771a4a15275a1a471a271a25152a721a771a49073a15275a1a471a271a251703152a721a771a4a152a471a271))).map Grid.toRows)
private def box27686_13_gram49_run32 : Option (Grid 12) := box27686_13_gram49_run32Rows.map Grid.ofRows
private theorem box27686_13_gram49_run32_eq : (box27686_13_gram49_run0.bind (run row27686Orientation.signs 32 0x73a882a721a787939853a152a271a2518521a3217321532170219740321082a752a721a771a49573907375636352a15275a1a471a271a25173215321702197406320321052a721a771a49073a152605275a1a471a271a2517321702150219740321052a721a771a4a15275a1a471a271a25152a721a771a4a15275a1a471a271a25152a721a771a49073a15275a1a471a271a251703152a721a771a4a152a471a271)) = box27686_13_gram49_run32 := by decide +kernel

private def box27686_13_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram49_run32.bind (run row27686Orientation.signs 32 0x73a882a721a787939853a152a271a2518521a3217321532170219740321082a752a721a771a49573907375636352a15275a1a471a271a25173215321702197406320321052a721a771a49073a152605275a1a471a271a25173217021502197403210))).map Grid.toRows)
private def box27686_13_gram49_run64 : Option (Grid 12) := box27686_13_gram49_run64Rows.map Grid.ofRows
private theorem box27686_13_gram49_run64_eq : (box27686_13_gram49_run32.bind (run row27686Orientation.signs 32 0x73a882a721a787939853a152a271a2518521a3217321532170219740321082a752a721a771a49573907375636352a15275a1a471a271a25173215321702197406320321052a721a771a49073a152605275a1a471a271a25173217021502197403210)) = box27686_13_gram49_run64 := by decide +kernel

private def box27686_13_gram49_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram49_run64.bind (run row27686Orientation.signs 17 0x73a882a721a787939853a152a271a2518521a3217321532170219740321082a752a7))).map Grid.toRows)
private def box27686_13_gram49_run96 : Option (Grid 12) := box27686_13_gram49_run96Rows.map Grid.ofRows
private theorem box27686_13_gram49_run96_eq : (box27686_13_gram49_run64.bind (run row27686Orientation.signs 17 0x73a882a721a787939853a152a271a2518521a3217321532170219740321082a752a7)) = box27686_13_gram49_run96 := by decide +kernel

private theorem box27686_13_gram49_run : box27686_13_gram48_left.bind (run row27686Orientation.signs 113 0x73a882a721a787939853a152a271a2518521a3217321532170219740321082a752a721a771a49573907375636352a15275a1a471a271a25173215321702197406320321052a721a771a49073a152605275a1a471a271a2517321702150219740321052a721a771a4a15275a1a471a271a25152a721a771a4a15275a1a471a271a25152a721a771a49073a15275a1a471a271a251703152a721a771a4a152a471a271a25152a721a771a4a15275a1a471a271a25152a721a771a4a174a471a271a25121a771a4a174a471a25121a771a4a17475a1a471a25121a771a4a174a471a251) = box27686_13_gram49_run96 :=
  run_from_eq row27686Orientation.signs 32 81 0x73a882a721a787939853a152a271a2518521a3217321532170219740321082a752a721a771a49573907375636352a15275a1a471a271a25173215321702197406320321052a721a771a49073a152605275a1a471a271a2517321702150219740321052a721a771a4a15275a1a471a271a25152a721a771a4a15275a1a471a271a25152a721a771a49073a15275a1a471a271a251703152a721a771a4a152a471a271a25152a721a771a4a15275a1a471a271a25152a721a771a4a174a471a271a25121a771a4a174a471a25121a771a4a17475a1a471a25121a771a4a174a471a251 box27686_13_gram49_run0_eq (run_from_eq row27686Orientation.signs 32 49 0x73a882a721a787939853a152a271a2518521a3217321532170219740321082a752a721a771a49573907375636352a15275a1a471a271a25173215321702197406320321052a721a771a49073a152605275a1a471a271a2517321702150219740321052a721a771a4a15275a1a471a271a25152a721a771a4a15275a1a471a271a25152a721a771a49073a15275a1a471a271a251703152a721a771a4a152a471a271 box27686_13_gram49_run32_eq (run_from_eq row27686Orientation.signs 32 17 0x73a882a721a787939853a152a271a2518521a3217321532170219740321082a752a721a771a49573907375636352a15275a1a471a271a25173215321702197406320321052a721a771a49073a152605275a1a471a271a25173217021502197403210 box27686_13_gram49_run64_eq (box27686_13_gram49_run96_eq)))

private def box27686_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram49_run96 0 0 1 7 (-175461516852690) false).map Grid.toRows)
private def box27686_13_gram49_left : Option (Grid 12) := box27686_13_gram49_leftRows.map Grid.ofRows
private theorem box27686_13_gram49_left_eq : splitChild? row27686Orientation.signs box27686_13_gram49_run96 0 0 1 7 (-175461516852690) false = box27686_13_gram49_left := by decide +kernel

private def box27686_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram49_run96 0 0 1 7 (-175461516852690) true).map Grid.toRows)
private def box27686_13_gram49_right : Option (Grid 12) := box27686_13_gram49_rightRows.map Grid.ofRows
private theorem box27686_13_gram49_right_eq : splitChild? row27686Orientation.signs box27686_13_gram49_run96 0 0 1 7 (-175461516852690) true = box27686_13_gram49_right := by decide +kernel

private def box27686_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram49_left.bind (run row27686Orientation.signs 1 0x7310))).map Grid.toRows)
private def box27686_13_gram50_run0 : Option (Grid 12) := box27686_13_gram50_run0Rows.map Grid.ofRows
private theorem box27686_13_gram50_run0_eq : (box27686_13_gram49_left.bind (run row27686Orientation.signs 1 0x7310)) = box27686_13_gram50_run0 := by decide +kernel

private theorem box27686_13_gram50_run : box27686_13_gram49_left.bind (run row27686Orientation.signs 1 0x7310) = box27686_13_gram50_run0 :=
  box27686_13_gram50_run0_eq

def box27686_13_gram50 : Tree 12 := .close 1 0x7310
private theorem box27686_13_gram50_checked : box27686_13_gram50.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram49_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram50_run (by decide +kernel)

private def box27686_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram49_right.bind (run row27686Orientation.signs 7 0xa182813282a1a2713271a2513210))).map Grid.toRows)
private def box27686_13_gram51_run0 : Option (Grid 12) := box27686_13_gram51_run0Rows.map Grid.ofRows
private theorem box27686_13_gram51_run0_eq : (box27686_13_gram49_right.bind (run row27686Orientation.signs 7 0xa182813282a1a2713271a2513210)) = box27686_13_gram51_run0 := by decide +kernel

private theorem box27686_13_gram51_run : box27686_13_gram49_right.bind (run row27686Orientation.signs 7 0xa182813282a1a2713271a2513210) = box27686_13_gram51_run0 :=
  box27686_13_gram51_run0_eq

def box27686_13_gram51 : Tree 12 := .close 7 0xa182813282a1a2713271a2513210
private theorem box27686_13_gram51_checked : box27686_13_gram51.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram49_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram51_run (by decide +kernel)

def box27686_13_gram49 : Tree 12 := .split 113 0x73a882a721a787939853a152a271a2518521a3217321532170219740321082a752a721a771a49573907375636352a15275a1a471a271a25173215321702197406320321052a721a771a49073a152605275a1a471a271a2517321702150219740321052a721a771a4a15275a1a471a271a25152a721a771a4a15275a1a471a271a25152a721a771a49073a15275a1a471a271a251703152a721a771a4a152a471a271a25152a721a771a4a15275a1a471a271a25152a721a771a4a174a471a271a25121a771a4a174a471a25121a771a4a17475a1a471a25121a771a4a174a471a251 1 7 (-175461516852690) box27686_13_gram50 box27686_13_gram51
private theorem box27686_13_gram49_checked : box27686_13_gram49.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram48_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram49_run box27686_13_gram49_left_eq box27686_13_gram49_right_eq box27686_13_gram50_checked box27686_13_gram51_checked

private def box27686_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram48_right.bind (run row27686Orientation.signs 1 0xa974))).map Grid.toRows)
private def box27686_13_gram52_run0 : Option (Grid 12) := box27686_13_gram52_run0Rows.map Grid.ofRows
private theorem box27686_13_gram52_run0_eq : (box27686_13_gram48_right.bind (run row27686Orientation.signs 1 0xa974)) = box27686_13_gram52_run0 := by decide +kernel

private theorem box27686_13_gram52_run : box27686_13_gram48_right.bind (run row27686Orientation.signs 1 0xa974) = box27686_13_gram52_run0 :=
  box27686_13_gram52_run0_eq

private def box27686_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram52_run0 0 0 3 7 (-9263717389197) false).map Grid.toRows)
private def box27686_13_gram52_left : Option (Grid 12) := box27686_13_gram52_leftRows.map Grid.ofRows
private theorem box27686_13_gram52_left_eq : splitChild? row27686Orientation.signs box27686_13_gram52_run0 0 0 3 7 (-9263717389197) false = box27686_13_gram52_left := by decide +kernel

private def box27686_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram52_run0 0 0 3 7 (-9263717389197) true).map Grid.toRows)
private def box27686_13_gram52_right : Option (Grid 12) := box27686_13_gram52_rightRows.map Grid.ofRows
private theorem box27686_13_gram52_right_eq : splitChild? row27686Orientation.signs box27686_13_gram52_run0 0 0 3 7 (-9263717389197) true = box27686_13_gram52_right := by decide +kernel

private def box27686_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram52_left.bind (run row27686Orientation.signs 8 0x9073a041a47170319740713090737031))).map Grid.toRows)
private def box27686_13_gram53_run0 : Option (Grid 12) := box27686_13_gram53_run0Rows.map Grid.ofRows
private theorem box27686_13_gram53_run0_eq : (box27686_13_gram52_left.bind (run row27686Orientation.signs 8 0x9073a041a47170319740713090737031)) = box27686_13_gram53_run0 := by decide +kernel

private theorem box27686_13_gram53_run : box27686_13_gram52_left.bind (run row27686Orientation.signs 8 0x9073a041a47170319740713090737031) = box27686_13_gram53_run0 :=
  box27686_13_gram53_run0_eq

private def box27686_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram53_run0 0 0 1 10 (90424091510266) false).map Grid.toRows)
private def box27686_13_gram53_left : Option (Grid 12) := box27686_13_gram53_leftRows.map Grid.ofRows
private theorem box27686_13_gram53_left_eq : splitChild? row27686Orientation.signs box27686_13_gram53_run0 0 0 1 10 (90424091510266) false = box27686_13_gram53_left := by decide +kernel

private def box27686_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram53_run0 0 0 1 10 (90424091510266) true).map Grid.toRows)
private def box27686_13_gram53_right : Option (Grid 12) := box27686_13_gram53_rightRows.map Grid.ofRows
private theorem box27686_13_gram53_right_eq : splitChild? row27686Orientation.signs box27686_13_gram53_run0 0 0 1 10 (90424091510266) true = box27686_13_gram53_right := by decide +kernel

private def box27686_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram53_left.bind (run row27686Orientation.signs 11 0xa097a983a341a041a970987087a3a471a071a3414370))).map Grid.toRows)
private def box27686_13_gram54_run0 : Option (Grid 12) := box27686_13_gram54_run0Rows.map Grid.ofRows
private theorem box27686_13_gram54_run0_eq : (box27686_13_gram53_left.bind (run row27686Orientation.signs 11 0xa097a983a341a041a970987087a3a471a071a3414370)) = box27686_13_gram54_run0 := by decide +kernel

private theorem box27686_13_gram54_run : box27686_13_gram53_left.bind (run row27686Orientation.signs 11 0xa097a983a341a041a970987087a3a471a071a3414370) = box27686_13_gram54_run0 :=
  box27686_13_gram54_run0_eq

def box27686_13_gram54 : Tree 12 := .close 11 0xa097a983a341a041a970987087a3a471a071a3414370
private theorem box27686_13_gram54_checked : box27686_13_gram54.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram53_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram54_run (by decide +kernel)

private def box27686_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram53_right.bind (run row27686Orientation.signs 21 0xa097a094a983a341a490a970987080a3a983a051a0415041987087a380a354a1a471a341a04140314370))).map Grid.toRows)
private def box27686_13_gram55_run0 : Option (Grid 12) := box27686_13_gram55_run0Rows.map Grid.ofRows
private theorem box27686_13_gram55_run0_eq : (box27686_13_gram53_right.bind (run row27686Orientation.signs 21 0xa097a094a983a341a490a970987080a3a983a051a0415041987087a380a354a1a471a341a04140314370)) = box27686_13_gram55_run0 := by decide +kernel

private theorem box27686_13_gram55_run : box27686_13_gram53_right.bind (run row27686Orientation.signs 21 0xa097a094a983a341a490a970987080a3a983a051a0415041987087a380a354a1a471a341a04140314370) = box27686_13_gram55_run0 :=
  box27686_13_gram55_run0_eq

def box27686_13_gram55 : Tree 12 := .close 21 0xa097a094a983a341a490a970987080a3a983a051a0415041987087a380a354a1a471a341a04140314370
private theorem box27686_13_gram55_checked : box27686_13_gram55.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram53_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram55_run (by decide +kernel)

def box27686_13_gram53 : Tree 12 := .split 8 0x9073a041a47170319740713090737031 1 10 (90424091510266) box27686_13_gram54 box27686_13_gram55
private theorem box27686_13_gram53_checked : box27686_13_gram53.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram52_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram53_run box27686_13_gram53_left_eq box27686_13_gram53_right_eq box27686_13_gram54_checked box27686_13_gram55_checked

private def box27686_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram52_right.bind (run row27686Orientation.signs 32 0xa983a372a271a3419821a9704370974071302130321082a79174927390734371a071a0519231703150314031732153215021974071302130321092739173217343713271703143707130))).map Grid.toRows)
private def box27686_13_gram56_run0 : Option (Grid 12) := box27686_13_gram56_run0Rows.map Grid.ofRows
private theorem box27686_13_gram56_run0_eq : (box27686_13_gram52_right.bind (run row27686Orientation.signs 32 0xa983a372a271a3419821a9704370974071302130321082a79174927390734371a071a0519231703150314031732153215021974071302130321092739173217343713271703143707130)) = box27686_13_gram56_run0 := by decide +kernel

private def box27686_13_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram56_run0.bind (run row27686Orientation.signs 5 0xa983a372a271a3419821))).map Grid.toRows)
private def box27686_13_gram56_run32 : Option (Grid 12) := box27686_13_gram56_run32Rows.map Grid.ofRows
private theorem box27686_13_gram56_run32_eq : (box27686_13_gram56_run0.bind (run row27686Orientation.signs 5 0xa983a372a271a3419821)) = box27686_13_gram56_run32 := by decide +kernel

private theorem box27686_13_gram56_run : box27686_13_gram52_right.bind (run row27686Orientation.signs 37 0xa983a372a271a3419821a9704370974071302130321082a79174927390734371a071a0519231703150314031732153215021974071302130321092739173217343713271703143707130) = box27686_13_gram56_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xa983a372a271a3419821a9704370974071302130321082a79174927390734371a071a0519231703150314031732153215021974071302130321092739173217343713271703143707130 box27686_13_gram56_run0_eq (box27686_13_gram56_run32_eq)

def box27686_13_gram56 : Tree 12 := .close 37 0xa983a372a271a3419821a9704370974071302130321082a79174927390734371a071a0519231703150314031732153215021974071302130321092739173217343713271703143707130
private theorem box27686_13_gram56_checked : box27686_13_gram56.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram52_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram56_run (by decide +kernel)

def box27686_13_gram52 : Tree 12 := .split 1 0xa974 3 7 (-9263717389197) box27686_13_gram53 box27686_13_gram56
private theorem box27686_13_gram52_checked : box27686_13_gram52.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram48_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram52_run box27686_13_gram52_left_eq box27686_13_gram52_right_eq box27686_13_gram53_checked box27686_13_gram56_checked

def box27686_13_gram48 : Tree 12 := .split 19 0x974071302130321021303210a1749174a4719541703171302130321021a75471327170417531 1 10 (67358659608480) box27686_13_gram49 box27686_13_gram52
private theorem box27686_13_gram48_checked : box27686_13_gram48.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram47_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram48_run box27686_13_gram48_left_eq box27686_13_gram48_right_eq box27686_13_gram49_checked box27686_13_gram52_checked

private theorem box27686_13_gram57_run : box27686_13_gram47_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram47_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram47_right

private def box27686_13_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram47_right 0 0 1 10 (67047317874557) false).map Grid.toRows)
private def box27686_13_gram57_left : Option (Grid 12) := box27686_13_gram57_leftRows.map Grid.ofRows
private theorem box27686_13_gram57_left_eq : splitChild? row27686Orientation.signs box27686_13_gram47_right 0 0 1 10 (67047317874557) false = box27686_13_gram57_left := by decide +kernel

private def box27686_13_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram47_right 0 0 1 10 (67047317874557) true).map Grid.toRows)
private def box27686_13_gram57_right : Option (Grid 12) := box27686_13_gram57_rightRows.map Grid.ofRows
private theorem box27686_13_gram57_right_eq : splitChild? row27686Orientation.signs box27686_13_gram47_right 0 0 1 10 (67047317874557) true = box27686_13_gram57_right := by decide +kernel

private theorem box27686_13_gram58_run : box27686_13_gram57_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram57_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram57_left

private def box27686_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram57_left 0 0 3 7 (-9263717389197) false).map Grid.toRows)
private def box27686_13_gram58_left : Option (Grid 12) := box27686_13_gram58_leftRows.map Grid.ofRows
private theorem box27686_13_gram58_left_eq : splitChild? row27686Orientation.signs box27686_13_gram57_left 0 0 3 7 (-9263717389197) false = box27686_13_gram58_left := by decide +kernel

private def box27686_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram57_left 0 0 3 7 (-9263717389197) true).map Grid.toRows)
private def box27686_13_gram58_right : Option (Grid 12) := box27686_13_gram58_rightRows.map Grid.ofRows
private theorem box27686_13_gram58_right_eq : splitChild? row27686Orientation.signs box27686_13_gram57_left 0 0 3 7 (-9263717389197) true = box27686_13_gram58_right := by decide +kernel

private theorem box27686_13_gram59_run : box27686_13_gram58_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram58_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram58_left

private def box27686_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram58_left 0 0 1 7 (-136710626180801) false).map Grid.toRows)
private def box27686_13_gram59_left : Option (Grid 12) := box27686_13_gram59_leftRows.map Grid.ofRows
private theorem box27686_13_gram59_left_eq : splitChild? row27686Orientation.signs box27686_13_gram58_left 0 0 1 7 (-136710626180801) false = box27686_13_gram59_left := by decide +kernel

private def box27686_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram58_left 0 0 1 7 (-136710626180801) true).map Grid.toRows)
private def box27686_13_gram59_right : Option (Grid 12) := box27686_13_gram59_rightRows.map Grid.ofRows
private theorem box27686_13_gram59_right_eq : splitChild? row27686Orientation.signs box27686_13_gram58_left 0 0 1 7 (-136710626180801) true = box27686_13_gram59_right := by decide +kernel

private def box27686_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram59_left.bind (run row27686Orientation.signs 23 0x73a8879398319740914073a887939173a3419831403197409140917390734371437097404351a471547197417031))).map Grid.toRows)
private def box27686_13_gram60_run0 : Option (Grid 12) := box27686_13_gram60_run0Rows.map Grid.ofRows
private theorem box27686_13_gram60_run0_eq : (box27686_13_gram59_left.bind (run row27686Orientation.signs 23 0x73a8879398319740914073a887939173a3419831403197409140917390734371437097404351a471547197417031)) = box27686_13_gram60_run0 := by decide +kernel

private theorem box27686_13_gram60_run : box27686_13_gram59_left.bind (run row27686Orientation.signs 23 0x73a8879398319740914073a887939173a3419831403197409140917390734371437097404351a471547197417031) = box27686_13_gram60_run0 :=
  box27686_13_gram60_run0_eq

def box27686_13_gram60 : Tree 12 := .close 23 0x73a8879398319740914073a887939173a3419831403197409140917390734371437097404351a471547197417031
private theorem box27686_13_gram60_checked : box27686_13_gram60.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram59_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram60_run (by decide +kernel)

private def box27686_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram59_right.bind (run row27686Orientation.signs 2 0xa4717031))).map Grid.toRows)
private def box27686_13_gram61_run0 : Option (Grid 12) := box27686_13_gram61_run0Rows.map Grid.ofRows
private theorem box27686_13_gram61_run0_eq : (box27686_13_gram59_right.bind (run row27686Orientation.signs 2 0xa4717031)) = box27686_13_gram61_run0 := by decide +kernel

private theorem box27686_13_gram61_run : box27686_13_gram59_right.bind (run row27686Orientation.signs 2 0xa4717031) = box27686_13_gram61_run0 :=
  box27686_13_gram61_run0_eq

private def box27686_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram61_run0 0 0 1 10 (43826215105809) false).map Grid.toRows)
private def box27686_13_gram61_left : Option (Grid 12) := box27686_13_gram61_leftRows.map Grid.ofRows
private theorem box27686_13_gram61_left_eq : splitChild? row27686Orientation.signs box27686_13_gram61_run0 0 0 1 10 (43826215105809) false = box27686_13_gram61_left := by decide +kernel

private def box27686_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram61_run0 0 0 1 10 (43826215105809) true).map Grid.toRows)
private def box27686_13_gram61_right : Option (Grid 12) := box27686_13_gram61_rightRows.map Grid.ofRows
private theorem box27686_13_gram61_right_eq : splitChild? row27686Orientation.signs box27686_13_gram61_run0 0 0 1 10 (43826215105809) true = box27686_13_gram61_right := by decide +kernel

private def box27686_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram61_left.bind (run row27686Orientation.signs 16 0x987398a187a1974087a3a9839741a341983191434371437575a154a1a471a941))).map Grid.toRows)
private def box27686_13_gram62_run0 : Option (Grid 12) := box27686_13_gram62_run0Rows.map Grid.ofRows
private theorem box27686_13_gram62_run0_eq : (box27686_13_gram61_left.bind (run row27686Orientation.signs 16 0x987398a187a1974087a3a9839741a341983191434371437575a154a1a471a941)) = box27686_13_gram62_run0 := by decide +kernel

private theorem box27686_13_gram62_run : box27686_13_gram61_left.bind (run row27686Orientation.signs 16 0x987398a187a1974087a3a9839741a341983191434371437575a154a1a471a941) = box27686_13_gram62_run0 :=
  box27686_13_gram62_run0_eq

def box27686_13_gram62 : Tree 12 := .close 16 0x987398a187a1974087a3a9839741a341983191434371437575a154a1a471a941
private theorem box27686_13_gram62_checked : box27686_13_gram62.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram61_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram62_run (by decide +kernel)

private def box27686_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram61_right.bind (run row27686Orientation.signs 18 0x987387a19740981087a380a380919741a341a0414031914343714375a07375a154a1a471))).map Grid.toRows)
private def box27686_13_gram63_run0 : Option (Grid 12) := box27686_13_gram63_run0Rows.map Grid.ofRows
private theorem box27686_13_gram63_run0_eq : (box27686_13_gram61_right.bind (run row27686Orientation.signs 18 0x987387a19740981087a380a380919741a341a0414031914343714375a07375a154a1a471)) = box27686_13_gram63_run0 := by decide +kernel

private theorem box27686_13_gram63_run : box27686_13_gram61_right.bind (run row27686Orientation.signs 18 0x987387a19740981087a380a380919741a341a0414031914343714375a07375a154a1a471) = box27686_13_gram63_run0 :=
  box27686_13_gram63_run0_eq

def box27686_13_gram63 : Tree 12 := .close 18 0x987387a19740981087a380a380919741a341a0414031914343714375a07375a154a1a471
private theorem box27686_13_gram63_checked : box27686_13_gram63.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram61_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram63_run (by decide +kernel)

def box27686_13_gram61 : Tree 12 := .split 2 0xa4717031 1 10 (43826215105809) box27686_13_gram62 box27686_13_gram63
private theorem box27686_13_gram61_checked : box27686_13_gram61.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram59_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram61_run box27686_13_gram61_left_eq box27686_13_gram61_right_eq box27686_13_gram62_checked box27686_13_gram63_checked

def box27686_13_gram59 : Tree 12 := .split 0 0x0 1 7 (-136710626180801) box27686_13_gram60 box27686_13_gram61
private theorem box27686_13_gram59_checked : box27686_13_gram59.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram58_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram59_run box27686_13_gram59_left_eq box27686_13_gram59_right_eq box27686_13_gram60_checked box27686_13_gram61_checked

private theorem box27686_13_gram64_run : box27686_13_gram58_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram58_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram58_right

private def box27686_13_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram58_right 0 0 1 7 (-136710626180801) false).map Grid.toRows)
private def box27686_13_gram64_left : Option (Grid 12) := box27686_13_gram64_leftRows.map Grid.ofRows
private theorem box27686_13_gram64_left_eq : splitChild? row27686Orientation.signs box27686_13_gram58_right 0 0 1 7 (-136710626180801) false = box27686_13_gram64_left := by decide +kernel

private def box27686_13_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram58_right 0 0 1 7 (-136710626180801) true).map Grid.toRows)
private def box27686_13_gram64_right : Option (Grid 12) := box27686_13_gram64_rightRows.map Grid.ofRows
private theorem box27686_13_gram64_right_eq : splitChild? row27686Orientation.signs box27686_13_gram58_right 0 0 1 7 (-136710626180801) true = box27686_13_gram64_right := by decide +kernel

private def box27686_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram64_left.bind (run row27686Orientation.signs 17 0x63709740632032106097917390737653437143709740213075a1a471327197417031))).map Grid.toRows)
private def box27686_13_gram65_run0 : Option (Grid 12) := box27686_13_gram65_run0Rows.map Grid.ofRows
private theorem box27686_13_gram65_run0_eq : (box27686_13_gram64_left.bind (run row27686Orientation.signs 17 0x63709740632032106097917390737653437143709740213075a1a471327197417031)) = box27686_13_gram65_run0 := by decide +kernel

private theorem box27686_13_gram65_run : box27686_13_gram64_left.bind (run row27686Orientation.signs 17 0x63709740632032106097917390737653437143709740213075a1a471327197417031) = box27686_13_gram65_run0 :=
  box27686_13_gram65_run0_eq

private def box27686_13_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram65_run0 0 0 1 10 (43826215105809) false).map Grid.toRows)
private def box27686_13_gram65_left : Option (Grid 12) := box27686_13_gram65_leftRows.map Grid.ofRows
private theorem box27686_13_gram65_left_eq : splitChild? row27686Orientation.signs box27686_13_gram65_run0 0 0 1 10 (43826215105809) false = box27686_13_gram65_left := by decide +kernel

private def box27686_13_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram65_run0 0 0 1 10 (43826215105809) true).map Grid.toRows)
private def box27686_13_gram65_right : Option (Grid 12) := box27686_13_gram65_rightRows.map Grid.ofRows
private theorem box27686_13_gram65_right_eq : splitChild? row27686Orientation.signs box27686_13_gram65_run0 0 0 1 10 (43826215105809) true = box27686_13_gram65_right := by decide +kernel

private def box27686_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram65_left.bind (run row27686Orientation.signs 26 0x73a88793986386a1a651639761a5a6759673617375637653a3415341637063976097967376536372765275a154a152a1a471a271))).map Grid.toRows)
private def box27686_13_gram66_run0 : Option (Grid 12) := box27686_13_gram66_run0Rows.map Grid.ofRows
private theorem box27686_13_gram66_run0_eq : (box27686_13_gram65_left.bind (run row27686Orientation.signs 26 0x73a88793986386a1a651639761a5a6759673617375637653a3415341637063976097967376536372765275a154a152a1a471a271)) = box27686_13_gram66_run0 := by decide +kernel

private theorem box27686_13_gram66_run : box27686_13_gram65_left.bind (run row27686Orientation.signs 26 0x73a88793986386a1a651639761a5a6759673617375637653a3415341637063976097967376536372765275a154a152a1a471a271) = box27686_13_gram66_run0 :=
  box27686_13_gram66_run0_eq

def box27686_13_gram66 : Tree 12 := .close 26 0x73a88793986386a1a651639761a5a6759673617375637653a3415341637063976097967376536372765275a154a152a1a471a271
private theorem box27686_13_gram66_checked : box27686_13_gram66.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram65_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram66_run (by decide +kernel)

private def box27686_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram65_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_13_gram67_run0 : Option (Grid 12) := box27686_13_gram67_run0Rows.map Grid.ofRows
private theorem box27686_13_gram67_run0_eq : (box27686_13_gram65_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_13_gram67_run0 := by decide +kernel

private theorem box27686_13_gram67_run : box27686_13_gram65_right.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_13_gram67_run0 :=
  box27686_13_gram67_run0_eq

def box27686_13_gram67 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_13_gram67_checked : box27686_13_gram67.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram65_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram67_run (by decide +kernel)

def box27686_13_gram65 : Tree 12 := .split 17 0x63709740632032106097917390737653437143709740213075a1a471327197417031 1 10 (43826215105809) box27686_13_gram66 box27686_13_gram67
private theorem box27686_13_gram65_checked : box27686_13_gram65.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram64_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram65_run box27686_13_gram65_left_eq box27686_13_gram65_right_eq box27686_13_gram66_checked box27686_13_gram67_checked

private def box27686_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram64_right.bind (run row27686Orientation.signs 3 0x547197417031))).map Grid.toRows)
private def box27686_13_gram68_run0 : Option (Grid 12) := box27686_13_gram68_run0Rows.map Grid.ofRows
private theorem box27686_13_gram68_run0_eq : (box27686_13_gram64_right.bind (run row27686Orientation.signs 3 0x547197417031)) = box27686_13_gram68_run0 := by decide +kernel

private theorem box27686_13_gram68_run : box27686_13_gram64_right.bind (run row27686Orientation.signs 3 0x547197417031) = box27686_13_gram68_run0 :=
  box27686_13_gram68_run0_eq

private def box27686_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram68_run0 0 0 1 10 (43826215105809) false).map Grid.toRows)
private def box27686_13_gram68_left : Option (Grid 12) := box27686_13_gram68_leftRows.map Grid.ofRows
private theorem box27686_13_gram68_left_eq : splitChild? row27686Orientation.signs box27686_13_gram68_run0 0 0 1 10 (43826215105809) false = box27686_13_gram68_left := by decide +kernel

private def box27686_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram68_run0 0 0 1 10 (43826215105809) true).map Grid.toRows)
private def box27686_13_gram68_right : Option (Grid 12) := box27686_13_gram68_rightRows.map Grid.ofRows
private theorem box27686_13_gram68_right_eq : splitChild? row27686Orientation.signs box27686_13_gram68_run0 0 0 1 10 (43826215105809) true = box27686_13_gram68_right := by decide +kernel

private def box27686_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram68_left.bind (run row27686Orientation.signs 3 0x437575a154a1))).map Grid.toRows)
private def box27686_13_gram69_run0 : Option (Grid 12) := box27686_13_gram69_run0Rows.map Grid.ofRows
private theorem box27686_13_gram69_run0_eq : (box27686_13_gram68_left.bind (run row27686Orientation.signs 3 0x437575a154a1)) = box27686_13_gram69_run0 := by decide +kernel

private theorem box27686_13_gram69_run : box27686_13_gram68_left.bind (run row27686Orientation.signs 3 0x437575a154a1) = box27686_13_gram69_run0 :=
  box27686_13_gram69_run0_eq

private def box27686_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram69_run0 0 0 3 7 (2716152159483) false).map Grid.toRows)
private def box27686_13_gram69_left : Option (Grid 12) := box27686_13_gram69_leftRows.map Grid.ofRows
private theorem box27686_13_gram69_left_eq : splitChild? row27686Orientation.signs box27686_13_gram69_run0 0 0 3 7 (2716152159483) false = box27686_13_gram69_left := by decide +kernel

private def box27686_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram69_run0 0 0 3 7 (2716152159483) true).map Grid.toRows)
private def box27686_13_gram69_right : Option (Grid 12) := box27686_13_gram69_rightRows.map Grid.ofRows
private theorem box27686_13_gram69_right_eq : splitChild? row27686Orientation.signs box27686_13_gram69_run0 0 0 3 7 (2716152159483) true = box27686_13_gram69_right := by decide +kernel

private def box27686_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram69_left.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a341914343714375a3717031))).map Grid.toRows)
private def box27686_13_gram70_run0 : Option (Grid 12) := box27686_13_gram70_run0Rows.map Grid.ofRows
private theorem box27686_13_gram70_run0_eq : (box27686_13_gram69_left.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a341914343714375a3717031)) = box27686_13_gram70_run0 := by decide +kernel

private theorem box27686_13_gram70_run : box27686_13_gram69_left.bind (run row27686Orientation.signs 11 0x987387a19871974087a3a341914343714375a3717031) = box27686_13_gram70_run0 :=
  box27686_13_gram70_run0_eq

def box27686_13_gram70 : Tree 12 := .close 11 0x987387a19871974087a3a341914343714375a3717031
private theorem box27686_13_gram70_checked : box27686_13_gram70.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram69_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram70_run (by decide +kernel)

private def box27686_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram69_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a34143714370a3717031))).map Grid.toRows)
private def box27686_13_gram71_run0 : Option (Grid 12) := box27686_13_gram71_run0Rows.map Grid.ofRows
private theorem box27686_13_gram71_run0_eq : (box27686_13_gram69_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a34143714370a3717031)) = box27686_13_gram71_run0 := by decide +kernel

private theorem box27686_13_gram71_run : box27686_13_gram69_right.bind (run row27686Orientation.signs 10 0x987387a19871974087a3a34143714370a3717031) = box27686_13_gram71_run0 :=
  box27686_13_gram71_run0_eq

def box27686_13_gram71 : Tree 12 := .close 10 0x987387a19871974087a3a34143714370a3717031
private theorem box27686_13_gram71_checked : box27686_13_gram71.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram69_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram71_run (by decide +kernel)

def box27686_13_gram69 : Tree 12 := .split 3 0x437575a154a1 3 7 (2716152159483) box27686_13_gram70 box27686_13_gram71
private theorem box27686_13_gram69_checked : box27686_13_gram69.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram68_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram69_run box27686_13_gram69_left_eq box27686_13_gram69_right_eq box27686_13_gram70_checked box27686_13_gram71_checked

private def box27686_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram68_right.bind (run row27686Orientation.signs 13 0x90839873807387a1974087a39741a34191434371435154a1a471))).map Grid.toRows)
private def box27686_13_gram72_run0 : Option (Grid 12) := box27686_13_gram72_run0Rows.map Grid.ofRows
private theorem box27686_13_gram72_run0_eq : (box27686_13_gram68_right.bind (run row27686Orientation.signs 13 0x90839873807387a1974087a39741a34191434371435154a1a471)) = box27686_13_gram72_run0 := by decide +kernel

private theorem box27686_13_gram72_run : box27686_13_gram68_right.bind (run row27686Orientation.signs 13 0x90839873807387a1974087a39741a34191434371435154a1a471) = box27686_13_gram72_run0 :=
  box27686_13_gram72_run0_eq

def box27686_13_gram72 : Tree 12 := .close 13 0x90839873807387a1974087a39741a34191434371435154a1a471
private theorem box27686_13_gram72_checked : box27686_13_gram72.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram68_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram72_run (by decide +kernel)

def box27686_13_gram68 : Tree 12 := .split 3 0x547197417031 1 10 (43826215105809) box27686_13_gram69 box27686_13_gram72
private theorem box27686_13_gram68_checked : box27686_13_gram68.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram64_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram68_run box27686_13_gram68_left_eq box27686_13_gram68_right_eq box27686_13_gram69_checked box27686_13_gram72_checked

def box27686_13_gram64 : Tree 12 := .split 0 0x0 1 7 (-136710626180801) box27686_13_gram65 box27686_13_gram68
private theorem box27686_13_gram64_checked : box27686_13_gram64.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram58_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram64_run box27686_13_gram64_left_eq box27686_13_gram64_right_eq box27686_13_gram65_checked box27686_13_gram68_checked

def box27686_13_gram58 : Tree 12 := .split 0 0x0 3 7 (-9263717389197) box27686_13_gram59 box27686_13_gram64
private theorem box27686_13_gram58_checked : box27686_13_gram58.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram57_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram58_run box27686_13_gram58_left_eq box27686_13_gram58_right_eq box27686_13_gram59_checked box27686_13_gram64_checked

private theorem box27686_13_gram73_run : box27686_13_gram57_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram57_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram57_right

private def box27686_13_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram57_right 0 0 3 7 (-9263717389197) false).map Grid.toRows)
private def box27686_13_gram73_left : Option (Grid 12) := box27686_13_gram73_leftRows.map Grid.ofRows
private theorem box27686_13_gram73_left_eq : splitChild? row27686Orientation.signs box27686_13_gram57_right 0 0 3 7 (-9263717389197) false = box27686_13_gram73_left := by decide +kernel

private def box27686_13_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram57_right 0 0 3 7 (-9263717389197) true).map Grid.toRows)
private def box27686_13_gram73_right : Option (Grid 12) := box27686_13_gram73_rightRows.map Grid.ofRows
private theorem box27686_13_gram73_right_eq : splitChild? row27686Orientation.signs box27686_13_gram57_right 0 0 3 7 (-9263717389197) true = box27686_13_gram73_right := by decide +kernel

private theorem box27686_13_gram74_run : box27686_13_gram73_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram73_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram73_left

private def box27686_13_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram73_left 0 0 1 7 (-136710626180801) false).map Grid.toRows)
private def box27686_13_gram74_left : Option (Grid 12) := box27686_13_gram74_leftRows.map Grid.ofRows
private theorem box27686_13_gram74_left_eq : splitChild? row27686Orientation.signs box27686_13_gram73_left 0 0 1 7 (-136710626180801) false = box27686_13_gram74_left := by decide +kernel

private def box27686_13_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram73_left 0 0 1 7 (-136710626180801) true).map Grid.toRows)
private def box27686_13_gram74_right : Option (Grid 12) := box27686_13_gram74_rightRows.map Grid.ofRows
private theorem box27686_13_gram74_right_eq : splitChild? row27686Orientation.signs box27686_13_gram73_left 0 0 1 7 (-136710626180801) true = box27686_13_gram74_right := by decide +kernel

private def box27686_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram74_left.bind (run row27686Orientation.signs 13 0x809198319173907397404031a9744371435154a1a47197417031))).map Grid.toRows)
private def box27686_13_gram75_run0 : Option (Grid 12) := box27686_13_gram75_run0Rows.map Grid.ofRows
private theorem box27686_13_gram75_run0_eq : (box27686_13_gram74_left.bind (run row27686Orientation.signs 13 0x809198319173907397404031a9744371435154a1a47197417031)) = box27686_13_gram75_run0 := by decide +kernel

private theorem box27686_13_gram75_run : box27686_13_gram74_left.bind (run row27686Orientation.signs 13 0x809198319173907397404031a9744371435154a1a47197417031) = box27686_13_gram75_run0 :=
  box27686_13_gram75_run0_eq

private def box27686_13_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram75_run0 0 0 1 10 (90268420643304) false).map Grid.toRows)
private def box27686_13_gram75_left : Option (Grid 12) := box27686_13_gram75_leftRows.map Grid.ofRows
private theorem box27686_13_gram75_left_eq : splitChild? row27686Orientation.signs box27686_13_gram75_run0 0 0 1 10 (90268420643304) false = box27686_13_gram75_left := by decide +kernel

private def box27686_13_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram75_run0 0 0 1 10 (90268420643304) true).map Grid.toRows)
private def box27686_13_gram75_right : Option (Grid 12) := box27686_13_gram75_rightRows.map Grid.ofRows
private theorem box27686_13_gram75_right_eq : splitChild? row27686Orientation.signs box27686_13_gram75_run0 0 0 1 10 (90268420643304) true = box27686_13_gram75_right := by decide +kernel

private def box27686_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram75_left.bind (run row27686Orientation.signs 20 0xa08480a3849398a18091a341a04198a09870a94091a4a09487a380a3a983a083a971a471a341a041))).map Grid.toRows)
private def box27686_13_gram76_run0 : Option (Grid 12) := box27686_13_gram76_run0Rows.map Grid.ofRows
private theorem box27686_13_gram76_run0_eq : (box27686_13_gram75_left.bind (run row27686Orientation.signs 20 0xa08480a3849398a18091a341a04198a09870a94091a4a09487a380a3a983a083a971a471a341a041)) = box27686_13_gram76_run0 := by decide +kernel

private theorem box27686_13_gram76_run : box27686_13_gram75_left.bind (run row27686Orientation.signs 20 0xa08480a3849398a18091a341a04198a09870a94091a4a09487a380a3a983a083a971a471a341a041) = box27686_13_gram76_run0 :=
  box27686_13_gram76_run0_eq

def box27686_13_gram76 : Tree 12 := .close 20 0xa08480a3849398a18091a341a04198a09870a94091a4a09487a380a3a983a083a971a471a341a041
private theorem box27686_13_gram76_checked : box27686_13_gram76.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram75_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram76_run (by decide +kernel)

private def box27686_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram75_right.bind (run row27686Orientation.signs 17 0xa9839870a940a09487a380a3a983a083a341a041a490a940a983a083a471a341a041))).map Grid.toRows)
private def box27686_13_gram77_run0 : Option (Grid 12) := box27686_13_gram77_run0Rows.map Grid.ofRows
private theorem box27686_13_gram77_run0_eq : (box27686_13_gram75_right.bind (run row27686Orientation.signs 17 0xa9839870a940a09487a380a3a983a083a341a041a490a940a983a083a471a341a041)) = box27686_13_gram77_run0 := by decide +kernel

private theorem box27686_13_gram77_run : box27686_13_gram75_right.bind (run row27686Orientation.signs 17 0xa9839870a940a09487a380a3a983a083a341a041a490a940a983a083a471a341a041) = box27686_13_gram77_run0 :=
  box27686_13_gram77_run0_eq

def box27686_13_gram77 : Tree 12 := .close 17 0xa9839870a940a09487a380a3a983a083a341a041a490a940a983a083a471a341a041
private theorem box27686_13_gram77_checked : box27686_13_gram77.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram75_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram77_run (by decide +kernel)

def box27686_13_gram75 : Tree 12 := .split 13 0x809198319173907397404031a9744371435154a1a47197417031 1 10 (90268420643304) box27686_13_gram76 box27686_13_gram77
private theorem box27686_13_gram75_checked : box27686_13_gram75.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram74_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram75_run box27686_13_gram75_left_eq box27686_13_gram75_right_eq box27686_13_gram76_checked box27686_13_gram77_checked

private def box27686_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram74_right.bind (run row27686Orientation.signs 13 0x809198319173974040314371a941437575a154a1a47197417031))).map Grid.toRows)
private def box27686_13_gram78_run0 : Option (Grid 12) := box27686_13_gram78_run0Rows.map Grid.ofRows
private theorem box27686_13_gram78_run0_eq : (box27686_13_gram74_right.bind (run row27686Orientation.signs 13 0x809198319173974040314371a941437575a154a1a47197417031)) = box27686_13_gram78_run0 := by decide +kernel

private theorem box27686_13_gram78_run : box27686_13_gram74_right.bind (run row27686Orientation.signs 13 0x809198319173974040314371a941437575a154a1a47197417031) = box27686_13_gram78_run0 :=
  box27686_13_gram78_run0_eq

private def box27686_13_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram78_run0 0 0 1 10 (90268420643304) false).map Grid.toRows)
private def box27686_13_gram78_left : Option (Grid 12) := box27686_13_gram78_leftRows.map Grid.ofRows
private theorem box27686_13_gram78_left_eq : splitChild? row27686Orientation.signs box27686_13_gram78_run0 0 0 1 10 (90268420643304) false = box27686_13_gram78_left := by decide +kernel

private def box27686_13_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram78_run0 0 0 1 10 (90268420643304) true).map Grid.toRows)
private def box27686_13_gram78_right : Option (Grid 12) := box27686_13_gram78_rightRows.map Grid.ofRows
private theorem box27686_13_gram78_right_eq : splitChild? row27686Orientation.signs box27686_13_gram78_run0 0 0 1 10 (90268420643304) true = box27686_13_gram78_right := by decide +kernel

private def box27686_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram78_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341))).map Grid.toRows)
private def box27686_13_gram79_run0 : Option (Grid 12) := box27686_13_gram79_run0Rows.map Grid.ofRows
private theorem box27686_13_gram79_run0_eq : (box27686_13_gram78_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341)) = box27686_13_gram79_run0 := by decide +kernel

private theorem box27686_13_gram79_run : box27686_13_gram78_left.bind (run row27686Orientation.signs 6 0x90839873807387a187a3a341) = box27686_13_gram79_run0 :=
  box27686_13_gram79_run0_eq

def box27686_13_gram79 : Tree 12 := .close 6 0x90839873807387a187a3a341
private theorem box27686_13_gram79_checked : box27686_13_gram79.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram78_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram79_run (by decide +kernel)

private def box27686_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram78_right.bind (run row27686Orientation.signs 18 0x81748493987387a1984084a787a380a387938493a341a490a983a083a341a041a971a471))).map Grid.toRows)
private def box27686_13_gram80_run0 : Option (Grid 12) := box27686_13_gram80_run0Rows.map Grid.ofRows
private theorem box27686_13_gram80_run0_eq : (box27686_13_gram78_right.bind (run row27686Orientation.signs 18 0x81748493987387a1984084a787a380a387938493a341a490a983a083a341a041a971a471)) = box27686_13_gram80_run0 := by decide +kernel

private theorem box27686_13_gram80_run : box27686_13_gram78_right.bind (run row27686Orientation.signs 18 0x81748493987387a1984084a787a380a387938493a341a490a983a083a341a041a971a471) = box27686_13_gram80_run0 :=
  box27686_13_gram80_run0_eq

def box27686_13_gram80 : Tree 12 := .close 18 0x81748493987387a1984084a787a380a387938493a341a490a983a083a341a041a971a471
private theorem box27686_13_gram80_checked : box27686_13_gram80.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram78_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram80_run (by decide +kernel)

def box27686_13_gram78 : Tree 12 := .split 13 0x809198319173974040314371a941437575a154a1a47197417031 1 10 (90268420643304) box27686_13_gram79 box27686_13_gram80
private theorem box27686_13_gram78_checked : box27686_13_gram78.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram74_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram78_run box27686_13_gram78_left_eq box27686_13_gram78_right_eq box27686_13_gram79_checked box27686_13_gram80_checked

def box27686_13_gram74 : Tree 12 := .split 0 0x0 1 7 (-136710626180801) box27686_13_gram75 box27686_13_gram78
private theorem box27686_13_gram74_checked : box27686_13_gram74.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram73_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram74_run box27686_13_gram74_left_eq box27686_13_gram74_right_eq box27686_13_gram75_checked box27686_13_gram78_checked

private theorem box27686_13_gram81_run : box27686_13_gram73_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram73_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram73_right

private def box27686_13_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram73_right 0 0 1 7 (-136710626180801) false).map Grid.toRows)
private def box27686_13_gram81_left : Option (Grid 12) := box27686_13_gram81_leftRows.map Grid.ofRows
private theorem box27686_13_gram81_left_eq : splitChild? row27686Orientation.signs box27686_13_gram73_right 0 0 1 7 (-136710626180801) false = box27686_13_gram81_left := by decide +kernel

private def box27686_13_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram73_right 0 0 1 7 (-136710626180801) true).map Grid.toRows)
private def box27686_13_gram81_right : Option (Grid 12) := box27686_13_gram81_rightRows.map Grid.ofRows
private theorem box27686_13_gram81_right_eq : splitChild? row27686Orientation.signs box27686_13_gram73_right 0 0 1 7 (-136710626180801) true = box27686_13_gram81_right := by decide +kernel

private def box27686_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram81_left.bind (run row27686Orientation.signs 9 0x97404371a941437091749173a47197417031))).map Grid.toRows)
private def box27686_13_gram82_run0 : Option (Grid 12) := box27686_13_gram82_run0Rows.map Grid.ofRows
private theorem box27686_13_gram82_run0_eq : (box27686_13_gram81_left.bind (run row27686Orientation.signs 9 0x97404371a941437091749173a47197417031)) = box27686_13_gram82_run0 := by decide +kernel

private theorem box27686_13_gram82_run : box27686_13_gram81_left.bind (run row27686Orientation.signs 9 0x97404371a941437091749173a47197417031) = box27686_13_gram82_run0 :=
  box27686_13_gram82_run0_eq

private def box27686_13_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram82_run0 0 0 1 10 (90268420643304) false).map Grid.toRows)
private def box27686_13_gram82_left : Option (Grid 12) := box27686_13_gram82_leftRows.map Grid.ofRows
private theorem box27686_13_gram82_left_eq : splitChild? row27686Orientation.signs box27686_13_gram82_run0 0 0 1 10 (90268420643304) false = box27686_13_gram82_left := by decide +kernel

private def box27686_13_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram82_run0 0 0 1 10 (90268420643304) true).map Grid.toRows)
private def box27686_13_gram82_right : Option (Grid 12) := box27686_13_gram82_rightRows.map Grid.ofRows
private theorem box27686_13_gram82_right_eq : splitChild? row27686Orientation.signs box27686_13_gram82_run0 0 0 1 10 (90268420643304) true = box27686_13_gram82_right := by decide +kernel

private def box27686_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram82_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341))).map Grid.toRows)
private def box27686_13_gram83_run0 : Option (Grid 12) := box27686_13_gram83_run0Rows.map Grid.ofRows
private theorem box27686_13_gram83_run0_eq : (box27686_13_gram82_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341)) = box27686_13_gram83_run0 := by decide +kernel

private theorem box27686_13_gram83_run : box27686_13_gram82_left.bind (run row27686Orientation.signs 5 0x987387a1987187a3a341) = box27686_13_gram83_run0 :=
  box27686_13_gram83_run0_eq

def box27686_13_gram83 : Tree 12 := .close 5 0x987387a1987187a3a341
private theorem box27686_13_gram83_checked : box27686_13_gram83.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram82_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram83_run (by decide +kernel)

private def box27686_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram82_right.bind (run row27686Orientation.signs 5 0xa05187a35073a471a341))).map Grid.toRows)
private def box27686_13_gram84_run0 : Option (Grid 12) := box27686_13_gram84_run0Rows.map Grid.ofRows
private theorem box27686_13_gram84_run0_eq : (box27686_13_gram82_right.bind (run row27686Orientation.signs 5 0xa05187a35073a471a341)) = box27686_13_gram84_run0 := by decide +kernel

private theorem box27686_13_gram84_run : box27686_13_gram82_right.bind (run row27686Orientation.signs 5 0xa05187a35073a471a341) = box27686_13_gram84_run0 :=
  box27686_13_gram84_run0_eq

private def box27686_13_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram84_run0 0 0 3 7 (2716152159483) false).map Grid.toRows)
private def box27686_13_gram84_left : Option (Grid 12) := box27686_13_gram84_leftRows.map Grid.ofRows
private theorem box27686_13_gram84_left_eq : splitChild? row27686Orientation.signs box27686_13_gram84_run0 0 0 3 7 (2716152159483) false = box27686_13_gram84_left := by decide +kernel

private def box27686_13_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram84_run0 0 0 3 7 (2716152159483) true).map Grid.toRows)
private def box27686_13_gram84_right : Option (Grid 12) := box27686_13_gram84_rightRows.map Grid.ofRows
private theorem box27686_13_gram84_right_eq : splitChild? row27686Orientation.signs box27686_13_gram84_run0 0 0 3 7 (2716152159483) true = box27686_13_gram84_right := by decide +kernel

private def box27686_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram84_left.bind (run row27686Orientation.signs 17 0x80a7a097a0948793a98390738073a341a04140319870974087a39073807343717031))).map Grid.toRows)
private def box27686_13_gram85_run0 : Option (Grid 12) := box27686_13_gram85_run0Rows.map Grid.ofRows
private theorem box27686_13_gram85_run0_eq : (box27686_13_gram84_left.bind (run row27686Orientation.signs 17 0x80a7a097a0948793a98390738073a341a04140319870974087a39073807343717031)) = box27686_13_gram85_run0 := by decide +kernel

private theorem box27686_13_gram85_run : box27686_13_gram84_left.bind (run row27686Orientation.signs 17 0x80a7a097a0948793a98390738073a341a04140319870974087a39073807343717031) = box27686_13_gram85_run0 :=
  box27686_13_gram85_run0_eq

def box27686_13_gram85 : Tree 12 := .close 17 0x80a7a097a0948793a98390738073a341a04140319870974087a39073807343717031
private theorem box27686_13_gram85_checked : box27686_13_gram85.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram84_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram85_run (by decide +kernel)

private def box27686_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram84_right.bind (run row27686Orientation.signs 10 0xa094a983a073a341987097409073807343717031))).map Grid.toRows)
private def box27686_13_gram86_run0 : Option (Grid 12) := box27686_13_gram86_run0Rows.map Grid.ofRows
private theorem box27686_13_gram86_run0_eq : (box27686_13_gram84_right.bind (run row27686Orientation.signs 10 0xa094a983a073a341987097409073807343717031)) = box27686_13_gram86_run0 := by decide +kernel

private theorem box27686_13_gram86_run : box27686_13_gram84_right.bind (run row27686Orientation.signs 10 0xa094a983a073a341987097409073807343717031) = box27686_13_gram86_run0 :=
  box27686_13_gram86_run0_eq

def box27686_13_gram86 : Tree 12 := .close 10 0xa094a983a073a341987097409073807343717031
private theorem box27686_13_gram86_checked : box27686_13_gram86.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram84_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram86_run (by decide +kernel)

def box27686_13_gram84 : Tree 12 := .split 5 0xa05187a35073a471a341 3 7 (2716152159483) box27686_13_gram85 box27686_13_gram86
private theorem box27686_13_gram84_checked : box27686_13_gram84.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram82_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram84_run box27686_13_gram84_left_eq box27686_13_gram84_right_eq box27686_13_gram85_checked box27686_13_gram86_checked

def box27686_13_gram82 : Tree 12 := .split 9 0x97404371a941437091749173a47197417031 1 10 (90268420643304) box27686_13_gram83 box27686_13_gram84
private theorem box27686_13_gram82_checked : box27686_13_gram82.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram81_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram82_run box27686_13_gram82_left_eq box27686_13_gram82_right_eq box27686_13_gram83_checked box27686_13_gram84_checked

private def box27686_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram81_right.bind (run row27686Orientation.signs 9 0x97409741403191434371435154a1a4717031))).map Grid.toRows)
private def box27686_13_gram87_run0 : Option (Grid 12) := box27686_13_gram87_run0Rows.map Grid.ofRows
private theorem box27686_13_gram87_run0_eq : (box27686_13_gram81_right.bind (run row27686Orientation.signs 9 0x97409741403191434371435154a1a4717031)) = box27686_13_gram87_run0 := by decide +kernel

private theorem box27686_13_gram87_run : box27686_13_gram81_right.bind (run row27686Orientation.signs 9 0x97409741403191434371435154a1a4717031) = box27686_13_gram87_run0 :=
  box27686_13_gram87_run0_eq

private def box27686_13_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram87_run0 0 0 1 10 (90268420643304) false).map Grid.toRows)
private def box27686_13_gram87_left : Option (Grid 12) := box27686_13_gram87_leftRows.map Grid.ofRows
private theorem box27686_13_gram87_left_eq : splitChild? row27686Orientation.signs box27686_13_gram87_run0 0 0 1 10 (90268420643304) false = box27686_13_gram87_left := by decide +kernel

private def box27686_13_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram87_run0 0 0 1 10 (90268420643304) true).map Grid.toRows)
private def box27686_13_gram87_right : Option (Grid 12) := box27686_13_gram87_rightRows.map Grid.ofRows
private theorem box27686_13_gram87_right_eq : splitChild? row27686Orientation.signs box27686_13_gram87_run0 0 0 1 10 (90268420643304) true = box27686_13_gram87_right := by decide +kernel

private def box27686_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram87_left.bind (run row27686Orientation.signs 9 0x87418490984084a78493807387a187a3a341))).map Grid.toRows)
private def box27686_13_gram88_run0 : Option (Grid 12) := box27686_13_gram88_run0Rows.map Grid.ofRows
private theorem box27686_13_gram88_run0_eq : (box27686_13_gram87_left.bind (run row27686Orientation.signs 9 0x87418490984084a78493807387a187a3a341)) = box27686_13_gram88_run0 := by decide +kernel

private theorem box27686_13_gram88_run : box27686_13_gram87_left.bind (run row27686Orientation.signs 9 0x87418490984084a78493807387a187a3a341) = box27686_13_gram88_run0 :=
  box27686_13_gram88_run0_eq

def box27686_13_gram88 : Tree 12 := .close 9 0x87418490984084a78493807387a187a3a341
private theorem box27686_13_gram88_checked : box27686_13_gram88.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram87_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram88_run (by decide +kernel)

private def box27686_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram87_right.bind (run row27686Orientation.signs 2 0xa341a471))).map Grid.toRows)
private def box27686_13_gram89_run0 : Option (Grid 12) := box27686_13_gram89_run0Rows.map Grid.ofRows
private theorem box27686_13_gram89_run0_eq : (box27686_13_gram87_right.bind (run row27686Orientation.signs 2 0xa341a471)) = box27686_13_gram89_run0 := by decide +kernel

private theorem box27686_13_gram89_run : box27686_13_gram87_right.bind (run row27686Orientation.signs 2 0xa341a471) = box27686_13_gram89_run0 :=
  box27686_13_gram89_run0_eq

private def box27686_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram89_run0 0 0 3 7 (2716152159483) false).map Grid.toRows)
private def box27686_13_gram89_left : Option (Grid 12) := box27686_13_gram89_leftRows.map Grid.ofRows
private theorem box27686_13_gram89_left_eq : splitChild? row27686Orientation.signs box27686_13_gram89_run0 0 0 3 7 (2716152159483) false = box27686_13_gram89_left := by decide +kernel

private def box27686_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram89_run0 0 0 3 7 (2716152159483) true).map Grid.toRows)
private def box27686_13_gram89_right : Option (Grid 12) := box27686_13_gram89_rightRows.map Grid.ofRows
private theorem box27686_13_gram89_right_eq : splitChild? row27686Orientation.signs box27686_13_gram89_run0 0 0 3 7 (2716152159483) true = box27686_13_gram89_right := by decide +kernel

private def box27686_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram89_left.bind (run row27686Orientation.signs 17 0x73a887939840974084a7879384939073807398719740914087a39143a37143717031))).map Grid.toRows)
private def box27686_13_gram90_run0 : Option (Grid 12) := box27686_13_gram90_run0Rows.map Grid.ofRows
private theorem box27686_13_gram90_run0_eq : (box27686_13_gram89_left.bind (run row27686Orientation.signs 17 0x73a887939840974084a7879384939073807398719740914087a39143a37143717031)) = box27686_13_gram90_run0 := by decide +kernel

private theorem box27686_13_gram90_run : box27686_13_gram89_left.bind (run row27686Orientation.signs 17 0x73a887939840974084a7879384939073807398719740914087a39143a37143717031) = box27686_13_gram90_run0 :=
  box27686_13_gram90_run0_eq

def box27686_13_gram90 : Tree 12 := .close 17 0x73a887939840974084a7879384939073807398719740914087a39143a37143717031
private theorem box27686_13_gram90_checked : box27686_13_gram90.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram89_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram90_run (by decide +kernel)

private def box27686_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram89_right.bind (run row27686Orientation.signs 13 0x73a88793984084a78793849380739871974087a39173a3717031))).map Grid.toRows)
private def box27686_13_gram91_run0 : Option (Grid 12) := box27686_13_gram91_run0Rows.map Grid.ofRows
private theorem box27686_13_gram91_run0_eq : (box27686_13_gram89_right.bind (run row27686Orientation.signs 13 0x73a88793984084a78793849380739871974087a39173a3717031)) = box27686_13_gram91_run0 := by decide +kernel

private theorem box27686_13_gram91_run : box27686_13_gram89_right.bind (run row27686Orientation.signs 13 0x73a88793984084a78793849380739871974087a39173a3717031) = box27686_13_gram91_run0 :=
  box27686_13_gram91_run0_eq

def box27686_13_gram91 : Tree 12 := .close 13 0x73a88793984084a78793849380739871974087a39173a3717031
private theorem box27686_13_gram91_checked : box27686_13_gram91.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram89_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram91_run (by decide +kernel)

def box27686_13_gram89 : Tree 12 := .split 2 0xa341a471 3 7 (2716152159483) box27686_13_gram90 box27686_13_gram91
private theorem box27686_13_gram89_checked : box27686_13_gram89.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram87_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram89_run box27686_13_gram89_left_eq box27686_13_gram89_right_eq box27686_13_gram90_checked box27686_13_gram91_checked

def box27686_13_gram87 : Tree 12 := .split 9 0x97409741403191434371435154a1a4717031 1 10 (90268420643304) box27686_13_gram88 box27686_13_gram89
private theorem box27686_13_gram87_checked : box27686_13_gram87.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram81_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram87_run box27686_13_gram87_left_eq box27686_13_gram87_right_eq box27686_13_gram88_checked box27686_13_gram89_checked

def box27686_13_gram81 : Tree 12 := .split 0 0x0 1 7 (-136710626180801) box27686_13_gram82 box27686_13_gram87
private theorem box27686_13_gram81_checked : box27686_13_gram81.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram73_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram81_run box27686_13_gram81_left_eq box27686_13_gram81_right_eq box27686_13_gram82_checked box27686_13_gram87_checked

def box27686_13_gram73 : Tree 12 := .split 0 0x0 3 7 (-9263717389197) box27686_13_gram74 box27686_13_gram81
private theorem box27686_13_gram73_checked : box27686_13_gram73.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram57_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram73_run box27686_13_gram73_left_eq box27686_13_gram73_right_eq box27686_13_gram74_checked box27686_13_gram81_checked

def box27686_13_gram57 : Tree 12 := .split 0 0x0 1 10 (67047317874557) box27686_13_gram58 box27686_13_gram73
private theorem box27686_13_gram57_checked : box27686_13_gram57.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram47_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram57_run box27686_13_gram57_left_eq box27686_13_gram57_right_eq box27686_13_gram58_checked box27686_13_gram73_checked

def box27686_13_gram47 : Tree 12 := .split 0 0x0 1 7 (-159931728949548) box27686_13_gram48 box27686_13_gram57
private theorem box27686_13_gram47_checked : box27686_13_gram47.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram47_run box27686_13_gram47_left_eq box27686_13_gram47_right_eq box27686_13_gram48_checked box27686_13_gram57_checked

def box27686_13_gram25 : Tree 12 := .split 0 0x0 3 7 (-33223456486557) box27686_13_gram26 box27686_13_gram47
theorem box27686_13_gram25_checked : box27686_13_gram25.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram25_run box27686_13_gram25_left_eq box27686_13_gram25_right_eq box27686_13_gram26_checked box27686_13_gram47_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
