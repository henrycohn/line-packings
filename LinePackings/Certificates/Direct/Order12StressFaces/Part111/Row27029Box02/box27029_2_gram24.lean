module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box02.Bounds

/-! # Gram checks for row 27029 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram0_right.bind (run row27029Orientation.signs 3 0x61b5b781b351))).map Grid.toRows)
private def box27029_2_gram24_run0 : Option (Grid 12) := box27029_2_gram24_run0Rows.map Grid.ofRows
private theorem box27029_2_gram24_run0_eq : (box27029_2_gram0_right.bind (run row27029Orientation.signs 3 0x61b5b781b351)) = box27029_2_gram24_run0 := by decide +kernel

private theorem box27029_2_gram24_run : box27029_2_gram0_right.bind (run row27029Orientation.signs 3 0x61b5b781b351) = box27029_2_gram24_run0 :=
  box27029_2_gram24_run0_eq

private def box27029_2_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram24_run0 0 0 3 11 (-77710123811003) false).map Grid.toRows)
private def box27029_2_gram24_left : Option (Grid 12) := box27029_2_gram24_leftRows.map Grid.ofRows
private theorem box27029_2_gram24_left_eq : splitChild? row27029Orientation.signs box27029_2_gram24_run0 0 0 3 11 (-77710123811003) false = box27029_2_gram24_left := by decide +kernel

private def box27029_2_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram24_run0 0 0 3 11 (-77710123811003) true).map Grid.toRows)
private def box27029_2_gram24_right : Option (Grid 12) := box27029_2_gram24_rightRows.map Grid.ofRows
private theorem box27029_2_gram24_right_eq : splitChild? row27029Orientation.signs box27029_2_gram24_run0 0 0 3 11 (-77710123811003) true = box27029_2_gram24_right := by decide +kernel

private def box27029_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram24_left.bind (run row27029Orientation.signs 32 0xa210a08484b3a143a0438043a341b31084baa4b884b3b043b041b431b4a084a080baa0b4b143b4a0a051a153a341a4b0b043b051a051b431a153a053b143a3b8a3b5b483))).map Grid.toRows)
private def box27029_2_gram25_run0 : Option (Grid 12) := box27029_2_gram25_run0Rows.map Grid.ofRows
private theorem box27029_2_gram25_run0_eq : (box27029_2_gram24_left.bind (run row27029Orientation.signs 32 0xa210a08484b3a143a0438043a341b31084baa4b884b3b043b041b431b4a084a080baa0b4b143b4a0a051a153a341a4b0b043b051a051b431a153a053b143a3b8a3b5b483)) = box27029_2_gram25_run0 := by decide +kernel

private def box27029_2_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram25_run0.bind (run row27029Orientation.signs 2 0xa210a084))).map Grid.toRows)
private def box27029_2_gram25_run32 : Option (Grid 12) := box27029_2_gram25_run32Rows.map Grid.ofRows
private theorem box27029_2_gram25_run32_eq : (box27029_2_gram25_run0.bind (run row27029Orientation.signs 2 0xa210a084)) = box27029_2_gram25_run32 := by decide +kernel

private theorem box27029_2_gram25_run : box27029_2_gram24_left.bind (run row27029Orientation.signs 34 0xa210a08484b3a143a0438043a341b31084baa4b884b3b043b041b431b4a084a080baa0b4b143b4a0a051a153a341a4b0b043b051a051b431a153a053b143a3b8a3b5b483) = box27029_2_gram25_run32 :=
  run_from_eq row27029Orientation.signs 32 2 0xa210a08484b3a143a0438043a341b31084baa4b884b3b043b041b431b4a084a080baa0b4b143b4a0a051a153a341a4b0b043b051a051b431a153a053b143a3b8a3b5b483 box27029_2_gram25_run0_eq (box27029_2_gram25_run32_eq)

def box27029_2_gram25 : Tree 12 := .close 34 0xa210a08484b3a143a0438043a341b31084baa4b884b3b043b041b431b4a084a080baa0b4b143b4a0a051a153a341a4b0b043b051a051b431a153a053b143a3b8a3b5b483
private theorem box27029_2_gram25_checked : box27029_2_gram25.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram24_left = true :=
  Tree.checkToFrom_close_eq box27029_2_gram25_run (by decide +kernel)

private theorem box27029_2_gram26_run : box27029_2_gram24_right.bind (run row27029Orientation.signs 0 0x0) = box27029_2_gram24_right :=
  run_from_zero row27029Orientation.signs 0 box27029_2_gram24_right

private def box27029_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram24_right 0 0 1 11 (160554602072759) false).map Grid.toRows)
private def box27029_2_gram26_left : Option (Grid 12) := box27029_2_gram26_leftRows.map Grid.ofRows
private theorem box27029_2_gram26_left_eq : splitChild? row27029Orientation.signs box27029_2_gram24_right 0 0 1 11 (160554602072759) false = box27029_2_gram26_left := by decide +kernel

private def box27029_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram24_right 0 0 1 11 (160554602072759) true).map Grid.toRows)
private def box27029_2_gram26_right : Option (Grid 12) := box27029_2_gram26_rightRows.map Grid.ofRows
private theorem box27029_2_gram26_right_eq : splitChild? row27029Orientation.signs box27029_2_gram24_right 0 0 1 11 (160554602072759) true = box27029_2_gram26_right := by decide +kernel

private def box27029_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram26_left.bind (run row27029Orientation.signs 2 0xa1b5b051))).map Grid.toRows)
private def box27029_2_gram27_run0 : Option (Grid 12) := box27029_2_gram27_run0Rows.map Grid.ofRows
private theorem box27029_2_gram27_run0_eq : (box27029_2_gram26_left.bind (run row27029Orientation.signs 2 0xa1b5b051)) = box27029_2_gram27_run0 := by decide +kernel

private theorem box27029_2_gram27_run : box27029_2_gram26_left.bind (run row27029Orientation.signs 2 0xa1b5b051) = box27029_2_gram27_run0 :=
  box27029_2_gram27_run0_eq

private def box27029_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram27_run0 0 0 3 11 (-46731826867445) false).map Grid.toRows)
private def box27029_2_gram27_left : Option (Grid 12) := box27029_2_gram27_leftRows.map Grid.ofRows
private theorem box27029_2_gram27_left_eq : splitChild? row27029Orientation.signs box27029_2_gram27_run0 0 0 3 11 (-46731826867445) false = box27029_2_gram27_left := by decide +kernel

private def box27029_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram27_run0 0 0 3 11 (-46731826867445) true).map Grid.toRows)
private def box27029_2_gram27_right : Option (Grid 12) := box27029_2_gram27_rightRows.map Grid.ofRows
private theorem box27029_2_gram27_right_eq : splitChild? row27029Orientation.signs box27029_2_gram27_run0 0 0 3 11 (-46731826867445) true = box27029_2_gram27_right := by decide +kernel

private def box27029_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram27_left.bind (run row27029Orientation.signs 1 0xa3b5))).map Grid.toRows)
private def box27029_2_gram28_run0 : Option (Grid 12) := box27029_2_gram28_run0Rows.map Grid.ofRows
private theorem box27029_2_gram28_run0_eq : (box27029_2_gram27_left.bind (run row27029Orientation.signs 1 0xa3b5)) = box27029_2_gram28_run0 := by decide +kernel

private theorem box27029_2_gram28_run : box27029_2_gram27_left.bind (run row27029Orientation.signs 1 0xa3b5) = box27029_2_gram28_run0 :=
  box27029_2_gram28_run0_eq

private def box27029_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram28_run0 0 0 1 11 (138383807679483) false).map Grid.toRows)
private def box27029_2_gram28_left : Option (Grid 12) := box27029_2_gram28_leftRows.map Grid.ofRows
private theorem box27029_2_gram28_left_eq : splitChild? row27029Orientation.signs box27029_2_gram28_run0 0 0 1 11 (138383807679483) false = box27029_2_gram28_left := by decide +kernel

private def box27029_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram28_run0 0 0 1 11 (138383807679483) true).map Grid.toRows)
private def box27029_2_gram28_right : Option (Grid 12) := box27029_2_gram28_rightRows.map Grid.ofRows
private theorem box27029_2_gram28_right_eq : splitChild? row27029Orientation.signs box27029_2_gram28_run0 0 0 1 11 (138383807679483) true = box27029_2_gram28_right := by decide +kernel

private def box27029_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram28_left.bind (run row27029Orientation.signs 2 0xa1b5b451))).map Grid.toRows)
private def box27029_2_gram29_run0 : Option (Grid 12) := box27029_2_gram29_run0Rows.map Grid.ofRows
private theorem box27029_2_gram29_run0_eq : (box27029_2_gram28_left.bind (run row27029Orientation.signs 2 0xa1b5b451)) = box27029_2_gram29_run0 := by decide +kernel

private theorem box27029_2_gram29_run : box27029_2_gram28_left.bind (run row27029Orientation.signs 2 0xa1b5b451) = box27029_2_gram29_run0 :=
  box27029_2_gram29_run0_eq

private def box27029_2_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram29_run0 0 0 3 11 (-62220975339224) false).map Grid.toRows)
private def box27029_2_gram29_left : Option (Grid 12) := box27029_2_gram29_leftRows.map Grid.ofRows
private theorem box27029_2_gram29_left_eq : splitChild? row27029Orientation.signs box27029_2_gram29_run0 0 0 3 11 (-62220975339224) false = box27029_2_gram29_left := by decide +kernel

private def box27029_2_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram29_run0 0 0 3 11 (-62220975339224) true).map Grid.toRows)
private def box27029_2_gram29_right : Option (Grid 12) := box27029_2_gram29_rightRows.map Grid.ofRows
private theorem box27029_2_gram29_right_eq : splitChild? row27029Orientation.signs box27029_2_gram29_run0 0 0 3 11 (-62220975339224) true = box27029_2_gram29_right := by decide +kernel

private def box27029_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram29_left.bind (run row27029Orientation.signs 19 0x30a7a3b573b5b7a5ba43a341b4a0a0b4a4b3b451a4b05410a153a05350b1a051a3b8b043b431))).map Grid.toRows)
private def box27029_2_gram30_run0 : Option (Grid 12) := box27029_2_gram30_run0Rows.map Grid.ofRows
private theorem box27029_2_gram30_run0_eq : (box27029_2_gram29_left.bind (run row27029Orientation.signs 19 0x30a7a3b573b5b7a5ba43a341b4a0a0b4a4b3b451a4b05410a153a05350b1a051a3b8b043b431)) = box27029_2_gram30_run0 := by decide +kernel

private theorem box27029_2_gram30_run : box27029_2_gram29_left.bind (run row27029Orientation.signs 19 0x30a7a3b573b5b7a5ba43a341b4a0a0b4a4b3b451a4b05410a153a05350b1a051a3b8b043b431) = box27029_2_gram30_run0 :=
  box27029_2_gram30_run0_eq

def box27029_2_gram30 : Tree 12 := .close 19 0x30a7a3b573b5b7a5ba43a341b4a0a0b4a4b3b451a4b05410a153a05350b1a051a3b8b043b431
private theorem box27029_2_gram30_checked : box27029_2_gram30.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram29_left = true :=
  Tree.checkToFrom_close_eq box27029_2_gram30_run (by decide +kernel)

private def box27029_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram29_right.bind (run row27029Orientation.signs 10 0x4231428384b382b3b4313250b41050b1b031b053))).map Grid.toRows)
private def box27029_2_gram31_run0 : Option (Grid 12) := box27029_2_gram31_run0Rows.map Grid.ofRows
private theorem box27029_2_gram31_run0_eq : (box27029_2_gram29_right.bind (run row27029Orientation.signs 10 0x4231428384b382b3b4313250b41050b1b031b053)) = box27029_2_gram31_run0 := by decide +kernel

private theorem box27029_2_gram31_run : box27029_2_gram29_right.bind (run row27029Orientation.signs 10 0x4231428384b382b3b4313250b41050b1b031b053) = box27029_2_gram31_run0 :=
  box27029_2_gram31_run0_eq

private def box27029_2_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram31_run0 0 0 1 11 (127298410482845) false).map Grid.toRows)
private def box27029_2_gram31_left : Option (Grid 12) := box27029_2_gram31_leftRows.map Grid.ofRows
private theorem box27029_2_gram31_left_eq : splitChild? row27029Orientation.signs box27029_2_gram31_run0 0 0 1 11 (127298410482845) false = box27029_2_gram31_left := by decide +kernel

private def box27029_2_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram31_run0 0 0 1 11 (127298410482845) true).map Grid.toRows)
private def box27029_2_gram31_right : Option (Grid 12) := box27029_2_gram31_rightRows.map Grid.ofRows
private theorem box27029_2_gram31_right_eq : splitChild? row27029Orientation.signs box27029_2_gram31_run0 0 0 1 11 (127298410482845) true = box27029_2_gram31_right := by decide +kernel

private def box27029_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram31_left.bind (run row27029Orientation.signs 13 0x5240542042b6b2534250325064a9a4b854b353b150b1b431b031))).map Grid.toRows)
private def box27029_2_gram32_run0 : Option (Grid 12) := box27029_2_gram32_run0Rows.map Grid.ofRows
private theorem box27029_2_gram32_run0_eq : (box27029_2_gram31_left.bind (run row27029Orientation.signs 13 0x5240542042b6b2534250325064a9a4b854b353b150b1b431b031)) = box27029_2_gram32_run0 := by decide +kernel

private theorem box27029_2_gram32_run : box27029_2_gram31_left.bind (run row27029Orientation.signs 13 0x5240542042b6b2534250325064a9a4b854b353b150b1b431b031) = box27029_2_gram32_run0 :=
  box27029_2_gram32_run0_eq

def box27029_2_gram32 : Tree 12 := .close 13 0x5240542042b6b2534250325064a9a4b854b353b150b1b431b031
private theorem box27029_2_gram32_checked : box27029_2_gram32.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram31_left = true :=
  Tree.checkToFrom_close_eq box27029_2_gram32_run (by decide +kernel)

private def box27029_2_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram31_right.bind (run row27029Orientation.signs 18 0xba53ba4353b1a3b8b3a8a372a3b4a253a3413250a4b873b884b353b150b1b781b431b031))).map Grid.toRows)
private def box27029_2_gram33_run0 : Option (Grid 12) := box27029_2_gram33_run0Rows.map Grid.ofRows
private theorem box27029_2_gram33_run0_eq : (box27029_2_gram31_right.bind (run row27029Orientation.signs 18 0xba53ba4353b1a3b8b3a8a372a3b4a253a3413250a4b873b884b353b150b1b781b431b031)) = box27029_2_gram33_run0 := by decide +kernel

private theorem box27029_2_gram33_run : box27029_2_gram31_right.bind (run row27029Orientation.signs 18 0xba53ba4353b1a3b8b3a8a372a3b4a253a3413250a4b873b884b353b150b1b781b431b031) = box27029_2_gram33_run0 :=
  box27029_2_gram33_run0_eq

def box27029_2_gram33 : Tree 12 := .close 18 0xba53ba4353b1a3b8b3a8a372a3b4a253a3413250a4b873b884b353b150b1b781b431b031
private theorem box27029_2_gram33_checked : box27029_2_gram33.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram31_right = true :=
  Tree.checkToFrom_close_eq box27029_2_gram33_run (by decide +kernel)

def box27029_2_gram31 : Tree 12 := .split 10 0x4231428384b382b3b4313250b41050b1b031b053 1 11 (127298410482845) box27029_2_gram32 box27029_2_gram33
private theorem box27029_2_gram31_checked : box27029_2_gram31.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram29_right = true :=
  Tree.checkToFrom_split_eq box27029_2_gram31_run box27029_2_gram31_left_eq box27029_2_gram31_right_eq box27029_2_gram32_checked box27029_2_gram33_checked

def box27029_2_gram29 : Tree 12 := .split 2 0xa1b5b451 3 11 (-62220975339224) box27029_2_gram30 box27029_2_gram31
private theorem box27029_2_gram29_checked : box27029_2_gram29.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram28_left = true :=
  Tree.checkToFrom_split_eq box27029_2_gram29_run box27029_2_gram29_left_eq box27029_2_gram29_right_eq box27029_2_gram30_checked box27029_2_gram31_checked

private def box27029_2_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram28_right.bind (run row27029Orientation.signs 30 0xba83ba43b3a8a3b4a4b3a341a153a3b8a372b451a2535471a34174317483a481a4b8a17584b3b45173513250541073b871b550b1b781b051b431b031))).map Grid.toRows)
private def box27029_2_gram34_run0 : Option (Grid 12) := box27029_2_gram34_run0Rows.map Grid.ofRows
private theorem box27029_2_gram34_run0_eq : (box27029_2_gram28_right.bind (run row27029Orientation.signs 30 0xba83ba43b3a8a3b4a4b3a341a153a3b8a372b451a2535471a34174317483a481a4b8a17584b3b45173513250541073b871b550b1b781b051b431b031)) = box27029_2_gram34_run0 := by decide +kernel

private theorem box27029_2_gram34_run : box27029_2_gram28_right.bind (run row27029Orientation.signs 30 0xba83ba43b3a8a3b4a4b3a341a153a3b8a372b451a2535471a34174317483a481a4b8a17584b3b45173513250541073b871b550b1b781b051b431b031) = box27029_2_gram34_run0 :=
  box27029_2_gram34_run0_eq

def box27029_2_gram34 : Tree 12 := .close 30 0xba83ba43b3a8a3b4a4b3a341a153a3b8a372b451a2535471a34174317483a481a4b8a17584b3b45173513250541073b871b550b1b781b051b431b031
private theorem box27029_2_gram34_checked : box27029_2_gram34.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram28_right = true :=
  Tree.checkToFrom_close_eq box27029_2_gram34_run (by decide +kernel)

def box27029_2_gram28 : Tree 12 := .split 1 0xa3b5 1 11 (138383807679483) box27029_2_gram29 box27029_2_gram34
private theorem box27029_2_gram28_checked : box27029_2_gram28.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram27_left = true :=
  Tree.checkToFrom_split_eq box27029_2_gram28_run box27029_2_gram28_left_eq box27029_2_gram28_right_eq box27029_2_gram29_checked box27029_2_gram34_checked

private theorem box27029_2_gram35_run : box27029_2_gram27_right.bind (run row27029Orientation.signs 0 0x0) = box27029_2_gram27_right :=
  run_from_zero row27029Orientation.signs 0 box27029_2_gram27_right

private def box27029_2_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram27_right 0 0 1 11 (138383807679483) false).map Grid.toRows)
private def box27029_2_gram35_left : Option (Grid 12) := box27029_2_gram35_leftRows.map Grid.ofRows
private theorem box27029_2_gram35_left_eq : splitChild? row27029Orientation.signs box27029_2_gram27_right 0 0 1 11 (138383807679483) false = box27029_2_gram35_left := by decide +kernel

private def box27029_2_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram27_right 0 0 1 11 (138383807679483) true).map Grid.toRows)
private def box27029_2_gram35_right : Option (Grid 12) := box27029_2_gram35_rightRows.map Grid.ofRows
private theorem box27029_2_gram35_right_eq : splitChild? row27029Orientation.signs box27029_2_gram27_right 0 0 1 11 (138383807679483) true = box27029_2_gram35_right := by decide +kernel

private def box27029_2_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram35_left.bind (run row27029Orientation.signs 4 0x3210b430a1b5b031))).map Grid.toRows)
private def box27029_2_gram36_run0 : Option (Grid 12) := box27029_2_gram36_run0Rows.map Grid.ofRows
private theorem box27029_2_gram36_run0_eq : (box27029_2_gram35_left.bind (run row27029Orientation.signs 4 0x3210b430a1b5b031)) = box27029_2_gram36_run0 := by decide +kernel

private theorem box27029_2_gram36_run : box27029_2_gram35_left.bind (run row27029Orientation.signs 4 0x3210b430a1b5b031) = box27029_2_gram36_run0 :=
  box27029_2_gram36_run0_eq

private def box27029_2_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram36_run0 0 0 3 11 (-31242678395666) false).map Grid.toRows)
private def box27029_2_gram36_left : Option (Grid 12) := box27029_2_gram36_leftRows.map Grid.ofRows
private theorem box27029_2_gram36_left_eq : splitChild? row27029Orientation.signs box27029_2_gram36_run0 0 0 3 11 (-31242678395666) false = box27029_2_gram36_left := by decide +kernel

private def box27029_2_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram36_run0 0 0 3 11 (-31242678395666) true).map Grid.toRows)
private def box27029_2_gram36_right : Option (Grid 12) := box27029_2_gram36_rightRows.map Grid.ofRows
private theorem box27029_2_gram36_right_eq : splitChild? row27029Orientation.signs box27029_2_gram36_run0 0 0 3 11 (-31242678395666) true = box27029_2_gram36_right := by decide +kernel

private def box27029_2_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram36_left.bind (run row27029Orientation.signs 10 0x8271218042838143804384b382b3b25353b1b431))).map Grid.toRows)
private def box27029_2_gram37_run0 : Option (Grid 12) := box27029_2_gram37_run0Rows.map Grid.ofRows
private theorem box27029_2_gram37_run0_eq : (box27029_2_gram36_left.bind (run row27029Orientation.signs 10 0x8271218042838143804384b382b3b25353b1b431)) = box27029_2_gram37_run0 := by decide +kernel

private theorem box27029_2_gram37_run : box27029_2_gram36_left.bind (run row27029Orientation.signs 10 0x8271218042838143804384b382b3b25353b1b431) = box27029_2_gram37_run0 :=
  box27029_2_gram37_run0_eq

private def box27029_2_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram37_run0 0 0 1 11 (127298410482845) false).map Grid.toRows)
private def box27029_2_gram37_left : Option (Grid 12) := box27029_2_gram37_leftRows.map Grid.ofRows
private theorem box27029_2_gram37_left_eq : splitChild? row27029Orientation.signs box27029_2_gram37_run0 0 0 1 11 (127298410482845) false = box27029_2_gram37_left := by decide +kernel

private def box27029_2_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram37_run0 0 0 1 11 (127298410482845) true).map Grid.toRows)
private def box27029_2_gram37_right : Option (Grid 12) := box27029_2_gram37_rightRows.map Grid.ofRows
private theorem box27029_2_gram37_right_eq : splitChild? row27029Orientation.signs box27029_2_gram37_run0 0 0 1 11 (127298410482845) true = box27029_2_gram37_right := by decide +kernel

private def box27029_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram37_left.bind (run row27029Orientation.signs 13 0x542042b6b2534231321064a9a4b854b353b150b1b431b0312180))).map Grid.toRows)
private def box27029_2_gram38_run0 : Option (Grid 12) := box27029_2_gram38_run0Rows.map Grid.ofRows
private theorem box27029_2_gram38_run0_eq : (box27029_2_gram37_left.bind (run row27029Orientation.signs 13 0x542042b6b2534231321064a9a4b854b353b150b1b431b0312180)) = box27029_2_gram38_run0 := by decide +kernel

private theorem box27029_2_gram38_run : box27029_2_gram37_left.bind (run row27029Orientation.signs 13 0x542042b6b2534231321064a9a4b854b353b150b1b431b0312180) = box27029_2_gram38_run0 :=
  box27029_2_gram38_run0_eq

def box27029_2_gram38 : Tree 12 := .close 13 0x542042b6b2534231321064a9a4b854b353b150b1b431b0312180
private theorem box27029_2_gram38_checked : box27029_2_gram38.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram37_left = true :=
  Tree.checkToFrom_close_eq box27029_2_gram38_run (by decide +kernel)

private def box27029_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram37_right.bind (run row27029Orientation.signs 15 0x5240542042b6b2534250325064a9a4b884b354b353b150b1b4314231b031))).map Grid.toRows)
private def box27029_2_gram39_run0 : Option (Grid 12) := box27029_2_gram39_run0Rows.map Grid.ofRows
private theorem box27029_2_gram39_run0_eq : (box27029_2_gram37_right.bind (run row27029Orientation.signs 15 0x5240542042b6b2534250325064a9a4b884b354b353b150b1b4314231b031)) = box27029_2_gram39_run0 := by decide +kernel

private theorem box27029_2_gram39_run : box27029_2_gram37_right.bind (run row27029Orientation.signs 15 0x5240542042b6b2534250325064a9a4b884b354b353b150b1b4314231b031) = box27029_2_gram39_run0 :=
  box27029_2_gram39_run0_eq

def box27029_2_gram39 : Tree 12 := .close 15 0x5240542042b6b2534250325064a9a4b884b354b353b150b1b4314231b031
private theorem box27029_2_gram39_checked : box27029_2_gram39.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram37_right = true :=
  Tree.checkToFrom_close_eq box27029_2_gram39_run (by decide +kernel)

def box27029_2_gram37 : Tree 12 := .split 10 0x8271218042838143804384b382b3b25353b1b431 1 11 (127298410482845) box27029_2_gram38 box27029_2_gram39
private theorem box27029_2_gram37_checked : box27029_2_gram37.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram36_left = true :=
  Tree.checkToFrom_split_eq box27029_2_gram37_run box27029_2_gram37_left_eq box27029_2_gram37_right_eq box27029_2_gram38_checked box27029_2_gram39_checked

private def box27029_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram36_right.bind (run row27029Orientation.signs 32 0xb46242312180321064a942b6a675b26565b364b382b3b25363527621a4802180321063b476b365b364b382b3b253a08263526152a25121806320321065b382b3b253a172a072218063203210a28782b3b25365b160b1a081708161b032802180321080438271a051218063b484b382b380b3b25353b160b150b1b431b031))).map Grid.toRows)
private def box27029_2_gram40_run0 : Option (Grid 12) := box27029_2_gram40_run0Rows.map Grid.ofRows
private theorem box27029_2_gram40_run0_eq : (box27029_2_gram36_right.bind (run row27029Orientation.signs 32 0xb46242312180321064a942b6a675b26565b364b382b3b25363527621a4802180321063b476b365b364b382b3b253a08263526152a25121806320321065b382b3b253a172a072218063203210a28782b3b25365b160b1a081708161b032802180321080438271a051218063b484b382b380b3b25353b160b150b1b431b031)) = box27029_2_gram40_run0 := by decide +kernel

private def box27029_2_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram40_run0.bind (run row27029Orientation.signs 31 0xb46242312180321064a942b6a675b26565b364b382b3b25363527621a4802180321063b476b365b364b382b3b253a08263526152a25121806320321065b3))).map Grid.toRows)
private def box27029_2_gram40_run32 : Option (Grid 12) := box27029_2_gram40_run32Rows.map Grid.ofRows
private theorem box27029_2_gram40_run32_eq : (box27029_2_gram40_run0.bind (run row27029Orientation.signs 31 0xb46242312180321064a942b6a675b26565b364b382b3b25363527621a4802180321063b476b365b364b382b3b253a08263526152a25121806320321065b3)) = box27029_2_gram40_run32 := by decide +kernel

private theorem box27029_2_gram40_run : box27029_2_gram36_right.bind (run row27029Orientation.signs 63 0xb46242312180321064a942b6a675b26565b364b382b3b25363527621a4802180321063b476b365b364b382b3b253a08263526152a25121806320321065b382b3b253a172a072218063203210a28782b3b25365b160b1a081708161b032802180321080438271a051218063b484b382b380b3b25353b160b150b1b431b031) = box27029_2_gram40_run32 :=
  run_from_eq row27029Orientation.signs 32 31 0xb46242312180321064a942b6a675b26565b364b382b3b25363527621a4802180321063b476b365b364b382b3b253a08263526152a25121806320321065b382b3b253a172a072218063203210a28782b3b25365b160b1a081708161b032802180321080438271a051218063b484b382b380b3b25353b160b150b1b431b031 box27029_2_gram40_run0_eq (box27029_2_gram40_run32_eq)

def box27029_2_gram40 : Tree 12 := .close 63 0xb46242312180321064a942b6a675b26565b364b382b3b25363527621a4802180321063b476b365b364b382b3b253a08263526152a25121806320321065b382b3b253a172a072218063203210a28782b3b25365b160b1a081708161b032802180321080438271a051218063b484b382b380b3b25353b160b150b1b431b031
private theorem box27029_2_gram40_checked : box27029_2_gram40.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram36_right = true :=
  Tree.checkToFrom_close_eq box27029_2_gram40_run (by decide +kernel)

def box27029_2_gram36 : Tree 12 := .split 4 0x3210b430a1b5b031 3 11 (-31242678395666) box27029_2_gram37 box27029_2_gram40
private theorem box27029_2_gram36_checked : box27029_2_gram36.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram35_left = true :=
  Tree.checkToFrom_split_eq box27029_2_gram36_run box27029_2_gram36_left_eq box27029_2_gram36_right_eq box27029_2_gram37_checked box27029_2_gram40_checked

private def box27029_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram35_right.bind (run row27029Orientation.signs 19 0x8271b451a05132505410421063b8a175217576b150b1867171b561b5b05350b1b781b051b031))).map Grid.toRows)
private def box27029_2_gram41_run0 : Option (Grid 12) := box27029_2_gram41_run0Rows.map Grid.ofRows
private theorem box27029_2_gram41_run0_eq : (box27029_2_gram35_right.bind (run row27029Orientation.signs 19 0x8271b451a05132505410421063b8a175217576b150b1867171b561b5b05350b1b781b051b031)) = box27029_2_gram41_run0 := by decide +kernel

private theorem box27029_2_gram41_run : box27029_2_gram35_right.bind (run row27029Orientation.signs 19 0x8271b451a05132505410421063b8a175217576b150b1867171b561b5b05350b1b781b051b031) = box27029_2_gram41_run0 :=
  box27029_2_gram41_run0_eq

private def box27029_2_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram41_run0 0 0 3 11 (-31242678395666) false).map Grid.toRows)
private def box27029_2_gram41_left : Option (Grid 12) := box27029_2_gram41_leftRows.map Grid.ofRows
private theorem box27029_2_gram41_left_eq : splitChild? row27029Orientation.signs box27029_2_gram41_run0 0 0 3 11 (-31242678395666) false = box27029_2_gram41_left := by decide +kernel

private def box27029_2_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram41_run0 0 0 3 11 (-31242678395666) true).map Grid.toRows)
private def box27029_2_gram41_right : Option (Grid 12) := box27029_2_gram41_rightRows.map Grid.ofRows
private theorem box27029_2_gram41_right_eq : splitChild? row27029Orientation.signs box27029_2_gram41_run0 0 0 3 11 (-31242678395666) true = box27029_2_gram41_right := by decide +kernel

private def box27029_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram41_left.bind (run row27029Orientation.signs 1 0x73b8))).map Grid.toRows)
private def box27029_2_gram42_run0 : Option (Grid 12) := box27029_2_gram42_run0Rows.map Grid.ofRows
private theorem box27029_2_gram42_run0_eq : (box27029_2_gram41_left.bind (run row27029Orientation.signs 1 0x73b8)) = box27029_2_gram42_run0 := by decide +kernel

private theorem box27029_2_gram42_run : box27029_2_gram41_left.bind (run row27029Orientation.signs 1 0x73b8) = box27029_2_gram42_run0 :=
  box27029_2_gram42_run0_eq

private def box27029_2_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram42_run0 0 0 1 11 (149469204876121) false).map Grid.toRows)
private def box27029_2_gram42_left : Option (Grid 12) := box27029_2_gram42_leftRows.map Grid.ofRows
private theorem box27029_2_gram42_left_eq : splitChild? row27029Orientation.signs box27029_2_gram42_run0 0 0 1 11 (149469204876121) false = box27029_2_gram42_left := by decide +kernel

private def box27029_2_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram42_run0 0 0 1 11 (149469204876121) true).map Grid.toRows)
private def box27029_2_gram42_right : Option (Grid 12) := box27029_2_gram42_rightRows.map Grid.ofRows
private theorem box27029_2_gram42_right_eq : splitChild? row27029Orientation.signs box27029_2_gram42_run0 0 0 1 11 (149469204876121) true = box27029_2_gram42_right := by decide +kernel

private def box27029_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram42_left.bind (run row27029Orientation.signs 32 0xa694a6b3a4b364b3ba53a382a372635264a9a6b365b3a283a3726352a28121806350a3b463b465b382b3b25381438043637265b1a34161b0325064a9a4b884b353b160b150b1b431b031))).map Grid.toRows)
private def box27029_2_gram43_run0 : Option (Grid 12) := box27029_2_gram43_run0Rows.map Grid.ofRows
private theorem box27029_2_gram43_run0_eq : (box27029_2_gram42_left.bind (run row27029Orientation.signs 32 0xa694a6b3a4b364b3ba53a382a372635264a9a6b365b3a283a3726352a28121806350a3b463b465b382b3b25381438043637265b1a34161b0325064a9a4b884b353b160b150b1b431b031)) = box27029_2_gram43_run0 := by decide +kernel

private def box27029_2_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram43_run0.bind (run row27029Orientation.signs 5 0xa694a6b3a4b364b3ba53))).map Grid.toRows)
private def box27029_2_gram43_run32 : Option (Grid 12) := box27029_2_gram43_run32Rows.map Grid.ofRows
private theorem box27029_2_gram43_run32_eq : (box27029_2_gram43_run0.bind (run row27029Orientation.signs 5 0xa694a6b3a4b364b3ba53)) = box27029_2_gram43_run32 := by decide +kernel

private theorem box27029_2_gram43_run : box27029_2_gram42_left.bind (run row27029Orientation.signs 37 0xa694a6b3a4b364b3ba53a382a372635264a9a6b365b3a283a3726352a28121806350a3b463b465b382b3b25381438043637265b1a34161b0325064a9a4b884b353b160b150b1b431b031) = box27029_2_gram43_run32 :=
  run_from_eq row27029Orientation.signs 32 5 0xa694a6b3a4b364b3ba53a382a372635264a9a6b365b3a283a3726352a28121806350a3b463b465b382b3b25381438043637265b1a34161b0325064a9a4b884b353b160b150b1b431b031 box27029_2_gram43_run0_eq (box27029_2_gram43_run32_eq)

def box27029_2_gram43 : Tree 12 := .close 37 0xa694a6b3a4b364b3ba53a382a372635264a9a6b365b3a283a3726352a28121806350a3b463b465b382b3b25381438043637265b1a34161b0325064a9a4b884b353b160b150b1b431b031
private theorem box27029_2_gram43_checked : box27029_2_gram43.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram42_left = true :=
  Tree.checkToFrom_close_eq box27029_2_gram43_run (by decide +kernel)

private def box27029_2_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram42_right.bind (run row27029Orientation.signs 21 0x312032a82175a3b4a372a341a4b8a28771b584b382b3b253b451325073b854b350b1b781b051b431b031))).map Grid.toRows)
private def box27029_2_gram44_run0 : Option (Grid 12) := box27029_2_gram44_run0Rows.map Grid.ofRows
private theorem box27029_2_gram44_run0_eq : (box27029_2_gram42_right.bind (run row27029Orientation.signs 21 0x312032a82175a3b4a372a341a4b8a28771b584b382b3b253b451325073b854b350b1b781b051b431b031)) = box27029_2_gram44_run0 := by decide +kernel

private theorem box27029_2_gram44_run : box27029_2_gram42_right.bind (run row27029Orientation.signs 21 0x312032a82175a3b4a372a341a4b8a28771b584b382b3b253b451325073b854b350b1b781b051b431b031) = box27029_2_gram44_run0 :=
  box27029_2_gram44_run0_eq

def box27029_2_gram44 : Tree 12 := .close 21 0x312032a82175a3b4a372a341a4b8a28771b584b382b3b253b451325073b854b350b1b781b051b431b031
private theorem box27029_2_gram44_checked : box27029_2_gram44.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram42_right = true :=
  Tree.checkToFrom_close_eq box27029_2_gram44_run (by decide +kernel)

def box27029_2_gram42 : Tree 12 := .split 1 0x73b8 1 11 (149469204876121) box27029_2_gram43 box27029_2_gram44
private theorem box27029_2_gram42_checked : box27029_2_gram42.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram41_left = true :=
  Tree.checkToFrom_split_eq box27029_2_gram42_run box27029_2_gram42_left_eq box27029_2_gram42_right_eq box27029_2_gram43_checked box27029_2_gram44_checked

private def box27029_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram41_right.bind (run row27029Orientation.signs 32 0xb294b964b264925454b364b2b46264526542b281b451b25142315421214064a942b6a6b365b3b25365b263727352a3b1a4514231321064a9ba75a6b3b2536372a1727352a3b1b281a451b7212180321052a7a3b4b253a172a2718271a480218032108043a082a072a281708182712180a3b863b873b5a0b484b354b382b380b3b253b431b031))).map Grid.toRows)
private def box27029_2_gram45_run0 : Option (Grid 12) := box27029_2_gram45_run0Rows.map Grid.ofRows
private theorem box27029_2_gram45_run0_eq : (box27029_2_gram41_right.bind (run row27029Orientation.signs 32 0xb294b964b264925454b364b2b46264526542b281b451b25142315421214064a942b6a6b365b3b25365b263727352a3b1a4514231321064a9ba75a6b3b2536372a1727352a3b1b281a451b7212180321052a7a3b4b253a172a2718271a480218032108043a082a072a281708182712180a3b863b873b5a0b484b354b382b380b3b253b431b031)) = box27029_2_gram45_run0 := by decide +kernel

private def box27029_2_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram45_run0.bind (run row27029Orientation.signs 32 0xb294b964b264925454b364b2b46264526542b281b451b25142315421214064a942b6a6b365b3b25365b263727352a3b1a4514231321064a9ba75a6b3b2536372a1727352a3b1))).map Grid.toRows)
private def box27029_2_gram45_run32 : Option (Grid 12) := box27029_2_gram45_run32Rows.map Grid.ofRows
private theorem box27029_2_gram45_run32_eq : (box27029_2_gram45_run0.bind (run row27029Orientation.signs 32 0xb294b964b264925454b364b2b46264526542b281b451b25142315421214064a942b6a6b365b3b25365b263727352a3b1a4514231321064a9ba75a6b3b2536372a1727352a3b1)) = box27029_2_gram45_run32 := by decide +kernel

private def box27029_2_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram45_run32.bind (run row27029Orientation.signs 3 0xb294b964b264))).map Grid.toRows)
private def box27029_2_gram45_run64 : Option (Grid 12) := box27029_2_gram45_run64Rows.map Grid.ofRows
private theorem box27029_2_gram45_run64_eq : (box27029_2_gram45_run32.bind (run row27029Orientation.signs 3 0xb294b964b264)) = box27029_2_gram45_run64 := by decide +kernel

private theorem box27029_2_gram45_run : box27029_2_gram41_right.bind (run row27029Orientation.signs 67 0xb294b964b264925454b364b2b46264526542b281b451b25142315421214064a942b6a6b365b3b25365b263727352a3b1a4514231321064a9ba75a6b3b2536372a1727352a3b1b281a451b7212180321052a7a3b4b253a172a2718271a480218032108043a082a072a281708182712180a3b863b873b5a0b484b354b382b380b3b253b431b031) = box27029_2_gram45_run64 :=
  run_from_eq row27029Orientation.signs 32 35 0xb294b964b264925454b364b2b46264526542b281b451b25142315421214064a942b6a6b365b3b25365b263727352a3b1a4514231321064a9ba75a6b3b2536372a1727352a3b1b281a451b7212180321052a7a3b4b253a172a2718271a480218032108043a082a072a281708182712180a3b863b873b5a0b484b354b382b380b3b253b431b031 box27029_2_gram45_run0_eq (run_from_eq row27029Orientation.signs 32 3 0xb294b964b264925454b364b2b46264526542b281b451b25142315421214064a942b6a6b365b3b25365b263727352a3b1a4514231321064a9ba75a6b3b2536372a1727352a3b1 box27029_2_gram45_run32_eq (box27029_2_gram45_run64_eq))

def box27029_2_gram45 : Tree 12 := .close 67 0xb294b964b264925454b364b2b46264526542b281b451b25142315421214064a942b6a6b365b3b25365b263727352a3b1a4514231321064a9ba75a6b3b2536372a1727352a3b1b281a451b7212180321052a7a3b4b253a172a2718271a480218032108043a082a072a281708182712180a3b863b873b5a0b484b354b382b380b3b253b431b031
private theorem box27029_2_gram45_checked : box27029_2_gram45.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram41_right = true :=
  Tree.checkToFrom_close_eq box27029_2_gram45_run (by decide +kernel)

def box27029_2_gram41 : Tree 12 := .split 19 0x8271b451a05132505410421063b8a175217576b150b1867171b561b5b05350b1b781b051b031 3 11 (-31242678395666) box27029_2_gram42 box27029_2_gram45
private theorem box27029_2_gram41_checked : box27029_2_gram41.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram35_right = true :=
  Tree.checkToFrom_split_eq box27029_2_gram41_run box27029_2_gram41_left_eq box27029_2_gram41_right_eq box27029_2_gram42_checked box27029_2_gram45_checked

def box27029_2_gram35 : Tree 12 := .split 0 0x0 1 11 (138383807679483) box27029_2_gram36 box27029_2_gram41
private theorem box27029_2_gram35_checked : box27029_2_gram35.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram27_right = true :=
  Tree.checkToFrom_split_eq box27029_2_gram35_run box27029_2_gram35_left_eq box27029_2_gram35_right_eq box27029_2_gram36_checked box27029_2_gram41_checked

def box27029_2_gram27 : Tree 12 := .split 2 0xa1b5b051 3 11 (-46731826867445) box27029_2_gram28 box27029_2_gram35
private theorem box27029_2_gram27_checked : box27029_2_gram27.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram26_left = true :=
  Tree.checkToFrom_split_eq box27029_2_gram27_run box27029_2_gram27_left_eq box27029_2_gram27_right_eq box27029_2_gram28_checked box27029_2_gram35_checked

private def box27029_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram26_right.bind (run row27029Orientation.signs 1 0xb781))).map Grid.toRows)
private def box27029_2_gram46_run0 : Option (Grid 12) := box27029_2_gram46_run0Rows.map Grid.ofRows
private theorem box27029_2_gram46_run0_eq : (box27029_2_gram26_right.bind (run row27029Orientation.signs 1 0xb781)) = box27029_2_gram46_run0 := by decide +kernel

private theorem box27029_2_gram46_run : box27029_2_gram26_right.bind (run row27029Orientation.signs 1 0xb781) = box27029_2_gram46_run0 :=
  box27029_2_gram46_run0_eq

private def box27029_2_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram46_run0 0 0 3 11 (-45170134408924) false).map Grid.toRows)
private def box27029_2_gram46_left : Option (Grid 12) := box27029_2_gram46_leftRows.map Grid.ofRows
private theorem box27029_2_gram46_left_eq : splitChild? row27029Orientation.signs box27029_2_gram46_run0 0 0 3 11 (-45170134408924) false = box27029_2_gram46_left := by decide +kernel

private def box27029_2_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram46_run0 0 0 3 11 (-45170134408924) true).map Grid.toRows)
private def box27029_2_gram46_right : Option (Grid 12) := box27029_2_gram46_rightRows.map Grid.ofRows
private theorem box27029_2_gram46_right_eq : splitChild? row27029Orientation.signs box27029_2_gram46_run0 0 0 3 11 (-45170134408924) true = box27029_2_gram46_right := by decide +kernel

private def box27029_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram46_left.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_2_gram47_run0 : Option (Grid 12) := box27029_2_gram47_run0Rows.map Grid.ofRows
private theorem box27029_2_gram47_run0_eq : (box27029_2_gram46_left.bind (run row27029Orientation.signs 1 0xb031)) = box27029_2_gram47_run0 := by decide +kernel

private theorem box27029_2_gram47_run : box27029_2_gram46_left.bind (run row27029Orientation.signs 1 0xb031) = box27029_2_gram47_run0 :=
  box27029_2_gram47_run0_eq

def box27029_2_gram47 : Tree 12 := .close 1 0xb031
private theorem box27029_2_gram47_checked : box27029_2_gram47.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram46_left = true :=
  Tree.checkToFrom_close_eq box27029_2_gram47_run (by decide +kernel)

private theorem box27029_2_gram48_run : box27029_2_gram46_right.bind (run row27029Orientation.signs 0 0x0) = box27029_2_gram46_right :=
  run_from_zero row27029Orientation.signs 0 box27029_2_gram46_right

private def box27029_2_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram46_right 0 0 1 11 (182725396466035) false).map Grid.toRows)
private def box27029_2_gram48_left : Option (Grid 12) := box27029_2_gram48_leftRows.map Grid.ofRows
private theorem box27029_2_gram48_left_eq : splitChild? row27029Orientation.signs box27029_2_gram46_right 0 0 1 11 (182725396466035) false = box27029_2_gram48_left := by decide +kernel

private def box27029_2_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram46_right 0 0 1 11 (182725396466035) true).map Grid.toRows)
private def box27029_2_gram48_right : Option (Grid 12) := box27029_2_gram48_rightRows.map Grid.ofRows
private theorem box27029_2_gram48_right_eq : splitChild? row27029Orientation.signs box27029_2_gram46_right 0 0 1 11 (182725396466035) true = box27029_2_gram48_right := by decide +kernel

private def box27029_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram48_left.bind (run row27029Orientation.signs 29 0xa072a280a0b4a0727032b45173b5a0513250a287a17554b382b3b2538043735250b18271b4513250541071b584b380b3b04350b1b051b431b031))).map Grid.toRows)
private def box27029_2_gram49_run0 : Option (Grid 12) := box27029_2_gram49_run0Rows.map Grid.ofRows
private theorem box27029_2_gram49_run0_eq : (box27029_2_gram48_left.bind (run row27029Orientation.signs 29 0xa072a280a0b4a0727032b45173b5a0513250a287a17554b382b3b2538043735250b18271b4513250541071b584b380b3b04350b1b051b431b031)) = box27029_2_gram49_run0 := by decide +kernel

private theorem box27029_2_gram49_run : box27029_2_gram48_left.bind (run row27029Orientation.signs 29 0xa072a280a0b4a0727032b45173b5a0513250a287a17554b382b3b2538043735250b18271b4513250541071b584b380b3b04350b1b051b431b031) = box27029_2_gram49_run0 :=
  box27029_2_gram49_run0_eq

private def box27029_2_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram49_run0 0 0 3 11 (-30461832166405) false).map Grid.toRows)
private def box27029_2_gram49_left : Option (Grid 12) := box27029_2_gram49_leftRows.map Grid.ofRows
private theorem box27029_2_gram49_left_eq : splitChild? row27029Orientation.signs box27029_2_gram49_run0 0 0 3 11 (-30461832166405) false = box27029_2_gram49_left := by decide +kernel

private def box27029_2_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_2_gram49_run0 0 0 3 11 (-30461832166405) true).map Grid.toRows)
private def box27029_2_gram49_right : Option (Grid 12) := box27029_2_gram49_rightRows.map Grid.ofRows
private theorem box27029_2_gram49_right_eq : splitChild? row27029Orientation.signs box27029_2_gram49_run0 0 0 3 11 (-30461832166405) true = box27029_2_gram49_right := by decide +kernel

private def box27029_2_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram49_left.bind (run row27029Orientation.signs 21 0x32a832a773a5a3b482b3b253a372b451a4b054b0a280325073b8ba75a0b480b3b783b04350b1b431b031))).map Grid.toRows)
private def box27029_2_gram50_run0 : Option (Grid 12) := box27029_2_gram50_run0Rows.map Grid.ofRows
private theorem box27029_2_gram50_run0_eq : (box27029_2_gram49_left.bind (run row27029Orientation.signs 21 0x32a832a773a5a3b482b3b253a372b451a4b054b0a280325073b8ba75a0b480b3b783b04350b1b431b031)) = box27029_2_gram50_run0 := by decide +kernel

private theorem box27029_2_gram50_run : box27029_2_gram49_left.bind (run row27029Orientation.signs 21 0x32a832a773a5a3b482b3b253a372b451a4b054b0a280325073b8ba75a0b480b3b783b04350b1b431b031) = box27029_2_gram50_run0 :=
  box27029_2_gram50_run0_eq

def box27029_2_gram50 : Tree 12 := .close 21 0x32a832a773a5a3b482b3b253a372b451a4b054b0a280325073b8ba75a0b480b3b783b04350b1b431b031
private theorem box27029_2_gram50_checked : box27029_2_gram50.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram49_left = true :=
  Tree.checkToFrom_close_eq box27029_2_gram50_run (by decide +kernel)

private def box27029_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram49_right.bind (run row27029Orientation.signs 18 0xb152b281213032a8a3b5ba75a3b482b3b752b451a480a3b832b854b380b3b283b253b431))).map Grid.toRows)
private def box27029_2_gram51_run0 : Option (Grid 12) := box27029_2_gram51_run0Rows.map Grid.ofRows
private theorem box27029_2_gram51_run0_eq : (box27029_2_gram49_right.bind (run row27029Orientation.signs 18 0xb152b281213032a8a3b5ba75a3b482b3b752b451a480a3b832b854b380b3b283b253b431)) = box27029_2_gram51_run0 := by decide +kernel

private theorem box27029_2_gram51_run : box27029_2_gram49_right.bind (run row27029Orientation.signs 18 0xb152b281213032a8a3b5ba75a3b482b3b752b451a480a3b832b854b380b3b283b253b431) = box27029_2_gram51_run0 :=
  box27029_2_gram51_run0_eq

def box27029_2_gram51 : Tree 12 := .close 18 0xb152b281213032a8a3b5ba75a3b482b3b752b451a480a3b832b854b380b3b283b253b431
private theorem box27029_2_gram51_checked : box27029_2_gram51.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram49_right = true :=
  Tree.checkToFrom_close_eq box27029_2_gram51_run (by decide +kernel)

def box27029_2_gram49 : Tree 12 := .split 29 0xa072a280a0b4a0727032b45173b5a0513250a287a17554b382b3b2538043735250b18271b4513250541071b584b380b3b04350b1b051b431b031 3 11 (-30461832166405) box27029_2_gram50 box27029_2_gram51
private theorem box27029_2_gram49_checked : box27029_2_gram49.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram48_left = true :=
  Tree.checkToFrom_split_eq box27029_2_gram49_run box27029_2_gram49_left_eq box27029_2_gram49_right_eq box27029_2_gram50_checked box27029_2_gram51_checked

private def box27029_2_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_2_gram48_right.bind (run row27029Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27029_2_gram52_run0 : Option (Grid 12) := box27029_2_gram52_run0Rows.map Grid.ofRows
private theorem box27029_2_gram52_run0_eq : (box27029_2_gram48_right.bind (run row27029Orientation.signs 1 0xb031)) = box27029_2_gram52_run0 := by decide +kernel

private theorem box27029_2_gram52_run : box27029_2_gram48_right.bind (run row27029Orientation.signs 1 0xb031) = box27029_2_gram52_run0 :=
  box27029_2_gram52_run0_eq

def box27029_2_gram52 : Tree 12 := .close 1 0xb031
private theorem box27029_2_gram52_checked : box27029_2_gram52.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram48_right = true :=
  Tree.checkToFrom_close_eq box27029_2_gram52_run (by decide +kernel)

def box27029_2_gram48 : Tree 12 := .split 0 0x0 1 11 (182725396466035) box27029_2_gram49 box27029_2_gram52
private theorem box27029_2_gram48_checked : box27029_2_gram48.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram46_right = true :=
  Tree.checkToFrom_split_eq box27029_2_gram48_run box27029_2_gram48_left_eq box27029_2_gram48_right_eq box27029_2_gram49_checked box27029_2_gram52_checked

def box27029_2_gram46 : Tree 12 := .split 1 0xb781 3 11 (-45170134408924) box27029_2_gram47 box27029_2_gram48
private theorem box27029_2_gram46_checked : box27029_2_gram46.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram26_right = true :=
  Tree.checkToFrom_split_eq box27029_2_gram46_run box27029_2_gram46_left_eq box27029_2_gram46_right_eq box27029_2_gram47_checked box27029_2_gram48_checked

def box27029_2_gram26 : Tree 12 := .split 0 0x0 1 11 (160554602072759) box27029_2_gram27 box27029_2_gram46
private theorem box27029_2_gram26_checked : box27029_2_gram26.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram24_right = true :=
  Tree.checkToFrom_split_eq box27029_2_gram26_run box27029_2_gram26_left_eq box27029_2_gram26_right_eq box27029_2_gram27_checked box27029_2_gram46_checked

def box27029_2_gram24 : Tree 12 := .split 3 0x61b5b781b351 3 11 (-77710123811003) box27029_2_gram25 box27029_2_gram26
theorem box27029_2_gram24_checked : box27029_2_gram24.checkToFrom row27029Orientation.signs (fun _ => false) box27029_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27029_2_gram24_run box27029_2_gram24_left_eq box27029_2_gram24_right_eq box27029_2_gram25_checked box27029_2_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
