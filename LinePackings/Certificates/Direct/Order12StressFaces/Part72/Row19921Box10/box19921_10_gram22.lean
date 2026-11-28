module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box10.Bounds

/-! # Gram checks for row 19921 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19921_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram0_right.bind (run row19921Orientation.signs 9 0x605250212130321021532130321021533210))).map Grid.toRows)
private def box19921_10_gram22_run0 : Option (Grid 12) := box19921_10_gram22_run0Rows.map Grid.ofRows
private theorem box19921_10_gram22_run0_eq : (box19921_10_gram0_right.bind (run row19921Orientation.signs 9 0x605250212130321021532130321021533210)) = box19921_10_gram22_run0 := by decide +kernel

private theorem box19921_10_gram22_run : box19921_10_gram0_right.bind (run row19921Orientation.signs 9 0x605250212130321021532130321021533210) = box19921_10_gram22_run0 :=
  box19921_10_gram22_run0_eq

private def box19921_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram22_run0 0 0 1 11 (159994064706491) false).map Grid.toRows)
private def box19921_10_gram22_left : Option (Grid 12) := box19921_10_gram22_leftRows.map Grid.ofRows
private theorem box19921_10_gram22_left_eq : splitChild? row19921Orientation.signs box19921_10_gram22_run0 0 0 1 11 (159994064706491) false = box19921_10_gram22_left := by decide +kernel

private def box19921_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram22_run0 0 0 1 11 (159994064706491) true).map Grid.toRows)
private def box19921_10_gram22_right : Option (Grid 12) := box19921_10_gram22_rightRows.map Grid.ofRows
private theorem box19921_10_gram22_right_eq : splitChild? row19921Orientation.signs box19921_10_gram22_run0 0 0 1 11 (159994064706491) true = box19921_10_gram22_right := by decide +kernel

private theorem box19921_10_gram23_run : box19921_10_gram22_left.bind (run row19921Orientation.signs 0 0x0) = box19921_10_gram22_left :=
  run_from_zero row19921Orientation.signs 0 box19921_10_gram22_left

private def box19921_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram22_left 0 0 3 11 (-85344784943586) false).map Grid.toRows)
private def box19921_10_gram23_left : Option (Grid 12) := box19921_10_gram23_leftRows.map Grid.ofRows
private theorem box19921_10_gram23_left_eq : splitChild? row19921Orientation.signs box19921_10_gram22_left 0 0 3 11 (-85344784943586) false = box19921_10_gram23_left := by decide +kernel

private def box19921_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram22_left 0 0 3 11 (-85344784943586) true).map Grid.toRows)
private def box19921_10_gram23_right : Option (Grid 12) := box19921_10_gram23_rightRows.map Grid.ofRows
private theorem box19921_10_gram23_right_eq : splitChild? row19921Orientation.signs box19921_10_gram22_left 0 0 3 11 (-85344784943586) true = box19921_10_gram23_right := by decide +kernel

private def box19921_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram23_left.bind (run row19921Orientation.signs 11 0x8073615287b365b27081b3a781b3a3b7b3a7a3b787b3))).map Grid.toRows)
private def box19921_10_gram24_run0 : Option (Grid 12) := box19921_10_gram24_run0Rows.map Grid.ofRows
private theorem box19921_10_gram24_run0_eq : (box19921_10_gram23_left.bind (run row19921Orientation.signs 11 0x8073615287b365b27081b3a781b3a3b7b3a7a3b787b3)) = box19921_10_gram24_run0 := by decide +kernel

private theorem box19921_10_gram24_run : box19921_10_gram23_left.bind (run row19921Orientation.signs 11 0x8073615287b365b27081b3a781b3a3b7b3a7a3b787b3) = box19921_10_gram24_run0 :=
  box19921_10_gram24_run0_eq

private def box19921_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram24_run0 0 0 1 11 (137396007066117) false).map Grid.toRows)
private def box19921_10_gram24_left : Option (Grid 12) := box19921_10_gram24_leftRows.map Grid.ofRows
private theorem box19921_10_gram24_left_eq : splitChild? row19921Orientation.signs box19921_10_gram24_run0 0 0 1 11 (137396007066117) false = box19921_10_gram24_left := by decide +kernel

private def box19921_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram24_run0 0 0 1 11 (137396007066117) true).map Grid.toRows)
private def box19921_10_gram24_right : Option (Grid 12) := box19921_10_gram24_rightRows.map Grid.ofRows
private theorem box19921_10_gram24_right_eq : splitChild? row19921Orientation.signs box19921_10_gram24_run0 0 0 1 11 (137396007066117) true = box19921_10_gram24_right := by decide +kernel

private theorem box19921_10_gram25_run : box19921_10_gram24_left.bind (run row19921Orientation.signs 0 0x0) = box19921_10_gram24_left :=
  run_from_zero row19921Orientation.signs 0 box19921_10_gram24_left

private def box19921_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram24_left 0 0 1 11 (126096978245930) false).map Grid.toRows)
private def box19921_10_gram25_left : Option (Grid 12) := box19921_10_gram25_leftRows.map Grid.ofRows
private theorem box19921_10_gram25_left_eq : splitChild? row19921Orientation.signs box19921_10_gram24_left 0 0 1 11 (126096978245930) false = box19921_10_gram25_left := by decide +kernel

private def box19921_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram24_left 0 0 1 11 (126096978245930) true).map Grid.toRows)
private def box19921_10_gram25_right : Option (Grid 12) := box19921_10_gram25_rightRows.map Grid.ofRows
private theorem box19921_10_gram25_right_eq : splitChild? row19921Orientation.signs box19921_10_gram24_left 0 0 1 11 (126096978245930) true = box19921_10_gram25_right := by decide +kernel

private def box19921_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram25_left.bind (run row19921Orientation.signs 8 0x61a464b0b480a1b3605250b1b051b031))).map Grid.toRows)
private def box19921_10_gram26_run0 : Option (Grid 12) := box19921_10_gram26_run0Rows.map Grid.ofRows
private theorem box19921_10_gram26_run0_eq : (box19921_10_gram25_left.bind (run row19921Orientation.signs 8 0x61a464b0b480a1b3605250b1b051b031)) = box19921_10_gram26_run0 := by decide +kernel

private theorem box19921_10_gram26_run : box19921_10_gram25_left.bind (run row19921Orientation.signs 8 0x61a464b0b480a1b3605250b1b051b031) = box19921_10_gram26_run0 :=
  box19921_10_gram26_run0_eq

private def box19921_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram26_run0 0 0 3 11 (-94756939977111) false).map Grid.toRows)
private def box19921_10_gram26_left : Option (Grid 12) := box19921_10_gram26_leftRows.map Grid.ofRows
private theorem box19921_10_gram26_left_eq : splitChild? row19921Orientation.signs box19921_10_gram26_run0 0 0 3 11 (-94756939977111) false = box19921_10_gram26_left := by decide +kernel

private def box19921_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram26_run0 0 0 3 11 (-94756939977111) true).map Grid.toRows)
private def box19921_10_gram26_right : Option (Grid 12) := box19921_10_gram26_rightRows.map Grid.ofRows
private theorem box19921_10_gram26_right_eq : splitChild? row19921Orientation.signs box19921_10_gram26_run0 0 0 3 11 (-94756939977111) true = box19921_10_gram26_right := by decide +kernel

private def box19921_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram26_left.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_10_gram27_run0 : Option (Grid 12) := box19921_10_gram27_run0Rows.map Grid.ofRows
private theorem box19921_10_gram27_run0_eq : (box19921_10_gram26_left.bind (run row19921Orientation.signs 1 0xb031)) = box19921_10_gram27_run0 := by decide +kernel

private theorem box19921_10_gram27_run : box19921_10_gram26_left.bind (run row19921Orientation.signs 1 0xb031) = box19921_10_gram27_run0 :=
  box19921_10_gram27_run0_eq

def box19921_10_gram27 : Tree 12 := .close 1 0xb031
private theorem box19921_10_gram27_checked : box19921_10_gram27.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box19921_10_gram27_run (by decide +kernel)

private def box19921_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram26_right.bind (run row19921Orientation.signs 32 0xb1a4b4212130b420321042a6217472b3a263b253a25363b172402130321021b642a661a472b3a263b253a25363b264b163b1b4a142312130321043a561a4a5b3a1b3215361b264b061b0618021306120321086b9a3b721b581b370b3b253605253b160b150b1b031))).map Grid.toRows)
private def box19921_10_gram28_run0 : Option (Grid 12) := box19921_10_gram28_run0Rows.map Grid.ofRows
private theorem box19921_10_gram28_run0_eq : (box19921_10_gram26_right.bind (run row19921Orientation.signs 32 0xb1a4b4212130b420321042a6217472b3a263b253a25363b172402130321021b642a661a472b3a263b253a25363b264b163b1b4a142312130321043a561a4a5b3a1b3215361b264b061b0618021306120321086b9a3b721b581b370b3b253605253b160b150b1b031)) = box19921_10_gram28_run0 := by decide +kernel

private def box19921_10_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram28_run0.bind (run row19921Orientation.signs 20 0xb1a4b4212130b420321042a6217472b3a263b253a25363b172402130321021b642a661a472b3a263))).map Grid.toRows)
private def box19921_10_gram28_run32 : Option (Grid 12) := box19921_10_gram28_run32Rows.map Grid.ofRows
private theorem box19921_10_gram28_run32_eq : (box19921_10_gram28_run0.bind (run row19921Orientation.signs 20 0xb1a4b4212130b420321042a6217472b3a263b253a25363b172402130321021b642a661a472b3a263)) = box19921_10_gram28_run32 := by decide +kernel

private theorem box19921_10_gram28_run : box19921_10_gram26_right.bind (run row19921Orientation.signs 52 0xb1a4b4212130b420321042a6217472b3a263b253a25363b172402130321021b642a661a472b3a263b253a25363b264b163b1b4a142312130321043a561a4a5b3a1b3215361b264b061b0618021306120321086b9a3b721b581b370b3b253605253b160b150b1b031) = box19921_10_gram28_run32 :=
  run_from_eq row19921Orientation.signs 32 20 0xb1a4b4212130b420321042a6217472b3a263b253a25363b172402130321021b642a661a472b3a263b253a25363b264b163b1b4a142312130321043a561a4a5b3a1b3215361b264b061b0618021306120321086b9a3b721b581b370b3b253605253b160b150b1b031 box19921_10_gram28_run0_eq (box19921_10_gram28_run32_eq)

def box19921_10_gram28 : Tree 12 := .close 52 0xb1a4b4212130b420321042a6217472b3a263b253a25363b172402130321021b642a661a472b3a263b253a25363b264b163b1b4a142312130321043a561a4a5b3a1b3215361b264b061b0618021306120321086b9a3b721b581b370b3b253605253b160b150b1b031
private theorem box19921_10_gram28_checked : box19921_10_gram28.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box19921_10_gram28_run (by decide +kernel)

def box19921_10_gram26 : Tree 12 := .split 8 0x61a464b0b480a1b3605250b1b051b031 3 11 (-94756939977111) box19921_10_gram27 box19921_10_gram28
private theorem box19921_10_gram26_checked : box19921_10_gram26.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram25_left = true :=
  Tree.checkToFrom_split_eq box19921_10_gram26_run box19921_10_gram26_left_eq box19921_10_gram26_right_eq box19921_10_gram27_checked box19921_10_gram28_checked

private def box19921_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram25_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_10_gram29_run0 : Option (Grid 12) := box19921_10_gram29_run0Rows.map Grid.ofRows
private theorem box19921_10_gram29_run0_eq : (box19921_10_gram25_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_10_gram29_run0 := by decide +kernel

private theorem box19921_10_gram29_run : box19921_10_gram25_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_10_gram29_run0 :=
  box19921_10_gram29_run0_eq

def box19921_10_gram29 : Tree 12 := .close 1 0xb031
private theorem box19921_10_gram29_checked : box19921_10_gram29.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box19921_10_gram29_run (by decide +kernel)

def box19921_10_gram25 : Tree 12 := .split 0 0x0 1 11 (126096978245930) box19921_10_gram26 box19921_10_gram29
private theorem box19921_10_gram25_checked : box19921_10_gram25.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box19921_10_gram25_run box19921_10_gram25_left_eq box19921_10_gram25_right_eq box19921_10_gram26_checked box19921_10_gram29_checked

private def box19921_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram24_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_10_gram30_run0 : Option (Grid 12) := box19921_10_gram30_run0Rows.map Grid.ofRows
private theorem box19921_10_gram30_run0_eq : (box19921_10_gram24_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_10_gram30_run0 := by decide +kernel

private theorem box19921_10_gram30_run : box19921_10_gram24_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_10_gram30_run0 :=
  box19921_10_gram30_run0_eq

def box19921_10_gram30 : Tree 12 := .close 1 0xb031
private theorem box19921_10_gram30_checked : box19921_10_gram30.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box19921_10_gram30_run (by decide +kernel)

def box19921_10_gram24 : Tree 12 := .split 11 0x8073615287b365b27081b3a781b3a3b7b3a7a3b787b3 1 11 (137396007066117) box19921_10_gram25 box19921_10_gram30
private theorem box19921_10_gram24_checked : box19921_10_gram24.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box19921_10_gram24_run box19921_10_gram24_left_eq box19921_10_gram24_right_eq box19921_10_gram25_checked box19921_10_gram30_checked

private def box19921_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram23_right.bind (run row19921Orientation.signs 17 0x65b2615285a372a3b253a25365b2a05186b963b8b3a8a3b7a175a8b387b3a5b3b083))).map Grid.toRows)
private def box19921_10_gram31_run0 : Option (Grid 12) := box19921_10_gram31_run0Rows.map Grid.ofRows
private theorem box19921_10_gram31_run0_eq : (box19921_10_gram23_right.bind (run row19921Orientation.signs 17 0x65b2615285a372a3b253a25365b2a05186b963b8b3a8a3b7a175a8b387b3a5b3b083)) = box19921_10_gram31_run0 := by decide +kernel

private theorem box19921_10_gram31_run : box19921_10_gram23_right.bind (run row19921Orientation.signs 17 0x65b2615285a372a3b253a25365b2a05186b963b8b3a8a3b7a175a8b387b3a5b3b083) = box19921_10_gram31_run0 :=
  box19921_10_gram31_run0_eq

private def box19921_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram31_run0 0 0 1 11 (137396007066117) false).map Grid.toRows)
private def box19921_10_gram31_left : Option (Grid 12) := box19921_10_gram31_leftRows.map Grid.ofRows
private theorem box19921_10_gram31_left_eq : splitChild? row19921Orientation.signs box19921_10_gram31_run0 0 0 1 11 (137396007066117) false = box19921_10_gram31_left := by decide +kernel

private def box19921_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram31_run0 0 0 1 11 (137396007066117) true).map Grid.toRows)
private def box19921_10_gram31_right : Option (Grid 12) := box19921_10_gram31_rightRows.map Grid.ofRows
private theorem box19921_10_gram31_right_eq : splitChild? row19921Orientation.signs box19921_10_gram31_run0 0 0 1 11 (137396007066117) true = box19921_10_gram31_right := by decide +kernel

private def box19921_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram31_left.bind (run row19921Orientation.signs 3 0x70b860b2b051))).map Grid.toRows)
private def box19921_10_gram32_run0 : Option (Grid 12) := box19921_10_gram32_run0Rows.map Grid.ofRows
private theorem box19921_10_gram32_run0_eq : (box19921_10_gram31_left.bind (run row19921Orientation.signs 3 0x70b860b2b051)) = box19921_10_gram32_run0 := by decide +kernel

private theorem box19921_10_gram32_run : box19921_10_gram31_left.bind (run row19921Orientation.signs 3 0x70b860b2b051) = box19921_10_gram32_run0 :=
  box19921_10_gram32_run0_eq

private def box19921_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram32_run0 0 0 3 11 (-71003378229074) false).map Grid.toRows)
private def box19921_10_gram32_left : Option (Grid 12) := box19921_10_gram32_leftRows.map Grid.ofRows
private theorem box19921_10_gram32_left_eq : splitChild? row19921Orientation.signs box19921_10_gram32_run0 0 0 3 11 (-71003378229074) false = box19921_10_gram32_left := by decide +kernel

private def box19921_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram32_run0 0 0 3 11 (-71003378229074) true).map Grid.toRows)
private def box19921_10_gram32_right : Option (Grid 12) := box19921_10_gram32_rightRows.map Grid.ofRows
private theorem box19921_10_gram32_right_eq : splitChild? row19921Orientation.signs box19921_10_gram32_run0 0 0 3 11 (-71003378229074) true = box19921_10_gram32_right := by decide +kernel

private def box19921_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram32_left.bind (run row19921Orientation.signs 2 0x63b2a3b7))).map Grid.toRows)
private def box19921_10_gram33_run0 : Option (Grid 12) := box19921_10_gram33_run0Rows.map Grid.ofRows
private theorem box19921_10_gram33_run0_eq : (box19921_10_gram32_left.bind (run row19921Orientation.signs 2 0x63b2a3b7)) = box19921_10_gram33_run0 := by decide +kernel

private theorem box19921_10_gram33_run : box19921_10_gram32_left.bind (run row19921Orientation.signs 2 0x63b2a3b7) = box19921_10_gram33_run0 :=
  box19921_10_gram33_run0_eq

private def box19921_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram33_run0 0 0 1 11 (126096978245930) false).map Grid.toRows)
private def box19921_10_gram33_left : Option (Grid 12) := box19921_10_gram33_leftRows.map Grid.ofRows
private theorem box19921_10_gram33_left_eq : splitChild? row19921Orientation.signs box19921_10_gram33_run0 0 0 1 11 (126096978245930) false = box19921_10_gram33_left := by decide +kernel

private def box19921_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram33_run0 0 0 1 11 (126096978245930) true).map Grid.toRows)
private def box19921_10_gram33_right : Option (Grid 12) := box19921_10_gram33_rightRows.map Grid.ofRows
private theorem box19921_10_gram33_right_eq : splitChild? row19921Orientation.signs box19921_10_gram33_run0 0 0 1 11 (126096978245930) true = box19921_10_gram33_right := by decide +kernel

private def box19921_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram33_left.bind (run row19921Orientation.signs 14 0x617272b376a363b22130321021b5b25364b021303210a1b521b5b051))).map Grid.toRows)
private def box19921_10_gram34_run0 : Option (Grid 12) := box19921_10_gram34_run0Rows.map Grid.ofRows
private theorem box19921_10_gram34_run0_eq : (box19921_10_gram33_left.bind (run row19921Orientation.signs 14 0x617272b376a363b22130321021b5b25364b021303210a1b521b5b051)) = box19921_10_gram34_run0 := by decide +kernel

private theorem box19921_10_gram34_run : box19921_10_gram33_left.bind (run row19921Orientation.signs 14 0x617272b376a363b22130321021b5b25364b021303210a1b521b5b051) = box19921_10_gram34_run0 :=
  box19921_10_gram34_run0_eq

private def box19921_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram34_run0 0 0 3 11 (-78174081586330) false).map Grid.toRows)
private def box19921_10_gram34_left : Option (Grid 12) := box19921_10_gram34_leftRows.map Grid.ofRows
private theorem box19921_10_gram34_left_eq : splitChild? row19921Orientation.signs box19921_10_gram34_run0 0 0 3 11 (-78174081586330) false = box19921_10_gram34_left := by decide +kernel

private def box19921_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram34_run0 0 0 3 11 (-78174081586330) true).map Grid.toRows)
private def box19921_10_gram34_right : Option (Grid 12) := box19921_10_gram34_rightRows.map Grid.ofRows
private theorem box19921_10_gram34_right_eq : splitChild? row19921Orientation.signs box19921_10_gram34_run0 0 0 3 11 (-78174081586330) true = box19921_10_gram34_right := by decide +kernel

private def box19921_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram34_left.bind (run row19921Orientation.signs 32 0x743272413241423143212130321074ba43ba42a62174a2b372b3b261b4212130321042a661a42174a2b372b3b253a25361b264b1b26142312130b420321021b642a661a4a2b3b253a25361b264b1b261b4802130321021b661a4a1b38073b25364b1a3b7a1b561a487b3a5b3a1b370b3b07361b2))).map Grid.toRows)
private def box19921_10_gram35_run0 : Option (Grid 12) := box19921_10_gram35_run0Rows.map Grid.ofRows
private theorem box19921_10_gram35_run0_eq : (box19921_10_gram34_left.bind (run row19921Orientation.signs 32 0x743272413241423143212130321074ba43ba42a62174a2b372b3b261b4212130321042a661a42174a2b372b3b253a25361b264b1b26142312130b420321021b642a661a4a2b3b253a25361b264b1b261b4802130321021b661a4a1b38073b25364b1a3b7a1b561a487b3a5b3a1b370b3b07361b2)) = box19921_10_gram35_run0 := by decide +kernel

private def box19921_10_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram35_run0.bind (run row19921Orientation.signs 26 0x743272413241423143212130321074ba43ba42a62174a2b372b3b261b4212130321042a661a42174a2b372b3b253a25361b264b1))).map Grid.toRows)
private def box19921_10_gram35_run32 : Option (Grid 12) := box19921_10_gram35_run32Rows.map Grid.ofRows
private theorem box19921_10_gram35_run32_eq : (box19921_10_gram35_run0.bind (run row19921Orientation.signs 26 0x743272413241423143212130321074ba43ba42a62174a2b372b3b261b4212130321042a661a42174a2b372b3b253a25361b264b1)) = box19921_10_gram35_run32 := by decide +kernel

private theorem box19921_10_gram35_run : box19921_10_gram34_left.bind (run row19921Orientation.signs 58 0x743272413241423143212130321074ba43ba42a62174a2b372b3b261b4212130321042a661a42174a2b372b3b253a25361b264b1b26142312130b420321021b642a661a4a2b3b253a25361b264b1b261b4802130321021b661a4a1b38073b25364b1a3b7a1b561a487b3a5b3a1b370b3b07361b2) = box19921_10_gram35_run32 :=
  run_from_eq row19921Orientation.signs 32 26 0x743272413241423143212130321074ba43ba42a62174a2b372b3b261b4212130321042a661a42174a2b372b3b253a25361b264b1b26142312130b420321021b642a661a4a2b3b253a25361b264b1b261b4802130321021b661a4a1b38073b25364b1a3b7a1b561a487b3a5b3a1b370b3b07361b2 box19921_10_gram35_run0_eq (box19921_10_gram35_run32_eq)

def box19921_10_gram35 : Tree 12 := .close 58 0x743272413241423143212130321074ba43ba42a62174a2b372b3b261b4212130321042a661a42174a2b372b3b253a25361b264b1b26142312130b420321021b642a661a4a2b3b253a25361b264b1b261b4802130321021b661a4a1b38073b25364b1a3b7a1b561a487b3a5b3a1b370b3b07361b2
private theorem box19921_10_gram35_checked : box19921_10_gram35.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box19921_10_gram35_run (by decide +kernel)

private def box19921_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram34_right.bind (run row19921Orientation.signs 32 0x40a3a04340626042603264b160814231403143212130321043ba86b9b4a884b72174b9414231b4212130b420321042a6a2b372b3b253a25363b264b1b4802130b420321042a621b561a4a8b3a2b3a1738073b253a25361b264b1b48021303210a3b7a1b581b521b561a487b3a5b385b3a1b3a0b370b3b073b25361b2))).map Grid.toRows)
private def box19921_10_gram36_run0 : Option (Grid 12) := box19921_10_gram36_run0Rows.map Grid.ofRows
private theorem box19921_10_gram36_run0_eq : (box19921_10_gram34_right.bind (run row19921Orientation.signs 32 0x40a3a04340626042603264b160814231403143212130321043ba86b9b4a884b72174b9414231b4212130b420321042a6a2b372b3b253a25363b264b1b4802130b420321042a621b561a4a8b3a2b3a1738073b253a25361b264b1b48021303210a3b7a1b581b521b561a487b3a5b385b3a1b3a0b370b3b073b25361b2)) = box19921_10_gram36_run0 := by decide +kernel

private def box19921_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram36_run0.bind (run row19921Orientation.signs 30 0x40a3a04340626042603264b160814231403143212130321043ba86b9b4a884b72174b9414231b4212130b420321042a6a2b372b3b253a25363b264b1))).map Grid.toRows)
private def box19921_10_gram36_run32 : Option (Grid 12) := box19921_10_gram36_run32Rows.map Grid.ofRows
private theorem box19921_10_gram36_run32_eq : (box19921_10_gram36_run0.bind (run row19921Orientation.signs 30 0x40a3a04340626042603264b160814231403143212130321043ba86b9b4a884b72174b9414231b4212130b420321042a6a2b372b3b253a25363b264b1)) = box19921_10_gram36_run32 := by decide +kernel

private theorem box19921_10_gram36_run : box19921_10_gram34_right.bind (run row19921Orientation.signs 62 0x40a3a04340626042603264b160814231403143212130321043ba86b9b4a884b72174b9414231b4212130b420321042a6a2b372b3b253a25363b264b1b4802130b420321042a621b561a4a8b3a2b3a1738073b253a25361b264b1b48021303210a3b7a1b581b521b561a487b3a5b385b3a1b3a0b370b3b073b25361b2) = box19921_10_gram36_run32 :=
  run_from_eq row19921Orientation.signs 32 30 0x40a3a04340626042603264b160814231403143212130321043ba86b9b4a884b72174b9414231b4212130b420321042a6a2b372b3b253a25363b264b1b4802130b420321042a621b561a4a8b3a2b3a1738073b253a25361b264b1b48021303210a3b7a1b581b521b561a487b3a5b385b3a1b3a0b370b3b073b25361b2 box19921_10_gram36_run0_eq (box19921_10_gram36_run32_eq)

def box19921_10_gram36 : Tree 12 := .close 62 0x40a3a04340626042603264b160814231403143212130321043ba86b9b4a884b72174b9414231b4212130b420321042a6a2b372b3b253a25363b264b1b4802130b420321042a621b561a4a8b3a2b3a1738073b253a25361b264b1b48021303210a3b7a1b581b521b561a487b3a5b385b3a1b3a0b370b3b073b25361b2
private theorem box19921_10_gram36_checked : box19921_10_gram36.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box19921_10_gram36_run (by decide +kernel)

def box19921_10_gram34 : Tree 12 := .split 14 0x617272b376a363b22130321021b5b25364b021303210a1b521b5b051 3 11 (-78174081586330) box19921_10_gram35 box19921_10_gram36
private theorem box19921_10_gram34_checked : box19921_10_gram34.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram33_left = true :=
  Tree.checkToFrom_split_eq box19921_10_gram34_run box19921_10_gram34_left_eq box19921_10_gram34_right_eq box19921_10_gram35_checked box19921_10_gram36_checked

private def box19921_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram33_right.bind (run row19921Orientation.signs 26 0x2130321021b661a4b25361b264b12130321061a461b264b0b4806180a1b5a5b3a1b381b361b3b253215360b253b1b471b051b031))).map Grid.toRows)
private def box19921_10_gram37_run0 : Option (Grid 12) := box19921_10_gram37_run0Rows.map Grid.ofRows
private theorem box19921_10_gram37_run0_eq : (box19921_10_gram33_right.bind (run row19921Orientation.signs 26 0x2130321021b661a4b25361b264b12130321061a461b264b0b4806180a1b5a5b3a1b381b361b3b253215360b253b1b471b051b031)) = box19921_10_gram37_run0 := by decide +kernel

private theorem box19921_10_gram37_run : box19921_10_gram33_right.bind (run row19921Orientation.signs 26 0x2130321021b661a4b25361b264b12130321061a461b264b0b4806180a1b5a5b3a1b381b361b3b253215360b253b1b471b051b031) = box19921_10_gram37_run0 :=
  box19921_10_gram37_run0_eq

private def box19921_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram37_run0 0 0 3 11 (-78174081586330) false).map Grid.toRows)
private def box19921_10_gram37_left : Option (Grid 12) := box19921_10_gram37_leftRows.map Grid.ofRows
private theorem box19921_10_gram37_left_eq : splitChild? row19921Orientation.signs box19921_10_gram37_run0 0 0 3 11 (-78174081586330) false = box19921_10_gram37_left := by decide +kernel

private def box19921_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram37_run0 0 0 3 11 (-78174081586330) true).map Grid.toRows)
private def box19921_10_gram37_right : Option (Grid 12) := box19921_10_gram37_rightRows.map Grid.ofRows
private theorem box19921_10_gram37_right_eq : splitChild? row19921Orientation.signs box19921_10_gram37_run0 0 0 3 11 (-78174081586330) true = box19921_10_gram37_right := by decide +kernel

private def box19921_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram37_left.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_10_gram38_run0 : Option (Grid 12) := box19921_10_gram38_run0Rows.map Grid.ofRows
private theorem box19921_10_gram38_run0_eq : (box19921_10_gram37_left.bind (run row19921Orientation.signs 1 0xb031)) = box19921_10_gram38_run0 := by decide +kernel

private theorem box19921_10_gram38_run : box19921_10_gram37_left.bind (run row19921Orientation.signs 1 0xb031) = box19921_10_gram38_run0 :=
  box19921_10_gram38_run0_eq

def box19921_10_gram38 : Tree 12 := .close 1 0xb031
private theorem box19921_10_gram38_checked : box19921_10_gram38.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram37_left = true :=
  Tree.checkToFrom_close_eq box19921_10_gram38_run (by decide +kernel)

private def box19921_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram37_right.bind (run row19921Orientation.signs 27 0xb65265b1b261b6212130321021b661a4a1b3b25361b264b121303210a3b721b6a1b561a4a5b3a1b3b25361b264b153b132b021303210))).map Grid.toRows)
private def box19921_10_gram39_run0 : Option (Grid 12) := box19921_10_gram39_run0Rows.map Grid.ofRows
private theorem box19921_10_gram39_run0_eq : (box19921_10_gram37_right.bind (run row19921Orientation.signs 27 0xb65265b1b261b6212130321021b661a4a1b3b25361b264b121303210a3b721b6a1b561a4a5b3a1b3b25361b264b153b132b021303210)) = box19921_10_gram39_run0 := by decide +kernel

private theorem box19921_10_gram39_run : box19921_10_gram37_right.bind (run row19921Orientation.signs 27 0xb65265b1b261b6212130321021b661a4a1b3b25361b264b121303210a3b721b6a1b561a4a5b3a1b3b25361b264b153b132b021303210) = box19921_10_gram39_run0 :=
  box19921_10_gram39_run0_eq

def box19921_10_gram39 : Tree 12 := .close 27 0xb65265b1b261b6212130321021b661a4a1b3b25361b264b121303210a3b721b6a1b561a4a5b3a1b3b25361b264b153b132b021303210
private theorem box19921_10_gram39_checked : box19921_10_gram39.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram37_right = true :=
  Tree.checkToFrom_close_eq box19921_10_gram39_run (by decide +kernel)

def box19921_10_gram37 : Tree 12 := .split 26 0x2130321021b661a4b25361b264b12130321061a461b264b0b4806180a1b5a5b3a1b381b361b3b253215360b253b1b471b051b031 3 11 (-78174081586330) box19921_10_gram38 box19921_10_gram39
private theorem box19921_10_gram37_checked : box19921_10_gram37.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram33_right = true :=
  Tree.checkToFrom_split_eq box19921_10_gram37_run box19921_10_gram37_left_eq box19921_10_gram37_right_eq box19921_10_gram38_checked box19921_10_gram39_checked

def box19921_10_gram33 : Tree 12 := .split 2 0x63b2a3b7 1 11 (126096978245930) box19921_10_gram34 box19921_10_gram37
private theorem box19921_10_gram33_checked : box19921_10_gram33.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram32_left = true :=
  Tree.checkToFrom_split_eq box19921_10_gram33_run box19921_10_gram33_left_eq box19921_10_gram33_right_eq box19921_10_gram34_checked box19921_10_gram37_checked

private def box19921_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram32_right.bind (run row19921Orientation.signs 32 0xb162b261b6212130321021b661a4b25361b264b02130321021b6a1b561a4a5b3a173b25361b260b2615264b021303210a3b8b4a8b3a8a8b784b7a1b521b587b3a5b3b083b253))).map Grid.toRows)
private def box19921_10_gram40_run0 : Option (Grid 12) := box19921_10_gram40_run0Rows.map Grid.ofRows
private theorem box19921_10_gram40_run0_eq : (box19921_10_gram32_right.bind (run row19921Orientation.signs 32 0xb162b261b6212130321021b661a4b25361b264b02130321021b6a1b561a4a5b3a173b25361b260b2615264b021303210a3b8b4a8b3a8a8b784b7a1b521b587b3a5b3b083b253)) = box19921_10_gram40_run0 := by decide +kernel

private def box19921_10_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram40_run0.bind (run row19921Orientation.signs 3 0xb162b261b621))).map Grid.toRows)
private def box19921_10_gram40_run32 : Option (Grid 12) := box19921_10_gram40_run32Rows.map Grid.ofRows
private theorem box19921_10_gram40_run32_eq : (box19921_10_gram40_run0.bind (run row19921Orientation.signs 3 0xb162b261b621)) = box19921_10_gram40_run32 := by decide +kernel

private theorem box19921_10_gram40_run : box19921_10_gram32_right.bind (run row19921Orientation.signs 35 0xb162b261b6212130321021b661a4b25361b264b02130321021b6a1b561a4a5b3a173b25361b260b2615264b021303210a3b8b4a8b3a8a8b784b7a1b521b587b3a5b3b083b253) = box19921_10_gram40_run32 :=
  run_from_eq row19921Orientation.signs 32 3 0xb162b261b6212130321021b661a4b25361b264b02130321021b6a1b561a4a5b3a173b25361b260b2615264b021303210a3b8b4a8b3a8a8b784b7a1b521b587b3a5b3b083b253 box19921_10_gram40_run0_eq (box19921_10_gram40_run32_eq)

def box19921_10_gram40 : Tree 12 := .close 35 0xb162b261b6212130321021b661a4b25361b264b02130321021b6a1b561a4a5b3a173b25361b260b2615264b021303210a3b8b4a8b3a8a8b784b7a1b521b587b3a5b3b083b253
private theorem box19921_10_gram40_checked : box19921_10_gram40.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box19921_10_gram40_run (by decide +kernel)

def box19921_10_gram32 : Tree 12 := .split 3 0x70b860b2b051 3 11 (-71003378229074) box19921_10_gram33 box19921_10_gram40
private theorem box19921_10_gram32_checked : box19921_10_gram32.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box19921_10_gram32_run box19921_10_gram32_left_eq box19921_10_gram32_right_eq box19921_10_gram33_checked box19921_10_gram40_checked

private def box19921_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram31_right.bind (run row19921Orientation.signs 30 0x21b661a4b25360b264b02130321021b6b25360b2321021b6b2532130321021b6b253321021b661a461b264b0618060b2b081a1b8a1b781b5b471b051))).map Grid.toRows)
private def box19921_10_gram41_run0 : Option (Grid 12) := box19921_10_gram41_run0Rows.map Grid.ofRows
private theorem box19921_10_gram41_run0_eq : (box19921_10_gram31_right.bind (run row19921Orientation.signs 30 0x21b661a4b25360b264b02130321021b6b25360b2321021b6b2532130321021b6b253321021b661a461b264b0618060b2b081a1b8a1b781b5b471b051)) = box19921_10_gram41_run0 := by decide +kernel

private theorem box19921_10_gram41_run : box19921_10_gram31_right.bind (run row19921Orientation.signs 30 0x21b661a4b25360b264b02130321021b6b25360b2321021b6b2532130321021b6b253321021b661a461b264b0618060b2b081a1b8a1b781b5b471b051) = box19921_10_gram41_run0 :=
  box19921_10_gram41_run0_eq

private def box19921_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram41_run0 0 0 3 11 (-71003378229074) false).map Grid.toRows)
private def box19921_10_gram41_left : Option (Grid 12) := box19921_10_gram41_leftRows.map Grid.ofRows
private theorem box19921_10_gram41_left_eq : splitChild? row19921Orientation.signs box19921_10_gram41_run0 0 0 3 11 (-71003378229074) false = box19921_10_gram41_left := by decide +kernel

private def box19921_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_10_gram41_run0 0 0 3 11 (-71003378229074) true).map Grid.toRows)
private def box19921_10_gram41_right : Option (Grid 12) := box19921_10_gram41_rightRows.map Grid.ofRows
private theorem box19921_10_gram41_right_eq : splitChild? row19921Orientation.signs box19921_10_gram41_run0 0 0 3 11 (-71003378229074) true = box19921_10_gram41_right := by decide +kernel

private def box19921_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram41_left.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_10_gram42_run0 : Option (Grid 12) := box19921_10_gram42_run0Rows.map Grid.ofRows
private theorem box19921_10_gram42_run0_eq : (box19921_10_gram41_left.bind (run row19921Orientation.signs 1 0xb031)) = box19921_10_gram42_run0 := by decide +kernel

private theorem box19921_10_gram42_run : box19921_10_gram41_left.bind (run row19921Orientation.signs 1 0xb031) = box19921_10_gram42_run0 :=
  box19921_10_gram42_run0_eq

def box19921_10_gram42 : Tree 12 := .close 1 0xb031
private theorem box19921_10_gram42_checked : box19921_10_gram42.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box19921_10_gram42_run (by decide +kernel)

private def box19921_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram41_right.bind (run row19921Orientation.signs 32 0xb16561a4a1b3b6a365a3a15363b2653264b163b153b1b4a13210a3b8a1b8b3a8a8b7a3b7b38721b681b5a17561a487b3a5b385b3b25363b261b264b021303210))).map Grid.toRows)
private def box19921_10_gram43_run0 : Option (Grid 12) := box19921_10_gram43_run0Rows.map Grid.ofRows
private theorem box19921_10_gram43_run0_eq : (box19921_10_gram41_right.bind (run row19921Orientation.signs 32 0xb16561a4a1b3b6a365a3a15363b2653264b163b153b1b4a13210a3b8a1b8b3a8a8b7a3b7b38721b681b5a17561a487b3a5b385b3b25363b261b264b021303210)) = box19921_10_gram43_run0 := by decide +kernel

private theorem box19921_10_gram43_run : box19921_10_gram41_right.bind (run row19921Orientation.signs 32 0xb16561a4a1b3b6a365a3a15363b2653264b163b153b1b4a13210a3b8a1b8b3a8a8b7a3b7b38721b681b5a17561a487b3a5b385b3b25363b261b264b021303210) = box19921_10_gram43_run0 :=
  box19921_10_gram43_run0_eq

def box19921_10_gram43 : Tree 12 := .close 32 0xb16561a4a1b3b6a365a3a15363b2653264b163b153b1b4a13210a3b8a1b8b3a8a8b7a3b7b38721b681b5a17561a487b3a5b385b3b25363b261b264b021303210
private theorem box19921_10_gram43_checked : box19921_10_gram43.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram41_right = true :=
  Tree.checkToFrom_close_eq box19921_10_gram43_run (by decide +kernel)

def box19921_10_gram41 : Tree 12 := .split 30 0x21b661a4b25360b264b02130321021b6b25360b2321021b6b2532130321021b6b253321021b661a461b264b0618060b2b081a1b8a1b781b5b471b051 3 11 (-71003378229074) box19921_10_gram42 box19921_10_gram43
private theorem box19921_10_gram41_checked : box19921_10_gram41.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box19921_10_gram41_run box19921_10_gram41_left_eq box19921_10_gram41_right_eq box19921_10_gram42_checked box19921_10_gram43_checked

def box19921_10_gram31 : Tree 12 := .split 17 0x65b2615285a372a3b253a25365b2a05186b963b8b3a8a3b7a175a8b387b3a5b3b083 1 11 (137396007066117) box19921_10_gram32 box19921_10_gram41
private theorem box19921_10_gram31_checked : box19921_10_gram31.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram23_right = true :=
  Tree.checkToFrom_split_eq box19921_10_gram31_run box19921_10_gram31_left_eq box19921_10_gram31_right_eq box19921_10_gram32_checked box19921_10_gram41_checked

def box19921_10_gram23 : Tree 12 := .split 0 0x0 3 11 (-85344784943586) box19921_10_gram24 box19921_10_gram31
private theorem box19921_10_gram23_checked : box19921_10_gram23.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box19921_10_gram23_run box19921_10_gram23_left_eq box19921_10_gram23_right_eq box19921_10_gram24_checked box19921_10_gram31_checked

private def box19921_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_10_gram22_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_10_gram44_run0 : Option (Grid 12) := box19921_10_gram44_run0Rows.map Grid.ofRows
private theorem box19921_10_gram44_run0_eq : (box19921_10_gram22_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_10_gram44_run0 := by decide +kernel

private theorem box19921_10_gram44_run : box19921_10_gram22_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_10_gram44_run0 :=
  box19921_10_gram44_run0_eq

def box19921_10_gram44 : Tree 12 := .close 1 0xb031
private theorem box19921_10_gram44_checked : box19921_10_gram44.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box19921_10_gram44_run (by decide +kernel)

def box19921_10_gram22 : Tree 12 := .split 9 0x605250212130321021532130321021533210 1 11 (159994064706491) box19921_10_gram23 box19921_10_gram44
theorem box19921_10_gram22_checked : box19921_10_gram22.checkToFrom row19921Orientation.signs (fun _ => false) box19921_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box19921_10_gram22_run box19921_10_gram22_left_eq box19921_10_gram22_right_eq box19921_10_gram23_checked box19921_10_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
