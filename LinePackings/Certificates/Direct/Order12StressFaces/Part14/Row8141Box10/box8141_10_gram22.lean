module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box10.Bounds

/-! # Gram checks for row 8141 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8141_10_gram22_run : box8141_10_gram0_right.bind (run row8141Orientation.signs 0 0x0) = box8141_10_gram0_right :=
  run_from_zero row8141Orientation.signs 0 box8141_10_gram0_right

private def box8141_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram0_right 0 0 1 7 (75579399951320) false).map Grid.toRows)
private def box8141_10_gram22_left : Option (Grid 12) := box8141_10_gram22_leftRows.map Grid.ofRows
private theorem box8141_10_gram22_left_eq : splitChild? row8141Orientation.signs box8141_10_gram0_right 0 0 1 7 (75579399951320) false = box8141_10_gram22_left := by decide +kernel

private def box8141_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram0_right 0 0 1 7 (75579399951320) true).map Grid.toRows)
private def box8141_10_gram22_right : Option (Grid 12) := box8141_10_gram22_rightRows.map Grid.ofRows
private theorem box8141_10_gram22_right_eq : splitChild? row8141Orientation.signs box8141_10_gram0_right 0 0 1 7 (75579399951320) true = box8141_10_gram22_right := by decide +kernel

private def box8141_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram22_left.bind (run row8141Orientation.signs 2 0x76b93210))).map Grid.toRows)
private def box8141_10_gram23_run0 : Option (Grid 12) := box8141_10_gram23_run0Rows.map Grid.ofRows
private theorem box8141_10_gram23_run0_eq : (box8141_10_gram22_left.bind (run row8141Orientation.signs 2 0x76b93210)) = box8141_10_gram23_run0 := by decide +kernel

private theorem box8141_10_gram23_run : box8141_10_gram22_left.bind (run row8141Orientation.signs 2 0x76b93210) = box8141_10_gram23_run0 :=
  box8141_10_gram23_run0_eq

private def box8141_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram23_run0 0 0 1 9 (163461928847026) false).map Grid.toRows)
private def box8141_10_gram23_left : Option (Grid 12) := box8141_10_gram23_leftRows.map Grid.ofRows
private theorem box8141_10_gram23_left_eq : splitChild? row8141Orientation.signs box8141_10_gram23_run0 0 0 1 9 (163461928847026) false = box8141_10_gram23_left := by decide +kernel

private def box8141_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram23_run0 0 0 1 9 (163461928847026) true).map Grid.toRows)
private def box8141_10_gram23_right : Option (Grid 12) := box8141_10_gram23_rightRows.map Grid.ofRows
private theorem box8141_10_gram23_right_eq : splitChild? row8141Orientation.signs box8141_10_gram23_run0 0 0 1 9 (163461928847026) true = box8141_10_gram23_right := by decide +kernel

private theorem box8141_10_gram24_run : box8141_10_gram23_left.bind (run row8141Orientation.signs 0 0x0) = box8141_10_gram23_left :=
  run_from_zero row8141Orientation.signs 0 box8141_10_gram23_left

private def box8141_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram23_left 0 0 1 7 (49992559407785) false).map Grid.toRows)
private def box8141_10_gram24_left : Option (Grid 12) := box8141_10_gram24_leftRows.map Grid.ofRows
private theorem box8141_10_gram24_left_eq : splitChild? row8141Orientation.signs box8141_10_gram23_left 0 0 1 7 (49992559407785) false = box8141_10_gram24_left := by decide +kernel

private def box8141_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram23_left 0 0 1 7 (49992559407785) true).map Grid.toRows)
private def box8141_10_gram24_right : Option (Grid 12) := box8141_10_gram24_rightRows.map Grid.ofRows
private theorem box8141_10_gram24_right_eq : splitChild? row8141Orientation.signs box8141_10_gram23_left 0 0 1 7 (49992559407785) true = box8141_10_gram24_right := by decide +kernel

private theorem box8141_10_gram25_run : box8141_10_gram24_left.bind (run row8141Orientation.signs 0 0x0) = box8141_10_gram24_left :=
  run_from_zero row8141Orientation.signs 0 box8141_10_gram24_left

private def box8141_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram24_left 0 0 1 9 (142430569760651) false).map Grid.toRows)
private def box8141_10_gram25_left : Option (Grid 12) := box8141_10_gram25_leftRows.map Grid.ofRows
private theorem box8141_10_gram25_left_eq : splitChild? row8141Orientation.signs box8141_10_gram24_left 0 0 1 9 (142430569760651) false = box8141_10_gram25_left := by decide +kernel

private def box8141_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram24_left 0 0 1 9 (142430569760651) true).map Grid.toRows)
private def box8141_10_gram25_right : Option (Grid 12) := box8141_10_gram25_rightRows.map Grid.ofRows
private theorem box8141_10_gram25_right_eq : splitChild? row8141Orientation.signs box8141_10_gram24_left 0 0 1 9 (142430569760651) true = box8141_10_gram25_right := by decide +kernel

private def box8141_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram25_left.bind (run row8141Orientation.signs 1 0xb194))).map Grid.toRows)
private def box8141_10_gram26_run0 : Option (Grid 12) := box8141_10_gram26_run0Rows.map Grid.ofRows
private theorem box8141_10_gram26_run0_eq : (box8141_10_gram25_left.bind (run row8141Orientation.signs 1 0xb194)) = box8141_10_gram26_run0 := by decide +kernel

private theorem box8141_10_gram26_run : box8141_10_gram25_left.bind (run row8141Orientation.signs 1 0xb194) = box8141_10_gram26_run0 :=
  box8141_10_gram26_run0_eq

private def box8141_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram26_run0 0 0 1 7 (37199139136017) false).map Grid.toRows)
private def box8141_10_gram26_left : Option (Grid 12) := box8141_10_gram26_leftRows.map Grid.ofRows
private theorem box8141_10_gram26_left_eq : splitChild? row8141Orientation.signs box8141_10_gram26_run0 0 0 1 7 (37199139136017) false = box8141_10_gram26_left := by decide +kernel

private def box8141_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram26_run0 0 0 1 7 (37199139136017) true).map Grid.toRows)
private def box8141_10_gram26_right : Option (Grid 12) := box8141_10_gram26_rightRows.map Grid.ofRows
private theorem box8141_10_gram26_right_eq : splitChild? row8141Orientation.signs box8141_10_gram26_run0 0 0 1 7 (37199139136017) true = box8141_10_gram26_right := by decide +kernel

private def box8141_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram26_left.bind (run row8141Orientation.signs 12 0x97b6769196b7967176b996b7967176b996b796b176b1b197))).map Grid.toRows)
private def box8141_10_gram27_run0 : Option (Grid 12) := box8141_10_gram27_run0Rows.map Grid.ofRows
private theorem box8141_10_gram27_run0_eq : (box8141_10_gram26_left.bind (run row8141Orientation.signs 12 0x97b6769196b7967176b996b7967176b996b796b176b1b197)) = box8141_10_gram27_run0 := by decide +kernel

private theorem box8141_10_gram27_run : box8141_10_gram26_left.bind (run row8141Orientation.signs 12 0x97b6769196b7967176b996b7967176b996b796b176b1b197) = box8141_10_gram27_run0 :=
  box8141_10_gram27_run0_eq

def box8141_10_gram27 : Tree 12 := .close 12 0x97b6769196b7967176b996b7967176b996b796b176b1b197
private theorem box8141_10_gram27_checked : box8141_10_gram27.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box8141_10_gram27_run (by decide +kernel)

private def box8141_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram26_right.bind (run row8141Orientation.signs 13 0x96b7b2a5a28576b182b6b276b173b37276b17240b19740717031))).map Grid.toRows)
private def box8141_10_gram28_run0 : Option (Grid 12) := box8141_10_gram28_run0Rows.map Grid.ofRows
private theorem box8141_10_gram28_run0_eq : (box8141_10_gram26_right.bind (run row8141Orientation.signs 13 0x96b7b2a5a28576b182b6b276b173b37276b17240b19740717031)) = box8141_10_gram28_run0 := by decide +kernel

private theorem box8141_10_gram28_run : box8141_10_gram26_right.bind (run row8141Orientation.signs 13 0x96b7b2a5a28576b182b6b276b173b37276b17240b19740717031) = box8141_10_gram28_run0 :=
  box8141_10_gram28_run0_eq

private def box8141_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram28_run0 0 0 1 9 (131914890217464) false).map Grid.toRows)
private def box8141_10_gram28_left : Option (Grid 12) := box8141_10_gram28_leftRows.map Grid.ofRows
private theorem box8141_10_gram28_left_eq : splitChild? row8141Orientation.signs box8141_10_gram28_run0 0 0 1 9 (131914890217464) false = box8141_10_gram28_left := by decide +kernel

private def box8141_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram28_run0 0 0 1 9 (131914890217464) true).map Grid.toRows)
private def box8141_10_gram28_right : Option (Grid 12) := box8141_10_gram28_rightRows.map Grid.ofRows
private theorem box8141_10_gram28_right_eq : splitChild? row8141Orientation.signs box8141_10_gram28_run0 0 0 1 9 (131914890217464) true = box8141_10_gram28_right := by decide +kernel

private def box8141_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram28_left.bind (run row8141Orientation.signs 30 0x7621217076b996b772b6b2a56194967176b9a2b896b7a297b27682766194876476b196719240724076b9b19772b696746174b173b372749190719041))).map Grid.toRows)
private def box8141_10_gram29_run0 : Option (Grid 12) := box8141_10_gram29_run0Rows.map Grid.ofRows
private theorem box8141_10_gram29_run0_eq : (box8141_10_gram28_left.bind (run row8141Orientation.signs 30 0x7621217076b996b772b6b2a56194967176b9a2b896b7a297b27682766194876476b196719240724076b9b19772b696746174b173b372749190719041)) = box8141_10_gram29_run0 := by decide +kernel

private theorem box8141_10_gram29_run : box8141_10_gram28_left.bind (run row8141Orientation.signs 30 0x7621217076b996b772b6b2a56194967176b9a2b896b7a297b27682766194876476b196719240724076b9b19772b696746174b173b372749190719041) = box8141_10_gram29_run0 :=
  box8141_10_gram29_run0_eq

def box8141_10_gram29 : Tree 12 := .close 30 0x7621217076b996b772b6b2a56194967176b9a2b896b7a297b27682766194876476b196719240724076b9b19772b696746174b173b372749190719041
private theorem box8141_10_gram29_checked : box8141_10_gram29.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box8141_10_gram29_run (by decide +kernel)

private def box8141_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram28_right.bind (run row8141Orientation.signs 32 0x72b6b2a5a2959264ba529671427121707240a9b874a8b59896b7a29772b6b2a592a56194986487b976b9a9b8a2b896b7b27682b5b2a5a285986476b19671724096b782b6b276617496b176b140717240b197b194b4927491))).map Grid.toRows)
private def box8141_10_gram30_run0 : Option (Grid 12) := box8141_10_gram30_run0Rows.map Grid.ofRows
private theorem box8141_10_gram30_run0_eq : (box8141_10_gram28_right.bind (run row8141Orientation.signs 32 0x72b6b2a5a2959264ba529671427121707240a9b874a8b59896b7a29772b6b2a592a56194986487b976b9a9b8a2b896b7b27682b5b2a5a285986476b19671724096b782b6b276617496b176b140717240b197b194b4927491)) = box8141_10_gram30_run0 := by decide +kernel

private def box8141_10_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram30_run0.bind (run row8141Orientation.signs 12 0x72b6b2a5a2959264ba529671427121707240a9b874a8b598))).map Grid.toRows)
private def box8141_10_gram30_run32 : Option (Grid 12) := box8141_10_gram30_run32Rows.map Grid.ofRows
private theorem box8141_10_gram30_run32_eq : (box8141_10_gram30_run0.bind (run row8141Orientation.signs 12 0x72b6b2a5a2959264ba529671427121707240a9b874a8b598)) = box8141_10_gram30_run32 := by decide +kernel

private theorem box8141_10_gram30_run : box8141_10_gram28_right.bind (run row8141Orientation.signs 44 0x72b6b2a5a2959264ba529671427121707240a9b874a8b59896b7a29772b6b2a592a56194986487b976b9a9b8a2b896b7b27682b5b2a5a285986476b19671724096b782b6b276617496b176b140717240b197b194b4927491) = box8141_10_gram30_run32 :=
  run_from_eq row8141Orientation.signs 32 12 0x72b6b2a5a2959264ba529671427121707240a9b874a8b59896b7a29772b6b2a592a56194986487b976b9a9b8a2b896b7b27682b5b2a5a285986476b19671724096b782b6b276617496b176b140717240b197b194b4927491 box8141_10_gram30_run0_eq (box8141_10_gram30_run32_eq)

def box8141_10_gram30 : Tree 12 := .close 44 0x72b6b2a5a2959264ba529671427121707240a9b874a8b59896b7a29772b6b2a592a56194986487b976b9a9b8a2b896b7b27682b5b2a5a285986476b19671724096b782b6b276617496b176b140717240b197b194b4927491
private theorem box8141_10_gram30_checked : box8141_10_gram30.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box8141_10_gram30_run (by decide +kernel)

def box8141_10_gram28 : Tree 12 := .split 13 0x96b7b2a5a28576b182b6b276b173b37276b17240b19740717031 1 9 (131914890217464) box8141_10_gram29 box8141_10_gram30
private theorem box8141_10_gram28_checked : box8141_10_gram28.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram26_right = true :=
  Tree.checkToFrom_split_eq box8141_10_gram28_run box8141_10_gram28_left_eq box8141_10_gram28_right_eq box8141_10_gram29_checked box8141_10_gram30_checked

def box8141_10_gram26 : Tree 12 := .split 1 0xb194 1 7 (37199139136017) box8141_10_gram27 box8141_10_gram28
private theorem box8141_10_gram26_checked : box8141_10_gram26.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram25_left = true :=
  Tree.checkToFrom_split_eq box8141_10_gram26_run box8141_10_gram26_left_eq box8141_10_gram26_right_eq box8141_10_gram27_checked box8141_10_gram28_checked

private theorem box8141_10_gram31_run : box8141_10_gram25_right.bind (run row8141Orientation.signs 0 0x0) = box8141_10_gram25_right :=
  run_from_zero row8141Orientation.signs 0 box8141_10_gram25_right

private def box8141_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram25_right 0 0 1 7 (37199139136017) false).map Grid.toRows)
private def box8141_10_gram31_left : Option (Grid 12) := box8141_10_gram31_leftRows.map Grid.ofRows
private theorem box8141_10_gram31_left_eq : splitChild? row8141Orientation.signs box8141_10_gram25_right 0 0 1 7 (37199139136017) false = box8141_10_gram31_left := by decide +kernel

private def box8141_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram25_right 0 0 1 7 (37199139136017) true).map Grid.toRows)
private def box8141_10_gram31_right : Option (Grid 12) := box8141_10_gram31_rightRows.map Grid.ofRows
private theorem box8141_10_gram31_right_eq : splitChild? row8141Orientation.signs box8141_10_gram25_right 0 0 1 7 (37199139136017) true = box8141_10_gram31_right := by decide +kernel

private def box8141_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram31_left.bind (run row8141Orientation.signs 1 0x7031))).map Grid.toRows)
private def box8141_10_gram32_run0 : Option (Grid 12) := box8141_10_gram32_run0Rows.map Grid.ofRows
private theorem box8141_10_gram32_run0_eq : (box8141_10_gram31_left.bind (run row8141Orientation.signs 1 0x7031)) = box8141_10_gram32_run0 := by decide +kernel

private theorem box8141_10_gram32_run : box8141_10_gram31_left.bind (run row8141Orientation.signs 1 0x7031) = box8141_10_gram32_run0 :=
  box8141_10_gram32_run0_eq

private def box8141_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram32_run0 0 0 1 9 (152946249303838) false).map Grid.toRows)
private def box8141_10_gram32_left : Option (Grid 12) := box8141_10_gram32_leftRows.map Grid.ofRows
private theorem box8141_10_gram32_left_eq : splitChild? row8141Orientation.signs box8141_10_gram32_run0 0 0 1 9 (152946249303838) false = box8141_10_gram32_left := by decide +kernel

private def box8141_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram32_run0 0 0 1 9 (152946249303838) true).map Grid.toRows)
private def box8141_10_gram32_right : Option (Grid 12) := box8141_10_gram32_rightRows.map Grid.ofRows
private theorem box8141_10_gram32_right_eq : splitChild? row8141Orientation.signs box8141_10_gram32_run0 0 0 1 9 (152946249303838) true = box8141_10_gram32_right := by decide +kernel

private def box8141_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram32_left.bind (run row8141Orientation.signs 32 0xb276b2a5a2959263637276b1ba71a2717261632121306320321076b9a9b872b621b6b2a5b194a184617498648164a2b1967176b9a1b874a8b59896b7b4968196b276a1b561949864816476b196717261213085ba87b976b9b598519896b76194986476b196713240431096b76174607476b14371407151b9b197b1947491))).map Grid.toRows)
private def box8141_10_gram33_run0 : Option (Grid 12) := box8141_10_gram33_run0Rows.map Grid.ofRows
private theorem box8141_10_gram33_run0_eq : (box8141_10_gram32_left.bind (run row8141Orientation.signs 32 0xb276b2a5a2959263637276b1ba71a2717261632121306320321076b9a9b872b621b6b2a5b194a184617498648164a2b1967176b9a1b874a8b59896b7b4968196b276a1b561949864816476b196717261213085ba87b976b9b598519896b76194986476b196713240431096b76174607476b14371407151b9b197b1947491)) = box8141_10_gram33_run0 := by decide +kernel

private def box8141_10_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram33_run0.bind (run row8141Orientation.signs 31 0xb276b2a5a2959263637276b1ba71a2717261632121306320321076b9a9b872b621b6b2a5b194a184617498648164a2b1967176b9a1b874a8b59896b7b496))).map Grid.toRows)
private def box8141_10_gram33_run32 : Option (Grid 12) := box8141_10_gram33_run32Rows.map Grid.ofRows
private theorem box8141_10_gram33_run32_eq : (box8141_10_gram33_run0.bind (run row8141Orientation.signs 31 0xb276b2a5a2959263637276b1ba71a2717261632121306320321076b9a9b872b621b6b2a5b194a184617498648164a2b1967176b9a1b874a8b59896b7b496)) = box8141_10_gram33_run32 := by decide +kernel

private theorem box8141_10_gram33_run : box8141_10_gram32_left.bind (run row8141Orientation.signs 63 0xb276b2a5a2959263637276b1ba71a2717261632121306320321076b9a9b872b621b6b2a5b194a184617498648164a2b1967176b9a1b874a8b59896b7b4968196b276a1b561949864816476b196717261213085ba87b976b9b598519896b76194986476b196713240431096b76174607476b14371407151b9b197b1947491) = box8141_10_gram33_run32 :=
  run_from_eq row8141Orientation.signs 32 31 0xb276b2a5a2959263637276b1ba71a2717261632121306320321076b9a9b872b621b6b2a5b194a184617498648164a2b1967176b9a1b874a8b59896b7b4968196b276a1b561949864816476b196717261213085ba87b976b9b598519896b76194986476b196713240431096b76174607476b14371407151b9b197b1947491 box8141_10_gram33_run0_eq (box8141_10_gram33_run32_eq)

def box8141_10_gram33 : Tree 12 := .close 63 0xb276b2a5a2959263637276b1ba71a2717261632121306320321076b9a9b872b621b6b2a5b194a184617498648164a2b1967176b9a1b874a8b59896b7b4968196b276a1b561949864816476b196717261213085ba87b976b9b598519896b76194986476b196713240431096b76174607476b14371407151b9b197b1947491
private theorem box8141_10_gram33_checked : box8141_10_gram33.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box8141_10_gram33_run (by decide +kernel)

private def box8141_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram32_right.bind (run row8141Orientation.signs 31 0xa486b194a684b496a486a671a1b551989864816451b896b76174816476b1b19481746174876476b1b471b194617476b1b471b194b49696b776b1b197b194))).map Grid.toRows)
private def box8141_10_gram34_run0 : Option (Grid 12) := box8141_10_gram34_run0Rows.map Grid.ofRows
private theorem box8141_10_gram34_run0_eq : (box8141_10_gram32_right.bind (run row8141Orientation.signs 31 0xa486b194a684b496a486a671a1b551989864816451b896b76174816476b1b19481746174876476b1b471b194617476b1b471b194b49696b776b1b197b194)) = box8141_10_gram34_run0 := by decide +kernel

private theorem box8141_10_gram34_run : box8141_10_gram32_right.bind (run row8141Orientation.signs 31 0xa486b194a684b496a486a671a1b551989864816451b896b76174816476b1b19481746174876476b1b471b194617476b1b471b194b49696b776b1b197b194) = box8141_10_gram34_run0 :=
  box8141_10_gram34_run0_eq

private def box8141_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram34_run0 0 0 1 7 (30802429000133) false).map Grid.toRows)
private def box8141_10_gram34_left : Option (Grid 12) := box8141_10_gram34_leftRows.map Grid.ofRows
private theorem box8141_10_gram34_left_eq : splitChild? row8141Orientation.signs box8141_10_gram34_run0 0 0 1 7 (30802429000133) false = box8141_10_gram34_left := by decide +kernel

private def box8141_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram34_run0 0 0 1 7 (30802429000133) true).map Grid.toRows)
private def box8141_10_gram34_right : Option (Grid 12) := box8141_10_gram34_rightRows.map Grid.ofRows
private theorem box8141_10_gram34_right_eq : splitChild? row8141Orientation.signs box8141_10_gram34_run0 0 0 1 7 (30802429000133) true = box8141_10_gram34_right := by decide +kernel

private def box8141_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram34_left.bind (run row8141Orientation.signs 8 0x64a8a671a1b8b19781966174a17376b1))).map Grid.toRows)
private def box8141_10_gram35_run0 : Option (Grid 12) := box8141_10_gram35_run0Rows.map Grid.ofRows
private theorem box8141_10_gram35_run0_eq : (box8141_10_gram34_left.bind (run row8141Orientation.signs 8 0x64a8a671a1b8b19781966174a17376b1)) = box8141_10_gram35_run0 := by decide +kernel

private theorem box8141_10_gram35_run : box8141_10_gram34_left.bind (run row8141Orientation.signs 8 0x64a8a671a1b8b19781966174a17376b1) = box8141_10_gram35_run0 :=
  box8141_10_gram35_run0_eq

def box8141_10_gram35 : Tree 12 := .close 8 0x64a8a671a1b8b19781966174a17376b1
private theorem box8141_10_gram35_checked : box8141_10_gram35.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box8141_10_gram35_run (by decide +kernel)

private def box8141_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram34_right.bind (run row8141Orientation.signs 17 0x64a8a671a1b88196a1b5b194a174816476b1b47196b7b197a486a684617476b1a671))).map Grid.toRows)
private def box8141_10_gram36_run0 : Option (Grid 12) := box8141_10_gram36_run0Rows.map Grid.ofRows
private theorem box8141_10_gram36_run0_eq : (box8141_10_gram34_right.bind (run row8141Orientation.signs 17 0x64a8a671a1b88196a1b5b194a174816476b1b47196b7b197a486a684617476b1a671)) = box8141_10_gram36_run0 := by decide +kernel

private theorem box8141_10_gram36_run : box8141_10_gram34_right.bind (run row8141Orientation.signs 17 0x64a8a671a1b88196a1b5b194a174816476b1b47196b7b197a486a684617476b1a671) = box8141_10_gram36_run0 :=
  box8141_10_gram36_run0_eq

def box8141_10_gram36 : Tree 12 := .close 17 0x64a8a671a1b88196a1b5b194a174816476b1b47196b7b197a486a684617476b1a671
private theorem box8141_10_gram36_checked : box8141_10_gram36.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box8141_10_gram36_run (by decide +kernel)

def box8141_10_gram34 : Tree 12 := .split 31 0xa486b194a684b496a486a671a1b551989864816451b896b76174816476b1b19481746174876476b1b471b194617476b1b471b194b49696b776b1b197b194 1 7 (30802429000133) box8141_10_gram35 box8141_10_gram36
private theorem box8141_10_gram34_checked : box8141_10_gram34.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram32_right = true :=
  Tree.checkToFrom_split_eq box8141_10_gram34_run box8141_10_gram34_left_eq box8141_10_gram34_right_eq box8141_10_gram35_checked box8141_10_gram36_checked

def box8141_10_gram32 : Tree 12 := .split 1 0x7031 1 9 (152946249303838) box8141_10_gram33 box8141_10_gram34
private theorem box8141_10_gram32_checked : box8141_10_gram32.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box8141_10_gram32_run box8141_10_gram32_left_eq box8141_10_gram32_right_eq box8141_10_gram33_checked box8141_10_gram34_checked

private def box8141_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram31_right.bind (run row8141Orientation.signs 12 0xb2a5a28582b6b27676b1b19472403240b197437140717031))).map Grid.toRows)
private def box8141_10_gram37_run0 : Option (Grid 12) := box8141_10_gram37_run0Rows.map Grid.ofRows
private theorem box8141_10_gram37_run0_eq : (box8141_10_gram31_right.bind (run row8141Orientation.signs 12 0xb2a5a28582b6b27676b1b19472403240b197437140717031)) = box8141_10_gram37_run0 := by decide +kernel

private theorem box8141_10_gram37_run : box8141_10_gram31_right.bind (run row8141Orientation.signs 12 0xb2a5a28582b6b27676b1b19472403240b197437140717031) = box8141_10_gram37_run0 :=
  box8141_10_gram37_run0_eq

private def box8141_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram37_run0 0 0 1 9 (152946249303838) false).map Grid.toRows)
private def box8141_10_gram37_left : Option (Grid 12) := box8141_10_gram37_leftRows.map Grid.ofRows
private theorem box8141_10_gram37_left_eq : splitChild? row8141Orientation.signs box8141_10_gram37_run0 0 0 1 9 (152946249303838) false = box8141_10_gram37_left := by decide +kernel

private def box8141_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram37_run0 0 0 1 9 (152946249303838) true).map Grid.toRows)
private def box8141_10_gram37_right : Option (Grid 12) := box8141_10_gram37_rightRows.map Grid.ofRows
private theorem box8141_10_gram37_right_eq : splitChild? row8141Orientation.signs box8141_10_gram37_run0 0 0 1 9 (152946249303838) true = box8141_10_gram37_right := by decide +kernel

private def box8141_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram37_left.bind (run row8141Orientation.signs 32 0x72b6b2a5a295a2858264427192417621217072b6b2a5a2956174a2719241217072b6a1b5b2a5217451b22170a2b872b6b27682b5b2a5217476b1a2b851b872b6b27682b5b2a5a2856194617476b196b7b27682b5b2a5a285b194617476b1b471b27682b5b194617476b1b471b194b49696b7b27676b1b194b492))).map Grid.toRows)
private def box8141_10_gram38_run0 : Option (Grid 12) := box8141_10_gram38_run0Rows.map Grid.ofRows
private theorem box8141_10_gram38_run0_eq : (box8141_10_gram37_left.bind (run row8141Orientation.signs 32 0x72b6b2a5a295a2858264427192417621217072b6b2a5a2956174a2719241217072b6a1b5b2a5217451b22170a2b872b6b27682b5b2a5217476b1a2b851b872b6b27682b5b2a5a2856194617476b196b7b27682b5b2a5a285b194617476b1b471b27682b5b194617476b1b471b194b49696b7b27676b1b194b492)) = box8141_10_gram38_run0 := by decide +kernel

private def box8141_10_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram38_run0.bind (run row8141Orientation.signs 29 0x72b6b2a5a295a2858264427192417621217072b6b2a5a2956174a2719241217072b6a1b5b2a5217451b22170a2b872b6b27682b5b2a5217476b1))).map Grid.toRows)
private def box8141_10_gram38_run32 : Option (Grid 12) := box8141_10_gram38_run32Rows.map Grid.ofRows
private theorem box8141_10_gram38_run32_eq : (box8141_10_gram38_run0.bind (run row8141Orientation.signs 29 0x72b6b2a5a295a2858264427192417621217072b6b2a5a2956174a2719241217072b6a1b5b2a5217451b22170a2b872b6b27682b5b2a5217476b1)) = box8141_10_gram38_run32 := by decide +kernel

private theorem box8141_10_gram38_run : box8141_10_gram37_left.bind (run row8141Orientation.signs 61 0x72b6b2a5a295a2858264427192417621217072b6b2a5a2956174a2719241217072b6a1b5b2a5217451b22170a2b872b6b27682b5b2a5217476b1a2b851b872b6b27682b5b2a5a2856194617476b196b7b27682b5b2a5a285b194617476b1b471b27682b5b194617476b1b471b194b49696b7b27676b1b194b492) = box8141_10_gram38_run32 :=
  run_from_eq row8141Orientation.signs 32 29 0x72b6b2a5a295a2858264427192417621217072b6b2a5a2956174a2719241217072b6a1b5b2a5217451b22170a2b872b6b27682b5b2a5217476b1a2b851b872b6b27682b5b2a5a2856194617476b196b7b27682b5b2a5a285b194617476b1b471b27682b5b194617476b1b471b194b49696b7b27676b1b194b492 box8141_10_gram38_run0_eq (box8141_10_gram38_run32_eq)

def box8141_10_gram38 : Tree 12 := .close 61 0x72b6b2a5a295a2858264427192417621217072b6b2a5a2956174a2719241217072b6a1b5b2a5217451b22170a2b872b6b27682b5b2a5217476b1a2b851b872b6b27682b5b2a5a2856194617476b196b7b27682b5b2a5a285b194617476b1b471b27682b5b194617476b1b471b194b49696b7b27676b1b194b492
private theorem box8141_10_gram38_checked : box8141_10_gram38.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram37_left = true :=
  Tree.checkToFrom_close_eq box8141_10_gram38_run (by decide +kernel)

private def box8141_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram37_right.bind (run row8141Orientation.signs 32 0x721072b621b6b2a5a295a2719241217072b621b6a1b5b2a551b2a271217072b621b6b276a1b5b2a5617476b1a271217051b872b621b6a1b5b2a5a285b194b47151b882b6b276b194b43276b1437181b9b397b197b194b492b37274919371))).map Grid.toRows)
private def box8141_10_gram39_run0 : Option (Grid 12) := box8141_10_gram39_run0Rows.map Grid.ofRows
private theorem box8141_10_gram39_run0_eq : (box8141_10_gram37_right.bind (run row8141Orientation.signs 32 0x721072b621b6b2a5a295a2719241217072b621b6a1b5b2a551b2a271217072b621b6b276a1b5b2a5617476b1a271217051b872b621b6a1b5b2a5a285b194b47151b882b6b276b194b43276b1437181b9b397b197b194b492b37274919371)) = box8141_10_gram39_run0 := by decide +kernel

private def box8141_10_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram39_run0.bind (run row8141Orientation.signs 15 0x721072b621b6b2a5a295a2719241217072b621b6a1b5b2a551b2a2712170))).map Grid.toRows)
private def box8141_10_gram39_run32 : Option (Grid 12) := box8141_10_gram39_run32Rows.map Grid.ofRows
private theorem box8141_10_gram39_run32_eq : (box8141_10_gram39_run0.bind (run row8141Orientation.signs 15 0x721072b621b6b2a5a295a2719241217072b621b6a1b5b2a551b2a2712170)) = box8141_10_gram39_run32 := by decide +kernel

private theorem box8141_10_gram39_run : box8141_10_gram37_right.bind (run row8141Orientation.signs 47 0x721072b621b6b2a5a295a2719241217072b621b6a1b5b2a551b2a271217072b621b6b276a1b5b2a5617476b1a271217051b872b621b6a1b5b2a5a285b194b47151b882b6b276b194b43276b1437181b9b397b197b194b492b37274919371) = box8141_10_gram39_run32 :=
  run_from_eq row8141Orientation.signs 32 15 0x721072b621b6b2a5a295a2719241217072b621b6a1b5b2a551b2a271217072b621b6b276a1b5b2a5617476b1a271217051b872b621b6a1b5b2a5a285b194b47151b882b6b276b194b43276b1437181b9b397b197b194b492b37274919371 box8141_10_gram39_run0_eq (box8141_10_gram39_run32_eq)

def box8141_10_gram39 : Tree 12 := .close 47 0x721072b621b6b2a5a295a2719241217072b621b6a1b5b2a551b2a271217072b621b6b276a1b5b2a5617476b1a271217051b872b621b6a1b5b2a5a285b194b47151b882b6b276b194b43276b1437181b9b397b197b194b492b37274919371
private theorem box8141_10_gram39_checked : box8141_10_gram39.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram37_right = true :=
  Tree.checkToFrom_close_eq box8141_10_gram39_run (by decide +kernel)

def box8141_10_gram37 : Tree 12 := .split 12 0xb2a5a28582b6b27676b1b19472403240b197437140717031 1 9 (152946249303838) box8141_10_gram38 box8141_10_gram39
private theorem box8141_10_gram37_checked : box8141_10_gram37.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box8141_10_gram37_run box8141_10_gram37_left_eq box8141_10_gram37_right_eq box8141_10_gram38_checked box8141_10_gram39_checked

def box8141_10_gram31 : Tree 12 := .split 0 0x0 1 7 (37199139136017) box8141_10_gram32 box8141_10_gram37
private theorem box8141_10_gram31_checked : box8141_10_gram31.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram25_right = true :=
  Tree.checkToFrom_split_eq box8141_10_gram31_run box8141_10_gram31_left_eq box8141_10_gram31_right_eq box8141_10_gram32_checked box8141_10_gram37_checked

def box8141_10_gram25 : Tree 12 := .split 0 0x0 1 9 (142430569760651) box8141_10_gram26 box8141_10_gram31
private theorem box8141_10_gram25_checked : box8141_10_gram25.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box8141_10_gram25_run box8141_10_gram25_left_eq box8141_10_gram25_right_eq box8141_10_gram26_checked box8141_10_gram31_checked

private def box8141_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram24_right.bind (run row8141Orientation.signs 11 0xb173b062b2a5a285213082b6b2767240607140717031))).map Grid.toRows)
private def box8141_10_gram40_run0 : Option (Grid 12) := box8141_10_gram40_run0Rows.map Grid.ofRows
private theorem box8141_10_gram40_run0_eq : (box8141_10_gram24_right.bind (run row8141Orientation.signs 11 0xb173b062b2a5a285213082b6b2767240607140717031)) = box8141_10_gram40_run0 := by decide +kernel

private theorem box8141_10_gram40_run : box8141_10_gram24_right.bind (run row8141Orientation.signs 11 0xb173b062b2a5a285213082b6b2767240607140717031) = box8141_10_gram40_run0 :=
  box8141_10_gram40_run0_eq

private def box8141_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram40_run0 0 0 1 9 (142430569760651) false).map Grid.toRows)
private def box8141_10_gram40_left : Option (Grid 12) := box8141_10_gram40_leftRows.map Grid.ofRows
private theorem box8141_10_gram40_left_eq : splitChild? row8141Orientation.signs box8141_10_gram40_run0 0 0 1 9 (142430569760651) false = box8141_10_gram40_left := by decide +kernel

private def box8141_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram40_run0 0 0 1 9 (142430569760651) true).map Grid.toRows)
private def box8141_10_gram40_right : Option (Grid 12) := box8141_10_gram40_rightRows.map Grid.ofRows
private theorem box8141_10_gram40_right_eq : splitChild? row8141Orientation.signs box8141_10_gram40_run0 0 0 1 9 (142430569760651) true = box8141_10_gram40_right := by decide +kernel

private def box8141_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram40_left.bind (run row8141Orientation.signs 2 0xb198b194))).map Grid.toRows)
private def box8141_10_gram41_run0 : Option (Grid 12) := box8141_10_gram41_run0Rows.map Grid.ofRows
private theorem box8141_10_gram41_run0_eq : (box8141_10_gram40_left.bind (run row8141Orientation.signs 2 0xb198b194)) = box8141_10_gram41_run0 := by decide +kernel

private theorem box8141_10_gram41_run : box8141_10_gram40_left.bind (run row8141Orientation.signs 2 0xb198b194) = box8141_10_gram41_run0 :=
  box8141_10_gram41_run0_eq

private def box8141_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram41_run0 0 0 1 7 (62785979679552) false).map Grid.toRows)
private def box8141_10_gram41_left : Option (Grid 12) := box8141_10_gram41_leftRows.map Grid.ofRows
private theorem box8141_10_gram41_left_eq : splitChild? row8141Orientation.signs box8141_10_gram41_run0 0 0 1 7 (62785979679552) false = box8141_10_gram41_left := by decide +kernel

private def box8141_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram41_run0 0 0 1 7 (62785979679552) true).map Grid.toRows)
private def box8141_10_gram41_right : Option (Grid 12) := box8141_10_gram41_rightRows.map Grid.ofRows
private theorem box8141_10_gram41_right_eq : splitChild? row8141Orientation.signs box8141_10_gram41_run0 0 0 1 7 (62785979679552) true = box8141_10_gram41_right := by decide +kernel

private def box8141_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram41_left.bind (run row8141Orientation.signs 32 0x72b6b2a5a295a27192417621217072b6b2a5a152a271217072b6a1b5b2a551b22170a2b851b872b6b27682b5b2a5a285b194b17376b1b471b370b27682b5b2a5a285b194b173b06276b1b471b0716071b321b27682b5b2a5a285b194b17376b1b471b370b194b173b062b471b0716071b421b370217082b672b6b276b2a5a285b194b473b173b06276b1b0716071b37082b6b276b194b473b173b372b06276b1b0716071b2a5a285b173b37276b182b6b276b2a5a285b194b473b173b37276b172403240b19782b6b27676b1437140717031))).map Grid.toRows)
private def box8141_10_gram42_run0 : Option (Grid 12) := box8141_10_gram42_run0Rows.map Grid.ofRows
private theorem box8141_10_gram42_run0_eq : (box8141_10_gram41_left.bind (run row8141Orientation.signs 32 0x72b6b2a5a295a27192417621217072b6b2a5a152a271217072b6a1b5b2a551b22170a2b851b872b6b27682b5b2a5a285b194b17376b1b471b370b27682b5b2a5a285b194b173b06276b1b471b0716071b321b27682b5b2a5a285b194b17376b1b471b370b194b173b062b471b0716071b421b370217082b672b6b276b2a5a285b194b473b173b06276b1b0716071b37082b6b276b194b473b173b372b06276b1b0716071b2a5a285b173b37276b182b6b276b2a5a285b194b473b173b37276b172403240b19782b6b27676b1437140717031)) = box8141_10_gram42_run0 := by decide +kernel

private def box8141_10_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram42_run0.bind (run row8141Orientation.signs 32 0x72b6b2a5a295a27192417621217072b6b2a5a152a271217072b6a1b5b2a551b22170a2b851b872b6b27682b5b2a5a285b194b17376b1b471b370b27682b5b2a5a285b194b173b06276b1b471b0716071b321b27682b5b2a5a285b194b17376b1b471b370b194b173b062b471b0716071b421b370217082b672b6b276b2a5a285b194b473b173b06276b1b0716071b37082b6))).map Grid.toRows)
private def box8141_10_gram42_run32 : Option (Grid 12) := box8141_10_gram42_run32Rows.map Grid.ofRows
private theorem box8141_10_gram42_run32_eq : (box8141_10_gram42_run0.bind (run row8141Orientation.signs 32 0x72b6b2a5a295a27192417621217072b6b2a5a152a271217072b6a1b5b2a551b22170a2b851b872b6b27682b5b2a5a285b194b17376b1b471b370b27682b5b2a5a285b194b173b06276b1b471b0716071b321b27682b5b2a5a285b194b17376b1b471b370b194b173b062b471b0716071b421b370217082b672b6b276b2a5a285b194b473b173b06276b1b0716071b37082b6)) = box8141_10_gram42_run32 := by decide +kernel

private def box8141_10_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram42_run32.bind (run row8141Orientation.signs 32 0x72b6b2a5a295a27192417621217072b6b2a5a152a271217072b6a1b5b2a551b22170a2b851b872b6b27682b5b2a5a285b194b17376b1b471b370b27682b5b2a5a285b194b173b06276b1b471b0716071b321))).map Grid.toRows)
private def box8141_10_gram42_run64 : Option (Grid 12) := box8141_10_gram42_run64Rows.map Grid.ofRows
private theorem box8141_10_gram42_run64_eq : (box8141_10_gram42_run32.bind (run row8141Orientation.signs 32 0x72b6b2a5a295a27192417621217072b6b2a5a152a271217072b6a1b5b2a551b22170a2b851b872b6b27682b5b2a5a285b194b17376b1b471b370b27682b5b2a5a285b194b173b06276b1b471b0716071b321)) = box8141_10_gram42_run64 := by decide +kernel

private def box8141_10_gram42_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram42_run64.bind (run row8141Orientation.signs 9 0x72b6b2a5a295a27192417621217072b6b2a5))).map Grid.toRows)
private def box8141_10_gram42_run96 : Option (Grid 12) := box8141_10_gram42_run96Rows.map Grid.ofRows
private theorem box8141_10_gram42_run96_eq : (box8141_10_gram42_run64.bind (run row8141Orientation.signs 9 0x72b6b2a5a295a27192417621217072b6b2a5)) = box8141_10_gram42_run96 := by decide +kernel

private theorem box8141_10_gram42_run : box8141_10_gram41_left.bind (run row8141Orientation.signs 105 0x72b6b2a5a295a27192417621217072b6b2a5a152a271217072b6a1b5b2a551b22170a2b851b872b6b27682b5b2a5a285b194b17376b1b471b370b27682b5b2a5a285b194b173b06276b1b471b0716071b321b27682b5b2a5a285b194b17376b1b471b370b194b173b062b471b0716071b421b370217082b672b6b276b2a5a285b194b473b173b06276b1b0716071b37082b6b276b194b473b173b372b06276b1b0716071b2a5a285b173b37276b182b6b276b2a5a285b194b473b173b37276b172403240b19782b6b27676b1437140717031) = box8141_10_gram42_run96 :=
  run_from_eq row8141Orientation.signs 32 73 0x72b6b2a5a295a27192417621217072b6b2a5a152a271217072b6a1b5b2a551b22170a2b851b872b6b27682b5b2a5a285b194b17376b1b471b370b27682b5b2a5a285b194b173b06276b1b471b0716071b321b27682b5b2a5a285b194b17376b1b471b370b194b173b062b471b0716071b421b370217082b672b6b276b2a5a285b194b473b173b06276b1b0716071b37082b6b276b194b473b173b372b06276b1b0716071b2a5a285b173b37276b182b6b276b2a5a285b194b473b173b37276b172403240b19782b6b27676b1437140717031 box8141_10_gram42_run0_eq (run_from_eq row8141Orientation.signs 32 41 0x72b6b2a5a295a27192417621217072b6b2a5a152a271217072b6a1b5b2a551b22170a2b851b872b6b27682b5b2a5a285b194b17376b1b471b370b27682b5b2a5a285b194b173b06276b1b471b0716071b321b27682b5b2a5a285b194b17376b1b471b370b194b173b062b471b0716071b421b370217082b672b6b276b2a5a285b194b473b173b06276b1b0716071b37082b6 box8141_10_gram42_run32_eq (run_from_eq row8141Orientation.signs 32 9 0x72b6b2a5a295a27192417621217072b6b2a5a152a271217072b6a1b5b2a551b22170a2b851b872b6b27682b5b2a5a285b194b17376b1b471b370b27682b5b2a5a285b194b173b06276b1b471b0716071b321 box8141_10_gram42_run64_eq (box8141_10_gram42_run96_eq)))

def box8141_10_gram42 : Tree 12 := .close 105 0x72b6b2a5a295a27192417621217072b6b2a5a152a271217072b6a1b5b2a551b22170a2b851b872b6b27682b5b2a5a285b194b17376b1b471b370b27682b5b2a5a285b194b173b06276b1b471b0716071b321b27682b5b2a5a285b194b17376b1b471b370b194b173b062b471b0716071b421b370217082b672b6b276b2a5a285b194b473b173b06276b1b0716071b37082b6b276b194b473b173b372b06276b1b0716071b2a5a285b173b37276b182b6b276b2a5a285b194b473b173b37276b172403240b19782b6b27676b1437140717031
private theorem box8141_10_gram42_checked : box8141_10_gram42.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box8141_10_gram42_run (by decide +kernel)

private def box8141_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram41_right.bind (run row8141Orientation.signs 32 0x219551b2b162b2619241217072b6b2a5a271217072b6a1b5b2a551b2a271b261217072b6a1b5b2a5b194b173b471a271b370217051b872b6a1b5b2a5a285b173b071b37051b882b6b276b194b173b06276b1b471b0716071b370b194b473b173b06276b16071b370b2a5a285b19476b1b071b47082b6b276b19476b1b071b4707240b198b1978174b073437140717031))).map Grid.toRows)
private def box8141_10_gram43_run0 : Option (Grid 12) := box8141_10_gram43_run0Rows.map Grid.ofRows
private theorem box8141_10_gram43_run0_eq : (box8141_10_gram41_right.bind (run row8141Orientation.signs 32 0x219551b2b162b2619241217072b6b2a5a271217072b6a1b5b2a551b2a271b261217072b6a1b5b2a5b194b173b471a271b370217051b872b6a1b5b2a5a285b173b071b37051b882b6b276b194b173b06276b1b471b0716071b370b194b473b173b06276b16071b370b2a5a285b19476b1b071b47082b6b276b19476b1b071b4707240b198b1978174b073437140717031)) = box8141_10_gram43_run0 := by decide +kernel

private def box8141_10_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram43_run0.bind (run row8141Orientation.signs 32 0x219551b2b162b2619241217072b6b2a5a271217072b6a1b5b2a551b2a271b261217072b6a1b5b2a5b194b173b471a271b370217051b872b6a1b5b2a5a285b173b071b37051b882b6b276b194b173b062))).map Grid.toRows)
private def box8141_10_gram43_run32 : Option (Grid 12) := box8141_10_gram43_run32Rows.map Grid.ofRows
private theorem box8141_10_gram43_run32_eq : (box8141_10_gram43_run0.bind (run row8141Orientation.signs 32 0x219551b2b162b2619241217072b6b2a5a271217072b6a1b5b2a551b2a271b261217072b6a1b5b2a5b194b173b471a271b370217051b872b6a1b5b2a5a285b173b071b37051b882b6b276b194b173b062)) = box8141_10_gram43_run32 := by decide +kernel

private def box8141_10_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram43_run32.bind (run row8141Orientation.signs 8 0x219551b2b162b2619241217072b6b2a5))).map Grid.toRows)
private def box8141_10_gram43_run64 : Option (Grid 12) := box8141_10_gram43_run64Rows.map Grid.ofRows
private theorem box8141_10_gram43_run64_eq : (box8141_10_gram43_run32.bind (run row8141Orientation.signs 8 0x219551b2b162b2619241217072b6b2a5)) = box8141_10_gram43_run64 := by decide +kernel

private theorem box8141_10_gram43_run : box8141_10_gram41_right.bind (run row8141Orientation.signs 72 0x219551b2b162b2619241217072b6b2a5a271217072b6a1b5b2a551b2a271b261217072b6a1b5b2a5b194b173b471a271b370217051b872b6a1b5b2a5a285b173b071b37051b882b6b276b194b173b06276b1b471b0716071b370b194b473b173b06276b16071b370b2a5a285b19476b1b071b47082b6b276b19476b1b071b4707240b198b1978174b073437140717031) = box8141_10_gram43_run64 :=
  run_from_eq row8141Orientation.signs 32 40 0x219551b2b162b2619241217072b6b2a5a271217072b6a1b5b2a551b2a271b261217072b6a1b5b2a5b194b173b471a271b370217051b872b6a1b5b2a5a285b173b071b37051b882b6b276b194b173b06276b1b471b0716071b370b194b473b173b06276b16071b370b2a5a285b19476b1b071b47082b6b276b19476b1b071b4707240b198b1978174b073437140717031 box8141_10_gram43_run0_eq (run_from_eq row8141Orientation.signs 32 8 0x219551b2b162b2619241217072b6b2a5a271217072b6a1b5b2a551b2a271b261217072b6a1b5b2a5b194b173b471a271b370217051b872b6a1b5b2a5a285b173b071b37051b882b6b276b194b173b062 box8141_10_gram43_run32_eq (box8141_10_gram43_run64_eq))

def box8141_10_gram43 : Tree 12 := .close 72 0x219551b2b162b2619241217072b6b2a5a271217072b6a1b5b2a551b2a271b261217072b6a1b5b2a5b194b173b471a271b370217051b872b6a1b5b2a5a285b173b071b37051b882b6b276b194b173b06276b1b471b0716071b370b194b473b173b06276b16071b370b2a5a285b19476b1b071b47082b6b276b19476b1b071b4707240b198b1978174b073437140717031
private theorem box8141_10_gram43_checked : box8141_10_gram43.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram41_right = true :=
  Tree.checkToFrom_close_eq box8141_10_gram43_run (by decide +kernel)

def box8141_10_gram41 : Tree 12 := .split 2 0xb198b194 1 7 (62785979679552) box8141_10_gram42 box8141_10_gram43
private theorem box8141_10_gram41_checked : box8141_10_gram41.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram40_left = true :=
  Tree.checkToFrom_split_eq box8141_10_gram41_run box8141_10_gram41_left_eq box8141_10_gram41_right_eq box8141_10_gram42_checked box8141_10_gram43_checked

private def box8141_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram40_right.bind (run row8141Orientation.signs 1 0xb197))).map Grid.toRows)
private def box8141_10_gram44_run0 : Option (Grid 12) := box8141_10_gram44_run0Rows.map Grid.ofRows
private theorem box8141_10_gram44_run0_eq : (box8141_10_gram40_right.bind (run row8141Orientation.signs 1 0xb197)) = box8141_10_gram44_run0 := by decide +kernel

private theorem box8141_10_gram44_run : box8141_10_gram40_right.bind (run row8141Orientation.signs 1 0xb197) = box8141_10_gram44_run0 :=
  box8141_10_gram44_run0_eq

private def box8141_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram44_run0 0 0 1 7 (62785979679552) false).map Grid.toRows)
private def box8141_10_gram44_left : Option (Grid 12) := box8141_10_gram44_leftRows.map Grid.ofRows
private theorem box8141_10_gram44_left_eq : splitChild? row8141Orientation.signs box8141_10_gram44_run0 0 0 1 7 (62785979679552) false = box8141_10_gram44_left := by decide +kernel

private def box8141_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram44_run0 0 0 1 7 (62785979679552) true).map Grid.toRows)
private def box8141_10_gram44_right : Option (Grid 12) := box8141_10_gram44_rightRows.map Grid.ofRows
private theorem box8141_10_gram44_right_eq : splitChild? row8141Orientation.signs box8141_10_gram44_run0 0 0 1 7 (62785979679552) true = box8141_10_gram44_right := by decide +kernel

private def box8141_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram44_left.bind (run row8141Orientation.signs 24 0x219551b2b162b2619241217072b6b2a5a271217072b6a1b5b2a5a28551b882b6b276b194b4707240b197b07140717031))).map Grid.toRows)
private def box8141_10_gram45_run0 : Option (Grid 12) := box8141_10_gram45_run0Rows.map Grid.ofRows
private theorem box8141_10_gram45_run0_eq : (box8141_10_gram44_left.bind (run row8141Orientation.signs 24 0x219551b2b162b2619241217072b6b2a5a271217072b6a1b5b2a5a28551b882b6b276b194b4707240b197b07140717031)) = box8141_10_gram45_run0 := by decide +kernel

private theorem box8141_10_gram45_run : box8141_10_gram44_left.bind (run row8141Orientation.signs 24 0x219551b2b162b2619241217072b6b2a5a271217072b6a1b5b2a5a28551b882b6b276b194b4707240b197b07140717031) = box8141_10_gram45_run0 :=
  box8141_10_gram45_run0_eq

def box8141_10_gram45 : Tree 12 := .close 24 0x219551b2b162b2619241217072b6b2a5a271217072b6a1b5b2a5a28551b882b6b276b194b4707240b197b07140717031
private theorem box8141_10_gram45_checked : box8141_10_gram45.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram44_left = true :=
  Tree.checkToFrom_close_eq box8141_10_gram45_run (by decide +kernel)

private def box8141_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram44_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_10_gram46_run0 : Option (Grid 12) := box8141_10_gram46_run0Rows.map Grid.ofRows
private theorem box8141_10_gram46_run0_eq : (box8141_10_gram44_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_10_gram46_run0 := by decide +kernel

private theorem box8141_10_gram46_run : box8141_10_gram44_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_10_gram46_run0 :=
  box8141_10_gram46_run0_eq

def box8141_10_gram46 : Tree 12 := .close 1 0x9071
private theorem box8141_10_gram46_checked : box8141_10_gram46.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box8141_10_gram46_run (by decide +kernel)

def box8141_10_gram44 : Tree 12 := .split 1 0xb197 1 7 (62785979679552) box8141_10_gram45 box8141_10_gram46
private theorem box8141_10_gram44_checked : box8141_10_gram44.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram40_right = true :=
  Tree.checkToFrom_split_eq box8141_10_gram44_run box8141_10_gram44_left_eq box8141_10_gram44_right_eq box8141_10_gram45_checked box8141_10_gram46_checked

def box8141_10_gram40 : Tree 12 := .split 11 0xb173b062b2a5a285213082b6b2767240607140717031 1 9 (142430569760651) box8141_10_gram41 box8141_10_gram44
private theorem box8141_10_gram40_checked : box8141_10_gram40.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box8141_10_gram40_run box8141_10_gram40_left_eq box8141_10_gram40_right_eq box8141_10_gram41_checked box8141_10_gram44_checked

def box8141_10_gram24 : Tree 12 := .split 0 0x0 1 7 (49992559407785) box8141_10_gram25 box8141_10_gram40
private theorem box8141_10_gram24_checked : box8141_10_gram24.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box8141_10_gram24_run box8141_10_gram24_left_eq box8141_10_gram24_right_eq box8141_10_gram25_checked box8141_10_gram40_checked

private theorem box8141_10_gram47_run : box8141_10_gram23_right.bind (run row8141Orientation.signs 0 0x0) = box8141_10_gram23_right :=
  run_from_zero row8141Orientation.signs 0 box8141_10_gram23_right

private def box8141_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram23_right 0 0 1 7 (47040981685709) false).map Grid.toRows)
private def box8141_10_gram47_left : Option (Grid 12) := box8141_10_gram47_leftRows.map Grid.ofRows
private theorem box8141_10_gram47_left_eq : splitChild? row8141Orientation.signs box8141_10_gram23_right 0 0 1 7 (47040981685709) false = box8141_10_gram47_left := by decide +kernel

private def box8141_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram23_right 0 0 1 7 (47040981685709) true).map Grid.toRows)
private def box8141_10_gram47_right : Option (Grid 12) := box8141_10_gram47_rightRows.map Grid.ofRows
private theorem box8141_10_gram47_right_eq : splitChild? row8141Orientation.signs box8141_10_gram23_right 0 0 1 7 (47040981685709) true = box8141_10_gram47_right := by decide +kernel

private theorem box8141_10_gram48_run : box8141_10_gram47_left.bind (run row8141Orientation.signs 0 0x0) = box8141_10_gram47_left :=
  run_from_zero row8141Orientation.signs 0 box8141_10_gram47_left

private def box8141_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram47_left 0 0 1 9 (184493287933400) false).map Grid.toRows)
private def box8141_10_gram48_left : Option (Grid 12) := box8141_10_gram48_leftRows.map Grid.ofRows
private theorem box8141_10_gram48_left_eq : splitChild? row8141Orientation.signs box8141_10_gram47_left 0 0 1 9 (184493287933400) false = box8141_10_gram48_left := by decide +kernel

private def box8141_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram47_left 0 0 1 9 (184493287933400) true).map Grid.toRows)
private def box8141_10_gram48_right : Option (Grid 12) := box8141_10_gram48_rightRows.map Grid.ofRows
private theorem box8141_10_gram48_right_eq : splitChild? row8141Orientation.signs box8141_10_gram47_left 0 0 1 9 (184493287933400) true = box8141_10_gram48_right := by decide +kernel

private theorem box8141_10_gram49_run : box8141_10_gram48_left.bind (run row8141Orientation.signs 0 0x0) = box8141_10_gram48_left :=
  run_from_zero row8141Orientation.signs 0 box8141_10_gram48_left

private def box8141_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram48_left 0 0 1 7 (35723350274979) false).map Grid.toRows)
private def box8141_10_gram49_left : Option (Grid 12) := box8141_10_gram49_leftRows.map Grid.ofRows
private theorem box8141_10_gram49_left_eq : splitChild? row8141Orientation.signs box8141_10_gram48_left 0 0 1 7 (35723350274979) false = box8141_10_gram49_left := by decide +kernel

private def box8141_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram48_left 0 0 1 7 (35723350274979) true).map Grid.toRows)
private def box8141_10_gram49_right : Option (Grid 12) := box8141_10_gram49_rightRows.map Grid.ofRows
private theorem box8141_10_gram49_right_eq : splitChild? row8141Orientation.signs box8141_10_gram48_left 0 0 1 7 (35723350274979) true = box8141_10_gram49_right := by decide +kernel

private def box8141_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram49_left.bind (run row8141Orientation.signs 2 0xb1977031))).map Grid.toRows)
private def box8141_10_gram50_run0 : Option (Grid 12) := box8141_10_gram50_run0Rows.map Grid.ofRows
private theorem box8141_10_gram50_run0_eq : (box8141_10_gram49_left.bind (run row8141Orientation.signs 2 0xb1977031)) = box8141_10_gram50_run0 := by decide +kernel

private theorem box8141_10_gram50_run : box8141_10_gram49_left.bind (run row8141Orientation.signs 2 0xb1977031) = box8141_10_gram50_run0 :=
  box8141_10_gram50_run0_eq

private def box8141_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram50_run0 0 0 1 9 (173977608390213) false).map Grid.toRows)
private def box8141_10_gram50_left : Option (Grid 12) := box8141_10_gram50_leftRows.map Grid.ofRows
private theorem box8141_10_gram50_left_eq : splitChild? row8141Orientation.signs box8141_10_gram50_run0 0 0 1 9 (173977608390213) false = box8141_10_gram50_left := by decide +kernel

private def box8141_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram50_run0 0 0 1 9 (173977608390213) true).map Grid.toRows)
private def box8141_10_gram50_right : Option (Grid 12) := box8141_10_gram50_rightRows.map Grid.ofRows
private theorem box8141_10_gram50_right_eq : splitChild? row8141Orientation.signs box8141_10_gram50_run0 0 0 1 9 (173977608390213) true = box8141_10_gram50_right := by decide +kernel

private def box8141_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram50_left.bind (run row8141Orientation.signs 32 0xb2a5a2959263ba52a9716371a271b26172616321213063203210a1b896b721b68196a1b5b2a5a28596746174816476b151b874a882b5b2a5a285b19461748764816476b1b4716071b26174a896b782b6b1946174876476b1b471b261b194617476b1b471b496617496b776b1b19461742130b496b27672403240431096b776b143714071b194967474919371))).map Grid.toRows)
private def box8141_10_gram51_run0 : Option (Grid 12) := box8141_10_gram51_run0Rows.map Grid.ofRows
private theorem box8141_10_gram51_run0_eq : (box8141_10_gram50_left.bind (run row8141Orientation.signs 32 0xb2a5a2959263ba52a9716371a271b26172616321213063203210a1b896b721b68196a1b5b2a5a28596746174816476b151b874a882b5b2a5a285b19461748764816476b1b4716071b26174a896b782b6b1946174876476b1b471b261b194617476b1b471b496617496b776b1b19461742130b496b27672403240431096b776b143714071b194967474919371)) = box8141_10_gram51_run0 := by decide +kernel

private def box8141_10_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram51_run0.bind (run row8141Orientation.signs 32 0xb2a5a2959263ba52a9716371a271b26172616321213063203210a1b896b721b68196a1b5b2a5a28596746174816476b151b874a882b5b2a5a285b19461748764816476b1b4716071b26174a8))).map Grid.toRows)
private def box8141_10_gram51_run32 : Option (Grid 12) := box8141_10_gram51_run32Rows.map Grid.ofRows
private theorem box8141_10_gram51_run32_eq : (box8141_10_gram51_run0.bind (run row8141Orientation.signs 32 0xb2a5a2959263ba52a9716371a271b26172616321213063203210a1b896b721b68196a1b5b2a5a28596746174816476b151b874a882b5b2a5a285b19461748764816476b1b4716071b26174a8)) = box8141_10_gram51_run32 := by decide +kernel

private def box8141_10_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram51_run32.bind (run row8141Orientation.signs 6 0xb2a5a2959263ba52a9716371))).map Grid.toRows)
private def box8141_10_gram51_run64 : Option (Grid 12) := box8141_10_gram51_run64Rows.map Grid.ofRows
private theorem box8141_10_gram51_run64_eq : (box8141_10_gram51_run32.bind (run row8141Orientation.signs 6 0xb2a5a2959263ba52a9716371)) = box8141_10_gram51_run64 := by decide +kernel

private theorem box8141_10_gram51_run : box8141_10_gram50_left.bind (run row8141Orientation.signs 70 0xb2a5a2959263ba52a9716371a271b26172616321213063203210a1b896b721b68196a1b5b2a5a28596746174816476b151b874a882b5b2a5a285b19461748764816476b1b4716071b26174a896b782b6b1946174876476b1b471b261b194617476b1b471b496617496b776b1b19461742130b496b27672403240431096b776b143714071b194967474919371) = box8141_10_gram51_run64 :=
  run_from_eq row8141Orientation.signs 32 38 0xb2a5a2959263ba52a9716371a271b26172616321213063203210a1b896b721b68196a1b5b2a5a28596746174816476b151b874a882b5b2a5a285b19461748764816476b1b4716071b26174a896b782b6b1946174876476b1b471b261b194617476b1b471b496617496b776b1b19461742130b496b27672403240431096b776b143714071b194967474919371 box8141_10_gram51_run0_eq (run_from_eq row8141Orientation.signs 32 6 0xb2a5a2959263ba52a9716371a271b26172616321213063203210a1b896b721b68196a1b5b2a5a28596746174816476b151b874a882b5b2a5a285b19461748764816476b1b4716071b26174a8 box8141_10_gram51_run32_eq (box8141_10_gram51_run64_eq))

def box8141_10_gram51 : Tree 12 := .close 70 0xb2a5a2959263ba52a9716371a271b26172616321213063203210a1b896b721b68196a1b5b2a5a28596746174816476b151b874a882b5b2a5a285b19461748764816476b1b4716071b26174a896b782b6b1946174876476b1b471b261b194617476b1b471b496617496b776b1b19461742130b496b27672403240431096b776b143714071b194967474919371
private theorem box8141_10_gram51_checked : box8141_10_gram51.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram50_left = true :=
  Tree.checkToFrom_close_eq box8141_10_gram51_run (by decide +kernel)

private def box8141_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram50_right.bind (run row8141Orientation.signs 1 0x9031))).map Grid.toRows)
private def box8141_10_gram52_run0 : Option (Grid 12) := box8141_10_gram52_run0Rows.map Grid.ofRows
private theorem box8141_10_gram52_run0_eq : (box8141_10_gram50_right.bind (run row8141Orientation.signs 1 0x9031)) = box8141_10_gram52_run0 := by decide +kernel

private theorem box8141_10_gram52_run : box8141_10_gram50_right.bind (run row8141Orientation.signs 1 0x9031) = box8141_10_gram52_run0 :=
  box8141_10_gram52_run0_eq

def box8141_10_gram52 : Tree 12 := .close 1 0x9031
private theorem box8141_10_gram52_checked : box8141_10_gram52.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram50_right = true :=
  Tree.checkToFrom_close_eq box8141_10_gram52_run (by decide +kernel)

def box8141_10_gram50 : Tree 12 := .split 2 0xb1977031 1 9 (173977608390213) box8141_10_gram51 box8141_10_gram52
private theorem box8141_10_gram50_checked : box8141_10_gram50.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram49_left = true :=
  Tree.checkToFrom_split_eq box8141_10_gram50_run box8141_10_gram50_left_eq box8141_10_gram50_right_eq box8141_10_gram51_checked box8141_10_gram52_checked

private def box8141_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram49_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_10_gram53_run0 : Option (Grid 12) := box8141_10_gram53_run0Rows.map Grid.ofRows
private theorem box8141_10_gram53_run0_eq : (box8141_10_gram49_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_10_gram53_run0 := by decide +kernel

private theorem box8141_10_gram53_run : box8141_10_gram49_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_10_gram53_run0 :=
  box8141_10_gram53_run0_eq

def box8141_10_gram53 : Tree 12 := .close 1 0x9071
private theorem box8141_10_gram53_checked : box8141_10_gram53.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram49_right = true :=
  Tree.checkToFrom_close_eq box8141_10_gram53_run (by decide +kernel)

def box8141_10_gram49 : Tree 12 := .split 0 0x0 1 7 (35723350274979) box8141_10_gram50 box8141_10_gram53
private theorem box8141_10_gram49_checked : box8141_10_gram49.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram48_left = true :=
  Tree.checkToFrom_split_eq box8141_10_gram49_run box8141_10_gram49_left_eq box8141_10_gram49_right_eq box8141_10_gram50_checked box8141_10_gram53_checked

private def box8141_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram48_right.bind (run row8141Orientation.signs 1 0x9031))).map Grid.toRows)
private def box8141_10_gram54_run0 : Option (Grid 12) := box8141_10_gram54_run0Rows.map Grid.ofRows
private theorem box8141_10_gram54_run0_eq : (box8141_10_gram48_right.bind (run row8141Orientation.signs 1 0x9031)) = box8141_10_gram54_run0 := by decide +kernel

private theorem box8141_10_gram54_run : box8141_10_gram48_right.bind (run row8141Orientation.signs 1 0x9031) = box8141_10_gram54_run0 :=
  box8141_10_gram54_run0_eq

def box8141_10_gram54 : Tree 12 := .close 1 0x9031
private theorem box8141_10_gram54_checked : box8141_10_gram54.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram48_right = true :=
  Tree.checkToFrom_close_eq box8141_10_gram54_run (by decide +kernel)

def box8141_10_gram48 : Tree 12 := .split 0 0x0 1 9 (184493287933400) box8141_10_gram49 box8141_10_gram54
private theorem box8141_10_gram48_checked : box8141_10_gram48.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram47_left = true :=
  Tree.checkToFrom_split_eq box8141_10_gram48_run box8141_10_gram48_left_eq box8141_10_gram48_right_eq box8141_10_gram49_checked box8141_10_gram54_checked

private def box8141_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram47_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_10_gram55_run0 : Option (Grid 12) := box8141_10_gram55_run0Rows.map Grid.ofRows
private theorem box8141_10_gram55_run0_eq : (box8141_10_gram47_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_10_gram55_run0 := by decide +kernel

private theorem box8141_10_gram55_run : box8141_10_gram47_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_10_gram55_run0 :=
  box8141_10_gram55_run0_eq

def box8141_10_gram55 : Tree 12 := .close 1 0x9071
private theorem box8141_10_gram55_checked : box8141_10_gram55.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram47_right = true :=
  Tree.checkToFrom_close_eq box8141_10_gram55_run (by decide +kernel)

def box8141_10_gram47 : Tree 12 := .split 0 0x0 1 7 (47040981685709) box8141_10_gram48 box8141_10_gram55
private theorem box8141_10_gram47_checked : box8141_10_gram47.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram23_right = true :=
  Tree.checkToFrom_split_eq box8141_10_gram47_run box8141_10_gram47_left_eq box8141_10_gram47_right_eq box8141_10_gram48_checked box8141_10_gram55_checked

def box8141_10_gram23 : Tree 12 := .split 2 0x76b93210 1 9 (163461928847026) box8141_10_gram24 box8141_10_gram47
private theorem box8141_10_gram23_checked : box8141_10_gram23.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box8141_10_gram23_run box8141_10_gram23_left_eq box8141_10_gram23_right_eq box8141_10_gram24_checked box8141_10_gram47_checked

private def box8141_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram22_right.bind (run row8141Orientation.signs 2 0x76b9a174))).map Grid.toRows)
private def box8141_10_gram56_run0 : Option (Grid 12) := box8141_10_gram56_run0Rows.map Grid.ofRows
private theorem box8141_10_gram56_run0_eq : (box8141_10_gram22_right.bind (run row8141Orientation.signs 2 0x76b9a174)) = box8141_10_gram56_run0 := by decide +kernel

private theorem box8141_10_gram56_run : box8141_10_gram22_right.bind (run row8141Orientation.signs 2 0x76b9a174) = box8141_10_gram56_run0 :=
  box8141_10_gram56_run0_eq

private def box8141_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram56_run0 0 0 1 7 (101166240494855) false).map Grid.toRows)
private def box8141_10_gram56_left : Option (Grid 12) := box8141_10_gram56_leftRows.map Grid.ofRows
private theorem box8141_10_gram56_left_eq : splitChild? row8141Orientation.signs box8141_10_gram56_run0 0 0 1 7 (101166240494855) false = box8141_10_gram56_left := by decide +kernel

private def box8141_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram56_run0 0 0 1 7 (101166240494855) true).map Grid.toRows)
private def box8141_10_gram56_right : Option (Grid 12) := box8141_10_gram56_rightRows.map Grid.ofRows
private theorem box8141_10_gram56_right_eq : splitChild? row8141Orientation.signs box8141_10_gram56_run0 0 0 1 7 (101166240494855) true = box8141_10_gram56_right := by decide +kernel

private def box8141_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram56_left.bind (run row8141Orientation.signs 1 0xb197))).map Grid.toRows)
private def box8141_10_gram57_run0 : Option (Grid 12) := box8141_10_gram57_run0Rows.map Grid.ofRows
private theorem box8141_10_gram57_run0_eq : (box8141_10_gram56_left.bind (run row8141Orientation.signs 1 0xb197)) = box8141_10_gram57_run0 := by decide +kernel

private theorem box8141_10_gram57_run : box8141_10_gram56_left.bind (run row8141Orientation.signs 1 0xb197) = box8141_10_gram57_run0 :=
  box8141_10_gram57_run0_eq

private def box8141_10_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram57_run0 0 0 1 9 (144291924956087) false).map Grid.toRows)
private def box8141_10_gram57_left : Option (Grid 12) := box8141_10_gram57_leftRows.map Grid.ofRows
private theorem box8141_10_gram57_left_eq : splitChild? row8141Orientation.signs box8141_10_gram57_run0 0 0 1 9 (144291924956087) false = box8141_10_gram57_left := by decide +kernel

private def box8141_10_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram57_run0 0 0 1 9 (144291924956087) true).map Grid.toRows)
private def box8141_10_gram57_right : Option (Grid 12) := box8141_10_gram57_rightRows.map Grid.ofRows
private theorem box8141_10_gram57_right_eq : splitChild? row8141Orientation.signs box8141_10_gram57_run0 0 0 1 9 (144291924956087) true = box8141_10_gram57_right := by decide +kernel

private def box8141_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram57_left.bind (run row8141Orientation.signs 1 0xb198))).map Grid.toRows)
private def box8141_10_gram58_run0 : Option (Grid 12) := box8141_10_gram58_run0Rows.map Grid.ofRows
private theorem box8141_10_gram58_run0_eq : (box8141_10_gram57_left.bind (run row8141Orientation.signs 1 0xb198)) = box8141_10_gram58_run0 := by decide +kernel

private theorem box8141_10_gram58_run : box8141_10_gram57_left.bind (run row8141Orientation.signs 1 0xb198) = box8141_10_gram58_run0 :=
  box8141_10_gram58_run0_eq

private def box8141_10_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram58_run0 0 0 1 7 (88372820223087) false).map Grid.toRows)
private def box8141_10_gram58_left : Option (Grid 12) := box8141_10_gram58_leftRows.map Grid.ofRows
private theorem box8141_10_gram58_left_eq : splitChild? row8141Orientation.signs box8141_10_gram58_run0 0 0 1 7 (88372820223087) false = box8141_10_gram58_left := by decide +kernel

private def box8141_10_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_10_gram58_run0 0 0 1 7 (88372820223087) true).map Grid.toRows)
private def box8141_10_gram58_right : Option (Grid 12) := box8141_10_gram58_rightRows.map Grid.ofRows
private theorem box8141_10_gram58_right_eq : splitChild? row8141Orientation.signs box8141_10_gram58_run0 0 0 1 7 (88372820223087) true = box8141_10_gram58_right := by decide +kernel

private def box8141_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram58_left.bind (run row8141Orientation.signs 32 0x721072b6b2a5a295219551b2a271b2619241217072b6a1b5b2a551b2a271b261217072b6a1b5b2a5a28551b2b261217082b672b6b2a5a28582b1b261217072b6b2a5a285b194b47082b6b276b06276b1b07160717240214051b8b19776b140717031))).map Grid.toRows)
private def box8141_10_gram59_run0 : Option (Grid 12) := box8141_10_gram59_run0Rows.map Grid.ofRows
private theorem box8141_10_gram59_run0_eq : (box8141_10_gram58_left.bind (run row8141Orientation.signs 32 0x721072b6b2a5a295219551b2a271b2619241217072b6a1b5b2a551b2a271b261217072b6a1b5b2a5a28551b2b261217082b672b6b2a5a28582b1b261217072b6b2a5a285b194b47082b6b276b06276b1b07160717240214051b8b19776b140717031)) = box8141_10_gram59_run0 := by decide +kernel

private def box8141_10_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram59_run0.bind (run row8141Orientation.signs 17 0x721072b6b2a5a295219551b2a271b2619241217072b6a1b5b2a551b2a271b2612170))).map Grid.toRows)
private def box8141_10_gram59_run32 : Option (Grid 12) := box8141_10_gram59_run32Rows.map Grid.ofRows
private theorem box8141_10_gram59_run32_eq : (box8141_10_gram59_run0.bind (run row8141Orientation.signs 17 0x721072b6b2a5a295219551b2a271b2619241217072b6a1b5b2a551b2a271b2612170)) = box8141_10_gram59_run32 := by decide +kernel

private theorem box8141_10_gram59_run : box8141_10_gram58_left.bind (run row8141Orientation.signs 49 0x721072b6b2a5a295219551b2a271b2619241217072b6a1b5b2a551b2a271b261217072b6a1b5b2a5a28551b2b261217082b672b6b2a5a28582b1b261217072b6b2a5a285b194b47082b6b276b06276b1b07160717240214051b8b19776b140717031) = box8141_10_gram59_run32 :=
  run_from_eq row8141Orientation.signs 32 17 0x721072b6b2a5a295219551b2a271b2619241217072b6a1b5b2a551b2a271b261217072b6a1b5b2a5a28551b2b261217082b672b6b2a5a28582b1b261217072b6b2a5a285b194b47082b6b276b06276b1b07160717240214051b8b19776b140717031 box8141_10_gram59_run0_eq (box8141_10_gram59_run32_eq)

def box8141_10_gram59 : Tree 12 := .close 49 0x721072b6b2a5a295219551b2a271b2619241217072b6a1b5b2a551b2a271b261217072b6a1b5b2a5a28551b2b261217082b672b6b2a5a28582b1b261217072b6b2a5a285b194b47082b6b276b06276b1b07160717240214051b8b19776b140717031
private theorem box8141_10_gram59_checked : box8141_10_gram59.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram58_left = true :=
  Tree.checkToFrom_close_eq box8141_10_gram59_run (by decide +kernel)

private def box8141_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram58_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_10_gram60_run0 : Option (Grid 12) := box8141_10_gram60_run0Rows.map Grid.ofRows
private theorem box8141_10_gram60_run0_eq : (box8141_10_gram58_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_10_gram60_run0 := by decide +kernel

private theorem box8141_10_gram60_run : box8141_10_gram58_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_10_gram60_run0 :=
  box8141_10_gram60_run0_eq

def box8141_10_gram60 : Tree 12 := .close 1 0x9071
private theorem box8141_10_gram60_checked : box8141_10_gram60.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram58_right = true :=
  Tree.checkToFrom_close_eq box8141_10_gram60_run (by decide +kernel)

def box8141_10_gram58 : Tree 12 := .split 1 0xb198 1 7 (88372820223087) box8141_10_gram59 box8141_10_gram60
private theorem box8141_10_gram58_checked : box8141_10_gram58.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram57_left = true :=
  Tree.checkToFrom_split_eq box8141_10_gram58_run box8141_10_gram58_left_eq box8141_10_gram58_right_eq box8141_10_gram59_checked box8141_10_gram60_checked

private def box8141_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram57_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_10_gram61_run0 : Option (Grid 12) := box8141_10_gram61_run0Rows.map Grid.ofRows
private theorem box8141_10_gram61_run0_eq : (box8141_10_gram57_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_10_gram61_run0 := by decide +kernel

private theorem box8141_10_gram61_run : box8141_10_gram57_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_10_gram61_run0 :=
  box8141_10_gram61_run0_eq

def box8141_10_gram61 : Tree 12 := .close 1 0x9071
private theorem box8141_10_gram61_checked : box8141_10_gram61.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram57_right = true :=
  Tree.checkToFrom_close_eq box8141_10_gram61_run (by decide +kernel)

def box8141_10_gram57 : Tree 12 := .split 1 0xb197 1 9 (144291924956087) box8141_10_gram58 box8141_10_gram61
private theorem box8141_10_gram57_checked : box8141_10_gram57.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram56_left = true :=
  Tree.checkToFrom_split_eq box8141_10_gram57_run box8141_10_gram57_left_eq box8141_10_gram57_right_eq box8141_10_gram58_checked box8141_10_gram61_checked

private def box8141_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_10_gram56_right.bind (run row8141Orientation.signs 1 0x9071))).map Grid.toRows)
private def box8141_10_gram62_run0 : Option (Grid 12) := box8141_10_gram62_run0Rows.map Grid.ofRows
private theorem box8141_10_gram62_run0_eq : (box8141_10_gram56_right.bind (run row8141Orientation.signs 1 0x9071)) = box8141_10_gram62_run0 := by decide +kernel

private theorem box8141_10_gram62_run : box8141_10_gram56_right.bind (run row8141Orientation.signs 1 0x9071) = box8141_10_gram62_run0 :=
  box8141_10_gram62_run0_eq

def box8141_10_gram62 : Tree 12 := .close 1 0x9071
private theorem box8141_10_gram62_checked : box8141_10_gram62.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram56_right = true :=
  Tree.checkToFrom_close_eq box8141_10_gram62_run (by decide +kernel)

def box8141_10_gram56 : Tree 12 := .split 2 0x76b9a174 1 7 (101166240494855) box8141_10_gram57 box8141_10_gram62
private theorem box8141_10_gram56_checked : box8141_10_gram56.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box8141_10_gram56_run box8141_10_gram56_left_eq box8141_10_gram56_right_eq box8141_10_gram57_checked box8141_10_gram62_checked

def box8141_10_gram22 : Tree 12 := .split 0 0x0 1 7 (75579399951320) box8141_10_gram23 box8141_10_gram56
theorem box8141_10_gram22_checked : box8141_10_gram22.checkToFrom row8141Orientation.signs (fun _ => false) box8141_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box8141_10_gram22_run box8141_10_gram22_left_eq box8141_10_gram22_right_eq box8141_10_gram23_checked box8141_10_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
