module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box09.Bounds

/-! # Gram checks for row 27823 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27823_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram0_right.bind (run row27823Orientation.signs 2 0x63b898b3))).map Grid.toRows)
private def box27823_9_gram20_run0 : Option (Grid 12) := box27823_9_gram20_run0Rows.map Grid.ofRows
private theorem box27823_9_gram20_run0_eq : (box27823_9_gram0_right.bind (run row27823Orientation.signs 2 0x63b898b3)) = box27823_9_gram20_run0 := by decide +kernel

private theorem box27823_9_gram20_run : box27823_9_gram0_right.bind (run row27823Orientation.signs 2 0x63b898b3) = box27823_9_gram20_run0 :=
  box27823_9_gram20_run0_eq

private def box27823_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram20_run0 0 0 1 11 (104965365732326) false).map Grid.toRows)
private def box27823_9_gram20_left : Option (Grid 12) := box27823_9_gram20_leftRows.map Grid.ofRows
private theorem box27823_9_gram20_left_eq : splitChild? row27823Orientation.signs box27823_9_gram20_run0 0 0 1 11 (104965365732326) false = box27823_9_gram20_left := by decide +kernel

private def box27823_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram20_run0 0 0 1 11 (104965365732326) true).map Grid.toRows)
private def box27823_9_gram20_right : Option (Grid 12) := box27823_9_gram20_rightRows.map Grid.ofRows
private theorem box27823_9_gram20_right_eq : splitChild? row27823Orientation.signs box27823_9_gram20_run0 0 0 1 11 (104965365732326) true = box27823_9_gram20_right := by decide +kernel

private theorem box27823_9_gram21_run : box27823_9_gram20_left.bind (run row27823Orientation.signs 0 0x0) = box27823_9_gram20_left :=
  run_from_zero row27823Orientation.signs 0 box27823_9_gram20_left

private def box27823_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram20_left 0 0 3 11 (-60982866599304) false).map Grid.toRows)
private def box27823_9_gram21_left : Option (Grid 12) := box27823_9_gram21_leftRows.map Grid.ofRows
private theorem box27823_9_gram21_left_eq : splitChild? row27823Orientation.signs box27823_9_gram20_left 0 0 3 11 (-60982866599304) false = box27823_9_gram21_left := by decide +kernel

private def box27823_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram20_left 0 0 3 11 (-60982866599304) true).map Grid.toRows)
private def box27823_9_gram21_right : Option (Grid 12) := box27823_9_gram21_rightRows.map Grid.ofRows
private theorem box27823_9_gram21_right_eq : splitChild? row27823Orientation.signs box27823_9_gram20_left 0 0 3 11 (-60982866599304) true = box27823_9_gram21_right := by decide +kernel

private theorem box27823_9_gram22_run : box27823_9_gram21_left.bind (run row27823Orientation.signs 0 0x0) = box27823_9_gram21_left :=
  run_from_zero row27823Orientation.signs 0 box27823_9_gram21_left

private def box27823_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram21_left 0 0 1 11 (70001647068899) false).map Grid.toRows)
private def box27823_9_gram22_left : Option (Grid 12) := box27823_9_gram22_leftRows.map Grid.ofRows
private theorem box27823_9_gram22_left_eq : splitChild? row27823Orientation.signs box27823_9_gram21_left 0 0 1 11 (70001647068899) false = box27823_9_gram22_left := by decide +kernel

private def box27823_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram21_left 0 0 1 11 (70001647068899) true).map Grid.toRows)
private def box27823_9_gram22_right : Option (Grid 12) := box27823_9_gram22_rightRows.map Grid.ofRows
private theorem box27823_9_gram22_right_eq : splitChild? row27823Orientation.signs box27823_9_gram21_left 0 0 1 11 (70001647068899) true = box27823_9_gram22_right := by decide +kernel

private def box27823_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram22_left.bind (run row27823Orientation.signs 15 0x213032b1b251213032102130321032b1b25121b0b251b051502121b5b031))).map Grid.toRows)
private def box27823_9_gram23_run0 : Option (Grid 12) := box27823_9_gram23_run0Rows.map Grid.ofRows
private theorem box27823_9_gram23_run0_eq : (box27823_9_gram22_left.bind (run row27823Orientation.signs 15 0x213032b1b251213032102130321032b1b25121b0b251b051502121b5b031)) = box27823_9_gram23_run0 := by decide +kernel

private theorem box27823_9_gram23_run : box27823_9_gram22_left.bind (run row27823Orientation.signs 15 0x213032b1b251213032102130321032b1b25121b0b251b051502121b5b031) = box27823_9_gram23_run0 :=
  box27823_9_gram23_run0_eq

private def box27823_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram23_run0 0 0 3 11 (-79815596467999) false).map Grid.toRows)
private def box27823_9_gram23_left : Option (Grid 12) := box27823_9_gram23_leftRows.map Grid.ofRows
private theorem box27823_9_gram23_left_eq : splitChild? row27823Orientation.signs box27823_9_gram23_run0 0 0 3 11 (-79815596467999) false = box27823_9_gram23_left := by decide +kernel

private def box27823_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram23_run0 0 0 3 11 (-79815596467999) true).map Grid.toRows)
private def box27823_9_gram23_right : Option (Grid 12) := box27823_9_gram23_rightRows.map Grid.ofRows
private theorem box27823_9_gram23_right_eq : splitChild? row27823Orientation.signs box27823_9_gram23_run0 0 0 3 11 (-79815596467999) true = box27823_9_gram23_right := by decide +kernel

private def box27823_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram23_left.bind (run row27823Orientation.signs 3 0x98b392535021))).map Grid.toRows)
private def box27823_9_gram24_run0 : Option (Grid 12) := box27823_9_gram24_run0Rows.map Grid.ofRows
private theorem box27823_9_gram24_run0_eq : (box27823_9_gram23_left.bind (run row27823Orientation.signs 3 0x98b392535021)) = box27823_9_gram24_run0 := by decide +kernel

private theorem box27823_9_gram24_run : box27823_9_gram23_left.bind (run row27823Orientation.signs 3 0x98b392535021) = box27823_9_gram24_run0 :=
  box27823_9_gram24_run0_eq

private def box27823_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram24_run0 0 0 1 11 (52519787737185) false).map Grid.toRows)
private def box27823_9_gram24_left : Option (Grid 12) := box27823_9_gram24_leftRows.map Grid.ofRows
private theorem box27823_9_gram24_left_eq : splitChild? row27823Orientation.signs box27823_9_gram24_run0 0 0 1 11 (52519787737185) false = box27823_9_gram24_left := by decide +kernel

private def box27823_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram24_run0 0 0 1 11 (52519787737185) true).map Grid.toRows)
private def box27823_9_gram24_right : Option (Grid 12) := box27823_9_gram24_rightRows.map Grid.ofRows
private theorem box27823_9_gram24_right_eq : splitChild? row27823Orientation.signs box27823_9_gram24_run0 0 0 1 11 (52519787737185) true = box27823_9_gram24_right := by decide +kernel

private def box27823_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram24_left.bind (run row27823Orientation.signs 2 0x10b3b051))).map Grid.toRows)
private def box27823_9_gram25_run0 : Option (Grid 12) := box27823_9_gram25_run0Rows.map Grid.ofRows
private theorem box27823_9_gram25_run0_eq : (box27823_9_gram24_left.bind (run row27823Orientation.signs 2 0x10b3b051)) = box27823_9_gram25_run0 := by decide +kernel

private theorem box27823_9_gram25_run : box27823_9_gram24_left.bind (run row27823Orientation.signs 2 0x10b3b051) = box27823_9_gram25_run0 :=
  box27823_9_gram25_run0_eq

def box27823_9_gram25 : Tree 12 := .close 2 0x10b3b051
private theorem box27823_9_gram25_checked : box27823_9_gram25.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box27823_9_gram25_run (by decide +kernel)

private def box27823_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram24_right.bind (run row27823Orientation.signs 32 0x63b965b396836053632063b996836053632063b9968360536320321063b99683605321b063205310321063b99653605365b232b1b251b051502121b063205310321063b995b396536053b251b051502121b063205310321063b99653605365b263b995b3965332b1b251b051502121b063205310321063b995b3965365b232b1b251b051502121b0632053103210b210605232b150b1b251b051b031))).map Grid.toRows)
private def box27823_9_gram26_run0 : Option (Grid 12) := box27823_9_gram26_run0Rows.map Grid.ofRows
private theorem box27823_9_gram26_run0_eq : (box27823_9_gram24_right.bind (run row27823Orientation.signs 32 0x63b965b396836053632063b996836053632063b9968360536320321063b99683605321b063205310321063b99653605365b232b1b251b051502121b063205310321063b995b396536053b251b051502121b063205310321063b99653605365b263b995b3965332b1b251b051502121b063205310321063b995b3965365b232b1b251b051502121b0632053103210b210605232b150b1b251b051b031)) = box27823_9_gram26_run0 := by decide +kernel

private def box27823_9_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram26_run0.bind (run row27823Orientation.signs 32 0x63b965b396836053632063b996836053632063b9968360536320321063b99683605321b063205310321063b99653605365b232b1b251b051502121b063205310321063b995b396536053b251b051502121b063205310321063b99653))).map Grid.toRows)
private def box27823_9_gram26_run32 : Option (Grid 12) := box27823_9_gram26_run32Rows.map Grid.ofRows
private theorem box27823_9_gram26_run32_eq : (box27823_9_gram26_run0.bind (run row27823Orientation.signs 32 0x63b965b396836053632063b996836053632063b9968360536320321063b99683605321b063205310321063b99653605365b232b1b251b051502121b063205310321063b995b396536053b251b051502121b063205310321063b99653)) = box27823_9_gram26_run32 := by decide +kernel

private def box27823_9_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram26_run32.bind (run row27823Orientation.signs 14 0x63b965b396836053632063b996836053632063b99683605363203210))).map Grid.toRows)
private def box27823_9_gram26_run64 : Option (Grid 12) := box27823_9_gram26_run64Rows.map Grid.ofRows
private theorem box27823_9_gram26_run64_eq : (box27823_9_gram26_run32.bind (run row27823Orientation.signs 14 0x63b965b396836053632063b996836053632063b99683605363203210)) = box27823_9_gram26_run64 := by decide +kernel

private theorem box27823_9_gram26_run : box27823_9_gram24_right.bind (run row27823Orientation.signs 78 0x63b965b396836053632063b996836053632063b9968360536320321063b99683605321b063205310321063b99653605365b232b1b251b051502121b063205310321063b995b396536053b251b051502121b063205310321063b99653605365b263b995b3965332b1b251b051502121b063205310321063b995b3965365b232b1b251b051502121b0632053103210b210605232b150b1b251b051b031) = box27823_9_gram26_run64 :=
  run_from_eq row27823Orientation.signs 32 46 0x63b965b396836053632063b996836053632063b9968360536320321063b99683605321b063205310321063b99653605365b232b1b251b051502121b063205310321063b995b396536053b251b051502121b063205310321063b99653605365b263b995b3965332b1b251b051502121b063205310321063b995b3965365b232b1b251b051502121b0632053103210b210605232b150b1b251b051b031 box27823_9_gram26_run0_eq (run_from_eq row27823Orientation.signs 32 14 0x63b965b396836053632063b996836053632063b9968360536320321063b99683605321b063205310321063b99653605365b232b1b251b051502121b063205310321063b995b396536053b251b051502121b063205310321063b99653 box27823_9_gram26_run32_eq (box27823_9_gram26_run64_eq))

private def box27823_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram26_run64 0 0 3 11 (-89231961402347) false).map Grid.toRows)
private def box27823_9_gram26_left : Option (Grid 12) := box27823_9_gram26_leftRows.map Grid.ofRows
private theorem box27823_9_gram26_left_eq : splitChild? row27823Orientation.signs box27823_9_gram26_run64 0 0 3 11 (-89231961402347) false = box27823_9_gram26_left := by decide +kernel

private def box27823_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram26_run64 0 0 3 11 (-89231961402347) true).map Grid.toRows)
private def box27823_9_gram26_right : Option (Grid 12) := box27823_9_gram26_rightRows.map Grid.ofRows
private theorem box27823_9_gram26_right_eq : splitChild? row27823Orientation.signs box27823_9_gram26_run64 0 0 3 11 (-89231961402347) true = box27823_9_gram26_right := by decide +kernel

private def box27823_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram26_left.bind (run row27823Orientation.signs 20 0xa532a5b1a341ba21a18484938193a182a37282b14391a28173b8a19498b391b381b3b75353b143b1))).map Grid.toRows)
private def box27823_9_gram27_run0 : Option (Grid 12) := box27823_9_gram27_run0Rows.map Grid.ofRows
private theorem box27823_9_gram27_run0_eq : (box27823_9_gram26_left.bind (run row27823Orientation.signs 20 0xa532a5b1a341ba21a18484938193a182a37282b14391a28173b8a19498b391b381b3b75353b143b1)) = box27823_9_gram27_run0 := by decide +kernel

private theorem box27823_9_gram27_run : box27823_9_gram26_left.bind (run row27823Orientation.signs 20 0xa532a5b1a341ba21a18484938193a182a37282b14391a28173b8a19498b391b381b3b75353b143b1) = box27823_9_gram27_run0 :=
  box27823_9_gram27_run0_eq

def box27823_9_gram27 : Tree 12 := .close 20 0xa532a5b1a341ba21a18484938193a182a37282b14391a28173b8a19498b391b381b3b75353b143b1
private theorem box27823_9_gram27_checked : box27823_9_gram27.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box27823_9_gram27_run (by decide +kernel)

private def box27823_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram26_right.bind (run row27823Orientation.signs 21 0xb162613261b021306320b21063b932b992b692b361b39653605365b260b253b152b132b1b231b0316320))).map Grid.toRows)
private def box27823_9_gram28_run0 : Option (Grid 12) := box27823_9_gram28_run0Rows.map Grid.ofRows
private theorem box27823_9_gram28_run0_eq : (box27823_9_gram26_right.bind (run row27823Orientation.signs 21 0xb162613261b021306320b21063b932b992b692b361b39653605365b260b253b152b132b1b231b0316320)) = box27823_9_gram28_run0 := by decide +kernel

private theorem box27823_9_gram28_run : box27823_9_gram26_right.bind (run row27823Orientation.signs 21 0xb162613261b021306320b21063b932b992b692b361b39653605365b260b253b152b132b1b231b0316320) = box27823_9_gram28_run0 :=
  box27823_9_gram28_run0_eq

def box27823_9_gram28 : Tree 12 := .close 21 0xb162613261b021306320b21063b932b992b692b361b39653605365b260b253b152b132b1b231b0316320
private theorem box27823_9_gram28_checked : box27823_9_gram28.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box27823_9_gram28_run (by decide +kernel)

def box27823_9_gram26 : Tree 12 := .split 78 0x63b965b396836053632063b996836053632063b9968360536320321063b99683605321b063205310321063b99653605365b232b1b251b051502121b063205310321063b995b396536053b251b051502121b063205310321063b99653605365b263b995b3965332b1b251b051502121b063205310321063b995b3965365b232b1b251b051502121b0632053103210b210605232b150b1b251b051b031 3 11 (-89231961402347) box27823_9_gram27 box27823_9_gram28
private theorem box27823_9_gram26_checked : box27823_9_gram26.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box27823_9_gram26_run box27823_9_gram26_left_eq box27823_9_gram26_right_eq box27823_9_gram27_checked box27823_9_gram28_checked

def box27823_9_gram24 : Tree 12 := .split 3 0x98b392535021 1 11 (52519787737185) box27823_9_gram25 box27823_9_gram26
private theorem box27823_9_gram24_checked : box27823_9_gram24.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram23_left = true :=
  Tree.checkToFrom_split_eq box27823_9_gram24_run box27823_9_gram24_left_eq box27823_9_gram24_right_eq box27823_9_gram25_checked box27823_9_gram26_checked

private def box27823_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram23_right.bind (run row27823Orientation.signs 24 0xb162613232b1b251b231632161b021306320321063b861b881b321b360b2b15232b1b251b051b231b031502121303210))).map Grid.toRows)
private def box27823_9_gram29_run0 : Option (Grid 12) := box27823_9_gram29_run0Rows.map Grid.ofRows
private theorem box27823_9_gram29_run0_eq : (box27823_9_gram23_right.bind (run row27823Orientation.signs 24 0xb162613232b1b251b231632161b021306320321063b861b881b321b360b2b15232b1b251b051b231b031502121303210)) = box27823_9_gram29_run0 := by decide +kernel

private theorem box27823_9_gram29_run : box27823_9_gram23_right.bind (run row27823Orientation.signs 24 0xb162613232b1b251b231632161b021306320321063b861b881b321b360b2b15232b1b251b051b231b031502121303210) = box27823_9_gram29_run0 :=
  box27823_9_gram29_run0_eq

def box27823_9_gram29 : Tree 12 := .close 24 0xb162613232b1b251b231632161b021306320321063b861b881b321b360b2b15232b1b251b051b231b031502121303210
private theorem box27823_9_gram29_checked : box27823_9_gram29.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box27823_9_gram29_run (by decide +kernel)

def box27823_9_gram23 : Tree 12 := .split 15 0x213032b1b251213032102130321032b1b25121b0b251b051502121b5b031 3 11 (-79815596467999) box27823_9_gram24 box27823_9_gram29
private theorem box27823_9_gram23_checked : box27823_9_gram23.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box27823_9_gram23_run box27823_9_gram23_left_eq box27823_9_gram23_right_eq box27823_9_gram24_checked box27823_9_gram29_checked

private def box27823_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram22_right.bind (run row27823Orientation.signs 1 0xb041))).map Grid.toRows)
private def box27823_9_gram30_run0 : Option (Grid 12) := box27823_9_gram30_run0Rows.map Grid.ofRows
private theorem box27823_9_gram30_run0_eq : (box27823_9_gram22_right.bind (run row27823Orientation.signs 1 0xb041)) = box27823_9_gram30_run0 := by decide +kernel

private theorem box27823_9_gram30_run : box27823_9_gram22_right.bind (run row27823Orientation.signs 1 0xb041) = box27823_9_gram30_run0 :=
  box27823_9_gram30_run0_eq

private def box27823_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram30_run0 0 0 3 11 (-79815596467999) false).map Grid.toRows)
private def box27823_9_gram30_left : Option (Grid 12) := box27823_9_gram30_leftRows.map Grid.ofRows
private theorem box27823_9_gram30_left_eq : splitChild? row27823Orientation.signs box27823_9_gram30_run0 0 0 3 11 (-79815596467999) false = box27823_9_gram30_left := by decide +kernel

private def box27823_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram30_run0 0 0 3 11 (-79815596467999) true).map Grid.toRows)
private def box27823_9_gram30_right : Option (Grid 12) := box27823_9_gram30_rightRows.map Grid.ofRows
private theorem box27823_9_gram30_right_eq : splitChild? row27823Orientation.signs box27823_9_gram30_run0 0 0 3 11 (-79815596467999) true = box27823_9_gram30_right := by decide +kernel

private def box27823_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram30_left.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_9_gram31_run0 : Option (Grid 12) := box27823_9_gram31_run0Rows.map Grid.ofRows
private theorem box27823_9_gram31_run0_eq : (box27823_9_gram30_left.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_9_gram31_run0 := by decide +kernel

private theorem box27823_9_gram31_run : box27823_9_gram30_left.bind (run row27823Orientation.signs 1 0x98b3) = box27823_9_gram31_run0 :=
  box27823_9_gram31_run0_eq

private def box27823_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram31_run0 0 0 1 11 (87483506400612) false).map Grid.toRows)
private def box27823_9_gram31_left : Option (Grid 12) := box27823_9_gram31_leftRows.map Grid.ofRows
private theorem box27823_9_gram31_left_eq : splitChild? row27823Orientation.signs box27823_9_gram31_run0 0 0 1 11 (87483506400612) false = box27823_9_gram31_left := by decide +kernel

private def box27823_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram31_run0 0 0 1 11 (87483506400612) true).map Grid.toRows)
private def box27823_9_gram31_right : Option (Grid 12) := box27823_9_gram31_rightRows.map Grid.ofRows
private theorem box27823_9_gram31_right_eq : splitChild? row27823Orientation.signs box27823_9_gram31_run0 0 0 1 11 (87483506400612) true = box27823_9_gram31_right := by decide +kernel

private def box27823_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram31_left.bind (run row27823Orientation.signs 3 0x91b881b384b1))).map Grid.toRows)
private def box27823_9_gram32_run0 : Option (Grid 12) := box27823_9_gram32_run0Rows.map Grid.ofRows
private theorem box27823_9_gram32_run0_eq : (box27823_9_gram31_left.bind (run row27823Orientation.signs 3 0x91b881b384b1)) = box27823_9_gram32_run0 := by decide +kernel

private theorem box27823_9_gram32_run : box27823_9_gram31_left.bind (run row27823Orientation.signs 3 0x91b881b384b1) = box27823_9_gram32_run0 :=
  box27823_9_gram32_run0_eq

private def box27823_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram32_run0 0 0 3 11 (-89231961402347) false).map Grid.toRows)
private def box27823_9_gram32_left : Option (Grid 12) := box27823_9_gram32_leftRows.map Grid.ofRows
private theorem box27823_9_gram32_left_eq : splitChild? row27823Orientation.signs box27823_9_gram32_run0 0 0 3 11 (-89231961402347) false = box27823_9_gram32_left := by decide +kernel

private def box27823_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram32_run0 0 0 3 11 (-89231961402347) true).map Grid.toRows)
private def box27823_9_gram32_right : Option (Grid 12) := box27823_9_gram32_rightRows.map Grid.ofRows
private theorem box27823_9_gram32_right_eq : splitChild? row27823Orientation.signs box27823_9_gram32_run0 0 0 3 11 (-89231961402347) true = box27823_9_gram32_right := by decide +kernel

private def box27823_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram32_left.bind (run row27823Orientation.signs 20 0xa094a06260b1a981a28161a8a1848493819382b14391903161b021b098b391b3b25353b143b1b031))).map Grid.toRows)
private def box27823_9_gram33_run0 : Option (Grid 12) := box27823_9_gram33_run0Rows.map Grid.ofRows
private theorem box27823_9_gram33_run0_eq : (box27823_9_gram32_left.bind (run row27823Orientation.signs 20 0xa094a06260b1a981a28161a8a1848493819382b14391903161b021b098b391b3b25353b143b1b031)) = box27823_9_gram33_run0 := by decide +kernel

private theorem box27823_9_gram33_run : box27823_9_gram32_left.bind (run row27823Orientation.signs 20 0xa094a06260b1a981a28161a8a1848493819382b14391903161b021b098b391b3b25353b143b1b031) = box27823_9_gram33_run0 :=
  box27823_9_gram33_run0_eq

def box27823_9_gram33 : Tree 12 := .close 20 0xa094a06260b1a981a28161a8a1848493819382b14391903161b021b098b391b3b25353b143b1b031
private theorem box27823_9_gram33_checked : box27823_9_gram33.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box27823_9_gram33_run (by decide +kernel)

private def box27823_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram32_right.bind (run row27823Orientation.signs 26 0xa094a06260b1a981a281826121b061a8a18482b1b25161b021b0a19461b3a981b2514031849381934391903121b098b391b3b031))).map Grid.toRows)
private def box27823_9_gram34_run0 : Option (Grid 12) := box27823_9_gram34_run0Rows.map Grid.ofRows
private theorem box27823_9_gram34_run0_eq : (box27823_9_gram32_right.bind (run row27823Orientation.signs 26 0xa094a06260b1a981a281826121b061a8a18482b1b25161b021b0a19461b3a981b2514031849381934391903121b098b391b3b031)) = box27823_9_gram34_run0 := by decide +kernel

private theorem box27823_9_gram34_run : box27823_9_gram32_right.bind (run row27823Orientation.signs 26 0xa094a06260b1a981a281826121b061a8a18482b1b25161b021b0a19461b3a981b2514031849381934391903121b098b391b3b031) = box27823_9_gram34_run0 :=
  box27823_9_gram34_run0_eq

def box27823_9_gram34 : Tree 12 := .close 26 0xa094a06260b1a981a281826121b061a8a18482b1b25161b021b0a19461b3a981b2514031849381934391903121b098b391b3b031
private theorem box27823_9_gram34_checked : box27823_9_gram34.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box27823_9_gram34_run (by decide +kernel)

def box27823_9_gram32 : Tree 12 := .split 3 0x91b881b384b1 3 11 (-89231961402347) box27823_9_gram33 box27823_9_gram34
private theorem box27823_9_gram32_checked : box27823_9_gram32.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram31_left = true :=
  Tree.checkToFrom_split_eq box27823_9_gram32_run box27823_9_gram32_left_eq box27823_9_gram32_right_eq box27823_9_gram33_checked box27823_9_gram34_checked

private def box27823_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram31_right.bind (run row27823Orientation.signs 9 0x32104031a1b861b8849384b143b1ba81b041))).map Grid.toRows)
private def box27823_9_gram35_run0 : Option (Grid 12) := box27823_9_gram35_run0Rows.map Grid.ofRows
private theorem box27823_9_gram35_run0_eq : (box27823_9_gram31_right.bind (run row27823Orientation.signs 9 0x32104031a1b861b8849384b143b1ba81b041)) = box27823_9_gram35_run0 := by decide +kernel

private theorem box27823_9_gram35_run : box27823_9_gram31_right.bind (run row27823Orientation.signs 9 0x32104031a1b861b8849384b143b1ba81b041) = box27823_9_gram35_run0 :=
  box27823_9_gram35_run0_eq

private def box27823_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram35_run0 0 0 3 11 (-89231961402347) false).map Grid.toRows)
private def box27823_9_gram35_left : Option (Grid 12) := box27823_9_gram35_leftRows.map Grid.ofRows
private theorem box27823_9_gram35_left_eq : splitChild? row27823Orientation.signs box27823_9_gram35_run0 0 0 3 11 (-89231961402347) false = box27823_9_gram35_left := by decide +kernel

private def box27823_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram35_run0 0 0 3 11 (-89231961402347) true).map Grid.toRows)
private def box27823_9_gram35_right : Option (Grid 12) := box27823_9_gram35_rightRows.map Grid.ofRows
private theorem box27823_9_gram35_right_eq : splitChild? row27823Orientation.signs box27823_9_gram35_run0 0 0 3 11 (-89231961402347) true = box27823_9_gram35_right := by decide +kernel

private def box27823_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram35_left.bind (run row27823Orientation.signs 32 0xb083b253a0625341a2b0549060b480a4a394a094a9b395b3b083b253a0625341a2b05490a31080a4a09495b39083b253a0625341a2b0549080a4a0949083a372a062a2b0321021a780a4a062a981a2b095b3b253a253a0625341914060b4a394a094a5b154b1a2b1a981a041549064a861a8a18484939083809140313250215073b871b598b391b380b3b493b753b25343b150b1b031))).map Grid.toRows)
private def box27823_9_gram36_run0 : Option (Grid 12) := box27823_9_gram36_run0Rows.map Grid.ofRows
private theorem box27823_9_gram36_run0_eq : (box27823_9_gram35_left.bind (run row27823Orientation.signs 32 0xb083b253a0625341a2b0549060b480a4a394a094a9b395b3b083b253a0625341a2b05490a31080a4a09495b39083b253a0625341a2b0549080a4a0949083a372a062a2b0321021a780a4a062a981a2b095b3b253a253a0625341914060b4a394a094a5b154b1a2b1a981a041549064a861a8a18484939083809140313250215073b871b598b391b380b3b493b753b25343b150b1b031)) = box27823_9_gram36_run0 := by decide +kernel

private def box27823_9_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram36_run0.bind (run row27823Orientation.signs 32 0xb083b253a0625341a2b0549060b480a4a394a094a9b395b3b083b253a0625341a2b05490a31080a4a09495b39083b253a0625341a2b0549080a4a0949083a372a062a2b0321021a780a4a062a981a2b095b3b253a253))).map Grid.toRows)
private def box27823_9_gram36_run32 : Option (Grid 12) := box27823_9_gram36_run32Rows.map Grid.ofRows
private theorem box27823_9_gram36_run32_eq : (box27823_9_gram36_run0.bind (run row27823Orientation.signs 32 0xb083b253a0625341a2b0549060b480a4a394a094a9b395b3b083b253a0625341a2b05490a31080a4a09495b39083b253a0625341a2b0549080a4a0949083a372a062a2b0321021a780a4a062a981a2b095b3b253a253)) = box27823_9_gram36_run32 := by decide +kernel

private def box27823_9_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram36_run32.bind (run row27823Orientation.signs 11 0xb083b253a0625341a2b0549060b480a4a394a094a9b3))).map Grid.toRows)
private def box27823_9_gram36_run64 : Option (Grid 12) := box27823_9_gram36_run64Rows.map Grid.ofRows
private theorem box27823_9_gram36_run64_eq : (box27823_9_gram36_run32.bind (run row27823Orientation.signs 11 0xb083b253a0625341a2b0549060b480a4a394a094a9b3)) = box27823_9_gram36_run64 := by decide +kernel

private theorem box27823_9_gram36_run : box27823_9_gram35_left.bind (run row27823Orientation.signs 75 0xb083b253a0625341a2b0549060b480a4a394a094a9b395b3b083b253a0625341a2b05490a31080a4a09495b39083b253a0625341a2b0549080a4a0949083a372a062a2b0321021a780a4a062a981a2b095b3b253a253a0625341914060b4a394a094a5b154b1a2b1a981a041549064a861a8a18484939083809140313250215073b871b598b391b380b3b493b753b25343b150b1b031) = box27823_9_gram36_run64 :=
  run_from_eq row27823Orientation.signs 32 43 0xb083b253a0625341a2b0549060b480a4a394a094a9b395b3b083b253a0625341a2b05490a31080a4a09495b39083b253a0625341a2b0549080a4a0949083a372a062a2b0321021a780a4a062a981a2b095b3b253a253a0625341914060b4a394a094a5b154b1a2b1a981a041549064a861a8a18484939083809140313250215073b871b598b391b380b3b493b753b25343b150b1b031 box27823_9_gram36_run0_eq (run_from_eq row27823Orientation.signs 32 11 0xb083b253a0625341a2b0549060b480a4a394a094a9b395b3b083b253a0625341a2b05490a31080a4a09495b39083b253a0625341a2b0549080a4a0949083a372a062a2b0321021a780a4a062a981a2b095b3b253a253 box27823_9_gram36_run32_eq (box27823_9_gram36_run64_eq))

private def box27823_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram36_run64 0 0 1 11 (96224436066469) false).map Grid.toRows)
private def box27823_9_gram36_left : Option (Grid 12) := box27823_9_gram36_leftRows.map Grid.ofRows
private theorem box27823_9_gram36_left_eq : splitChild? row27823Orientation.signs box27823_9_gram36_run64 0 0 1 11 (96224436066469) false = box27823_9_gram36_left := by decide +kernel

private def box27823_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram36_run64 0 0 1 11 (96224436066469) true).map Grid.toRows)
private def box27823_9_gram36_right : Option (Grid 12) := box27823_9_gram36_rightRows.map Grid.ofRows
private theorem box27823_9_gram36_right_eq : splitChild? row27823Orientation.signs box27823_9_gram36_run64 0 0 1 11 (96224436066469) true = box27823_9_gram36_right := by decide +kernel

private def box27823_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram36_left.bind (run row27823Orientation.signs 9 0xa094a9b39083a06280b160b1b031a2b0a310))).map Grid.toRows)
private def box27823_9_gram37_run0 : Option (Grid 12) := box27823_9_gram37_run0Rows.map Grid.ofRows
private theorem box27823_9_gram37_run0_eq : (box27823_9_gram36_left.bind (run row27823Orientation.signs 9 0xa094a9b39083a06280b160b1b031a2b0a310)) = box27823_9_gram37_run0 := by decide +kernel

private theorem box27823_9_gram37_run : box27823_9_gram36_left.bind (run row27823Orientation.signs 9 0xa094a9b39083a06280b160b1b031a2b0a310) = box27823_9_gram37_run0 :=
  box27823_9_gram37_run0_eq

def box27823_9_gram37 : Tree 12 := .close 9 0xa094a9b39083a06280b160b1b031a2b0a310
private theorem box27823_9_gram37_checked : box27823_9_gram37.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram36_left = true :=
  Tree.checkToFrom_close_eq box27823_9_gram37_run (by decide +kernel)

private def box27823_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram36_right.bind (run row27823Orientation.signs 14 0xa062a2312130a310321021a771b560b4a394a184b493849384b143b1))).map Grid.toRows)
private def box27823_9_gram38_run0 : Option (Grid 12) := box27823_9_gram38_run0Rows.map Grid.ofRows
private theorem box27823_9_gram38_run0_eq : (box27823_9_gram36_right.bind (run row27823Orientation.signs 14 0xa062a2312130a310321021a771b560b4a394a184b493849384b143b1)) = box27823_9_gram38_run0 := by decide +kernel

private theorem box27823_9_gram38_run : box27823_9_gram36_right.bind (run row27823Orientation.signs 14 0xa062a2312130a310321021a771b560b4a394a184b493849384b143b1) = box27823_9_gram38_run0 :=
  box27823_9_gram38_run0_eq

def box27823_9_gram38 : Tree 12 := .close 14 0xa062a2312130a310321021a771b560b4a394a184b493849384b143b1
private theorem box27823_9_gram38_checked : box27823_9_gram38.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box27823_9_gram38_run (by decide +kernel)

def box27823_9_gram36 : Tree 12 := .split 75 0xb083b253a0625341a2b0549060b480a4a394a094a9b395b3b083b253a0625341a2b05490a31080a4a09495b39083b253a0625341a2b0549080a4a0949083a372a062a2b0321021a780a4a062a981a2b095b3b253a253a0625341914060b4a394a094a5b154b1a2b1a981a041549064a861a8a18484939083809140313250215073b871b598b391b380b3b493b753b25343b150b1b031 1 11 (96224436066469) box27823_9_gram37 box27823_9_gram38
private theorem box27823_9_gram36_checked : box27823_9_gram36.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram35_left = true :=
  Tree.checkToFrom_split_eq box27823_9_gram36_run box27823_9_gram36_left_eq box27823_9_gram36_right_eq box27823_9_gram37_checked box27823_9_gram38_checked

private def box27823_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram35_right.bind (run row27823Orientation.signs 32 0x8043408184a0a8408130431040a880a48094a062a2b084a0a06280a1a2b060a8a062a2b060a8a062a2b060a8a094a06260b18091a981a2b0914061a8a094a18484939053a06260b1ba81a981a281a04121b0a18498b395b391b381b380b3b25353b150b1b031))).map Grid.toRows)
private def box27823_9_gram39_run0 : Option (Grid 12) := box27823_9_gram39_run0Rows.map Grid.ofRows
private theorem box27823_9_gram39_run0_eq : (box27823_9_gram35_right.bind (run row27823Orientation.signs 32 0x8043408184a0a8408130431040a880a48094a062a2b084a0a06280a1a2b060a8a062a2b060a8a062a2b060a8a094a06260b18091a981a2b0914061a8a094a18484939053a06260b1ba81a981a281a04121b0a18498b395b391b381b380b3b25353b150b1b031)) = box27823_9_gram39_run0 := by decide +kernel

private def box27823_9_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram39_run0.bind (run row27823Orientation.signs 19 0x8043408184a0a8408130431040a880a48094a062a2b084a0a06280a1a2b060a8a062a2b060a8))).map Grid.toRows)
private def box27823_9_gram39_run32 : Option (Grid 12) := box27823_9_gram39_run32Rows.map Grid.ofRows
private theorem box27823_9_gram39_run32_eq : (box27823_9_gram39_run0.bind (run row27823Orientation.signs 19 0x8043408184a0a8408130431040a880a48094a062a2b084a0a06280a1a2b060a8a062a2b060a8)) = box27823_9_gram39_run32 := by decide +kernel

private theorem box27823_9_gram39_run : box27823_9_gram35_right.bind (run row27823Orientation.signs 51 0x8043408184a0a8408130431040a880a48094a062a2b084a0a06280a1a2b060a8a062a2b060a8a062a2b060a8a094a06260b18091a981a2b0914061a8a094a18484939053a06260b1ba81a981a281a04121b0a18498b395b391b381b380b3b25353b150b1b031) = box27823_9_gram39_run32 :=
  run_from_eq row27823Orientation.signs 32 19 0x8043408184a0a8408130431040a880a48094a062a2b084a0a06280a1a2b060a8a062a2b060a8a062a2b060a8a094a06260b18091a981a2b0914061a8a094a18484939053a06260b1ba81a981a281a04121b0a18498b395b391b381b380b3b25353b150b1b031 box27823_9_gram39_run0_eq (box27823_9_gram39_run32_eq)

def box27823_9_gram39 : Tree 12 := .close 51 0x8043408184a0a8408130431040a880a48094a062a2b084a0a06280a1a2b060a8a062a2b060a8a062a2b060a8a094a06260b18091a981a2b0914061a8a094a18484939053a06260b1ba81a981a281a04121b0a18498b395b391b381b380b3b25353b150b1b031
private theorem box27823_9_gram39_checked : box27823_9_gram39.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box27823_9_gram39_run (by decide +kernel)

def box27823_9_gram35 : Tree 12 := .split 9 0x32104031a1b861b8849384b143b1ba81b041 3 11 (-89231961402347) box27823_9_gram36 box27823_9_gram39
private theorem box27823_9_gram35_checked : box27823_9_gram35.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram31_right = true :=
  Tree.checkToFrom_split_eq box27823_9_gram35_run box27823_9_gram35_left_eq box27823_9_gram35_right_eq box27823_9_gram36_checked box27823_9_gram39_checked

def box27823_9_gram31 : Tree 12 := .split 1 0x98b3 1 11 (87483506400612) box27823_9_gram32 box27823_9_gram35
private theorem box27823_9_gram31_checked : box27823_9_gram31.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram30_left = true :=
  Tree.checkToFrom_split_eq box27823_9_gram31_run box27823_9_gram31_left_eq box27823_9_gram31_right_eq box27823_9_gram32_checked box27823_9_gram35_checked

private def box27823_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram30_right.bind (run row27823Orientation.signs 2 0x859398b3))).map Grid.toRows)
private def box27823_9_gram40_run0 : Option (Grid 12) := box27823_9_gram40_run0Rows.map Grid.ofRows
private theorem box27823_9_gram40_run0_eq : (box27823_9_gram30_right.bind (run row27823Orientation.signs 2 0x859398b3)) = box27823_9_gram40_run0 := by decide +kernel

private theorem box27823_9_gram40_run : box27823_9_gram30_right.bind (run row27823Orientation.signs 2 0x859398b3) = box27823_9_gram40_run0 :=
  box27823_9_gram40_run0_eq

private def box27823_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram40_run0 0 0 1 11 (87483506400612) false).map Grid.toRows)
private def box27823_9_gram40_left : Option (Grid 12) := box27823_9_gram40_leftRows.map Grid.ofRows
private theorem box27823_9_gram40_left_eq : splitChild? row27823Orientation.signs box27823_9_gram40_run0 0 0 1 11 (87483506400612) false = box27823_9_gram40_left := by decide +kernel

private def box27823_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram40_run0 0 0 1 11 (87483506400612) true).map Grid.toRows)
private def box27823_9_gram40_right : Option (Grid 12) := box27823_9_gram40_rightRows.map Grid.ofRows
private theorem box27823_9_gram40_right_eq : splitChild? row27823Orientation.signs box27823_9_gram40_run0 0 0 1 11 (87483506400612) true = box27823_9_gram40_right := by decide +kernel

private def box27823_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram40_left.bind (run row27823Orientation.signs 12 0xb251321061b861b021b0b25121b0b21091b881b3b251b031))).map Grid.toRows)
private def box27823_9_gram41_run0 : Option (Grid 12) := box27823_9_gram41_run0Rows.map Grid.ofRows
private theorem box27823_9_gram41_run0_eq : (box27823_9_gram40_left.bind (run row27823Orientation.signs 12 0xb251321061b861b021b0b25121b0b21091b881b3b251b031)) = box27823_9_gram41_run0 := by decide +kernel

private theorem box27823_9_gram41_run : box27823_9_gram40_left.bind (run row27823Orientation.signs 12 0xb251321061b861b021b0b25121b0b21091b881b3b251b031) = box27823_9_gram41_run0 :=
  box27823_9_gram41_run0_eq

private def box27823_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram41_run0 0 0 3 11 (-70399231533652) false).map Grid.toRows)
private def box27823_9_gram41_left : Option (Grid 12) := box27823_9_gram41_leftRows.map Grid.ofRows
private theorem box27823_9_gram41_left_eq : splitChild? row27823Orientation.signs box27823_9_gram41_run0 0 0 3 11 (-70399231533652) false = box27823_9_gram41_left := by decide +kernel

private def box27823_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram41_run0 0 0 3 11 (-70399231533652) true).map Grid.toRows)
private def box27823_9_gram41_right : Option (Grid 12) := box27823_9_gram41_rightRows.map Grid.ofRows
private theorem box27823_9_gram41_right_eq : splitChild? row27823Orientation.signs box27823_9_gram41_run0 0 0 3 11 (-70399231533652) true = box27823_9_gram41_right := by decide +kernel

private def box27823_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram41_left.bind (run row27823Orientation.signs 32 0xa08480a2a062803232b160b182a1a281a081b2618261a82161a8a18482b3849032104031819332b143918091903161b021b0a086a19498b391b380b360b1b031))).map Grid.toRows)
private def box27823_9_gram42_run0 : Option (Grid 12) := box27823_9_gram42_run0Rows.map Grid.ofRows
private theorem box27823_9_gram42_run0_eq : (box27823_9_gram41_left.bind (run row27823Orientation.signs 32 0xa08480a2a062803232b160b182a1a281a081b2618261a82161a8a18482b3849032104031819332b143918091903161b021b0a086a19498b391b380b360b1b031)) = box27823_9_gram42_run0 := by decide +kernel

private theorem box27823_9_gram42_run : box27823_9_gram41_left.bind (run row27823Orientation.signs 32 0xa08480a2a062803232b160b182a1a281a081b2618261a82161a8a18482b3849032104031819332b143918091903161b021b0a086a19498b391b380b360b1b031) = box27823_9_gram42_run0 :=
  box27823_9_gram42_run0_eq

def box27823_9_gram42 : Tree 12 := .close 32 0xa08480a2a062803232b160b182a1a281a081b2618261a82161a8a18482b3849032104031819332b143918091903161b021b0a086a19498b391b380b360b1b031
private theorem box27823_9_gram42_checked : box27823_9_gram42.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram41_left = true :=
  Tree.checkToFrom_close_eq box27823_9_gram42_run (by decide +kernel)

private def box27823_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram41_right.bind (run row27823Orientation.signs 25 0x321021a832b6a18482b332b1a281b261826161b021b084906320b21063b861b8b398a19498b391b381b380b332b160b1b031))).map Grid.toRows)
private def box27823_9_gram43_run0 : Option (Grid 12) := box27823_9_gram43_run0Rows.map Grid.ofRows
private theorem box27823_9_gram43_run0_eq : (box27823_9_gram41_right.bind (run row27823Orientation.signs 25 0x321021a832b6a18482b332b1a281b261826161b021b084906320b21063b861b8b398a19498b391b381b380b332b160b1b031)) = box27823_9_gram43_run0 := by decide +kernel

private theorem box27823_9_gram43_run : box27823_9_gram41_right.bind (run row27823Orientation.signs 25 0x321021a832b6a18482b332b1a281b261826161b021b084906320b21063b861b8b398a19498b391b381b380b332b160b1b031) = box27823_9_gram43_run0 :=
  box27823_9_gram43_run0_eq

def box27823_9_gram43 : Tree 12 := .close 25 0x321021a832b6a18482b332b1a281b261826161b021b084906320b21063b861b8b398a19498b391b381b380b332b160b1b031
private theorem box27823_9_gram43_checked : box27823_9_gram43.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram41_right = true :=
  Tree.checkToFrom_close_eq box27823_9_gram43_run (by decide +kernel)

def box27823_9_gram41 : Tree 12 := .split 12 0xb251321061b861b021b0b25121b0b21091b881b3b251b031 3 11 (-70399231533652) box27823_9_gram42 box27823_9_gram43
private theorem box27823_9_gram41_checked : box27823_9_gram41.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram40_left = true :=
  Tree.checkToFrom_split_eq box27823_9_gram41_run box27823_9_gram41_left_eq box27823_9_gram41_right_eq box27823_9_gram42_checked box27823_9_gram43_checked

private def box27823_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram40_right.bind (run row27823Orientation.signs 6 0x321021b0a1b861b8b253b031))).map Grid.toRows)
private def box27823_9_gram44_run0 : Option (Grid 12) := box27823_9_gram44_run0Rows.map Grid.ofRows
private theorem box27823_9_gram44_run0_eq : (box27823_9_gram40_right.bind (run row27823Orientation.signs 6 0x321021b0a1b861b8b253b031)) = box27823_9_gram44_run0 := by decide +kernel

private theorem box27823_9_gram44_run : box27823_9_gram40_right.bind (run row27823Orientation.signs 6 0x321021b0a1b861b8b253b031) = box27823_9_gram44_run0 :=
  box27823_9_gram44_run0_eq

private def box27823_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram44_run0 0 0 3 11 (-70399231533652) false).map Grid.toRows)
private def box27823_9_gram44_left : Option (Grid 12) := box27823_9_gram44_leftRows.map Grid.ofRows
private theorem box27823_9_gram44_left_eq : splitChild? row27823Orientation.signs box27823_9_gram44_run0 0 0 3 11 (-70399231533652) false = box27823_9_gram44_left := by decide +kernel

private def box27823_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram44_run0 0 0 3 11 (-70399231533652) true).map Grid.toRows)
private def box27823_9_gram44_right : Option (Grid 12) := box27823_9_gram44_rightRows.map Grid.ofRows
private theorem box27823_9_gram44_right_eq : splitChild? row27823Orientation.signs box27823_9_gram44_run0 0 0 3 11 (-70399231533652) true = box27823_9_gram44_right := by decide +kernel

private def box27823_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram44_left.bind (run row27823Orientation.signs 3 0x81b3b25353b1))).map Grid.toRows)
private def box27823_9_gram45_run0 : Option (Grid 12) := box27823_9_gram45_run0Rows.map Grid.ofRows
private theorem box27823_9_gram45_run0_eq : (box27823_9_gram44_left.bind (run row27823Orientation.signs 3 0x81b3b25353b1)) = box27823_9_gram45_run0 := by decide +kernel

private theorem box27823_9_gram45_run : box27823_9_gram44_left.bind (run row27823Orientation.signs 3 0x81b3b25353b1) = box27823_9_gram45_run0 :=
  box27823_9_gram45_run0_eq

private def box27823_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram45_run0 0 0 1 11 (96224436066469) false).map Grid.toRows)
private def box27823_9_gram45_left : Option (Grid 12) := box27823_9_gram45_leftRows.map Grid.ofRows
private theorem box27823_9_gram45_left_eq : splitChild? row27823Orientation.signs box27823_9_gram45_run0 0 0 1 11 (96224436066469) false = box27823_9_gram45_left := by decide +kernel

private def box27823_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram45_run0 0 0 1 11 (96224436066469) true).map Grid.toRows)
private def box27823_9_gram45_right : Option (Grid 12) := box27823_9_gram45_rightRows.map Grid.ofRows
private theorem box27823_9_gram45_right_eq : splitChild? row27823Orientation.signs box27823_9_gram45_run0 0 0 1 11 (96224436066469) true = box27823_9_gram45_right := by decide +kernel

private def box27823_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram45_left.bind (run row27823Orientation.signs 31 0xa82121b08230321021a771b5a1848493a18282b14391b781a281b261826161b021b0b21061b871b5b78585b391b381b380b3b25384b153b182b1b03121b0))).map Grid.toRows)
private def box27823_9_gram46_run0 : Option (Grid 12) := box27823_9_gram46_run0Rows.map Grid.ofRows
private theorem box27823_9_gram46_run0_eq : (box27823_9_gram45_left.bind (run row27823Orientation.signs 31 0xa82121b08230321021a771b5a1848493a18282b14391b781a281b261826161b021b0b21061b871b5b78585b391b381b380b3b25384b153b182b1b03121b0)) = box27823_9_gram46_run0 := by decide +kernel

private theorem box27823_9_gram46_run : box27823_9_gram45_left.bind (run row27823Orientation.signs 31 0xa82121b08230321021a771b5a1848493a18282b14391b781a281b261826161b021b0b21061b871b5b78585b391b381b380b3b25384b153b182b1b03121b0) = box27823_9_gram46_run0 :=
  box27823_9_gram46_run0_eq

def box27823_9_gram46 : Tree 12 := .close 31 0xa82121b08230321021a771b5a1848493a18282b14391b781a281b261826161b021b0b21061b871b5b78585b391b381b380b3b25384b153b182b1b03121b0
private theorem box27823_9_gram46_checked : box27823_9_gram46.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram45_left = true :=
  Tree.checkToFrom_close_eq box27823_9_gram46_run (by decide +kernel)

private def box27823_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram45_right.bind (run row27823Orientation.signs 28 0x10b880a4a094a06260b184918091a981a281827182619031403161b021b061a871b5a18491b381b38493b25384b153b143b182b1b781b031))).map Grid.toRows)
private def box27823_9_gram47_run0 : Option (Grid 12) := box27823_9_gram47_run0Rows.map Grid.ofRows
private theorem box27823_9_gram47_run0_eq : (box27823_9_gram45_right.bind (run row27823Orientation.signs 28 0x10b880a4a094a06260b184918091a981a281827182619031403161b021b061a871b5a18491b381b38493b25384b153b143b182b1b781b031)) = box27823_9_gram47_run0 := by decide +kernel

private theorem box27823_9_gram47_run : box27823_9_gram45_right.bind (run row27823Orientation.signs 28 0x10b880a4a094a06260b184918091a981a281827182619031403161b021b061a871b5a18491b381b38493b25384b153b143b182b1b781b031) = box27823_9_gram47_run0 :=
  box27823_9_gram47_run0_eq

def box27823_9_gram47 : Tree 12 := .close 28 0x10b880a4a094a06260b184918091a981a281827182619031403161b021b061a871b5a18491b381b38493b25384b153b143b182b1b781b031
private theorem box27823_9_gram47_checked : box27823_9_gram47.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram45_right = true :=
  Tree.checkToFrom_close_eq box27823_9_gram47_run (by decide +kernel)

def box27823_9_gram45 : Tree 12 := .split 3 0x81b3b25353b1 1 11 (96224436066469) box27823_9_gram46 box27823_9_gram47
private theorem box27823_9_gram45_checked : box27823_9_gram45.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram44_left = true :=
  Tree.checkToFrom_split_eq box27823_9_gram45_run box27823_9_gram45_left_eq box27823_9_gram45_right_eq box27823_9_gram46_checked box27823_9_gram47_checked

private def box27823_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram44_right.bind (run row27823Orientation.signs 32 0x80a4a094a0628091a981a2816081826161b021b0849061a8a18482b391b380b3819384918091b261b031903161b021b08490b21061b8b39898b391b381b380b3b25353b160b1b031))).map Grid.toRows)
private def box27823_9_gram48_run0 : Option (Grid 12) := box27823_9_gram48_run0Rows.map Grid.ofRows
private theorem box27823_9_gram48_run0_eq : (box27823_9_gram44_right.bind (run row27823Orientation.signs 32 0x80a4a094a0628091a981a2816081826161b021b0849061a8a18482b391b380b3819384918091b261b031903161b021b08490b21061b8b39898b391b381b380b3b25353b160b1b031)) = box27823_9_gram48_run0 := by decide +kernel

private def box27823_9_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram48_run0.bind (run row27823Orientation.signs 4 0x80a4a094a0628091))).map Grid.toRows)
private def box27823_9_gram48_run32 : Option (Grid 12) := box27823_9_gram48_run32Rows.map Grid.ofRows
private theorem box27823_9_gram48_run32_eq : (box27823_9_gram48_run0.bind (run row27823Orientation.signs 4 0x80a4a094a0628091)) = box27823_9_gram48_run32 := by decide +kernel

private theorem box27823_9_gram48_run : box27823_9_gram44_right.bind (run row27823Orientation.signs 36 0x80a4a094a0628091a981a2816081826161b021b0849061a8a18482b391b380b3819384918091b261b031903161b021b08490b21061b8b39898b391b381b380b3b25353b160b1b031) = box27823_9_gram48_run32 :=
  run_from_eq row27823Orientation.signs 32 4 0x80a4a094a0628091a981a2816081826161b021b0849061a8a18482b391b380b3819384918091b261b031903161b021b08490b21061b8b39898b391b381b380b3b25353b160b1b031 box27823_9_gram48_run0_eq (box27823_9_gram48_run32_eq)

def box27823_9_gram48 : Tree 12 := .close 36 0x80a4a094a0628091a981a2816081826161b021b0849061a8a18482b391b380b3819384918091b261b031903161b021b08490b21061b8b39898b391b381b380b3b25353b160b1b031
private theorem box27823_9_gram48_checked : box27823_9_gram48.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram44_right = true :=
  Tree.checkToFrom_close_eq box27823_9_gram48_run (by decide +kernel)

def box27823_9_gram44 : Tree 12 := .split 6 0x321021b0a1b861b8b253b031 3 11 (-70399231533652) box27823_9_gram45 box27823_9_gram48
private theorem box27823_9_gram44_checked : box27823_9_gram44.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram40_right = true :=
  Tree.checkToFrom_split_eq box27823_9_gram44_run box27823_9_gram44_left_eq box27823_9_gram44_right_eq box27823_9_gram45_checked box27823_9_gram48_checked

def box27823_9_gram40 : Tree 12 := .split 2 0x859398b3 1 11 (87483506400612) box27823_9_gram41 box27823_9_gram44
private theorem box27823_9_gram40_checked : box27823_9_gram40.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram30_right = true :=
  Tree.checkToFrom_split_eq box27823_9_gram40_run box27823_9_gram40_left_eq box27823_9_gram40_right_eq box27823_9_gram41_checked box27823_9_gram44_checked

def box27823_9_gram30 : Tree 12 := .split 1 0xb041 3 11 (-79815596467999) box27823_9_gram31 box27823_9_gram40
private theorem box27823_9_gram30_checked : box27823_9_gram30.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box27823_9_gram30_run box27823_9_gram30_left_eq box27823_9_gram30_right_eq box27823_9_gram31_checked box27823_9_gram40_checked

def box27823_9_gram22 : Tree 12 := .split 0 0x0 1 11 (70001647068899) box27823_9_gram23 box27823_9_gram30
private theorem box27823_9_gram22_checked : box27823_9_gram22.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram21_left = true :=
  Tree.checkToFrom_split_eq box27823_9_gram22_run box27823_9_gram22_left_eq box27823_9_gram22_right_eq box27823_9_gram23_checked box27823_9_gram30_checked

private def box27823_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram21_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_9_gram49_run0 : Option (Grid 12) := box27823_9_gram49_run0Rows.map Grid.ofRows
private theorem box27823_9_gram49_run0_eq : (box27823_9_gram21_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_9_gram49_run0 := by decide +kernel

private theorem box27823_9_gram49_run : box27823_9_gram21_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_9_gram49_run0 :=
  box27823_9_gram49_run0_eq

def box27823_9_gram49 : Tree 12 := .close 1 0x98b3
private theorem box27823_9_gram49_checked : box27823_9_gram49.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box27823_9_gram49_run (by decide +kernel)

def box27823_9_gram21 : Tree 12 := .split 0 0x0 3 11 (-60982866599304) box27823_9_gram22 box27823_9_gram49
private theorem box27823_9_gram21_checked : box27823_9_gram21.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box27823_9_gram21_run box27823_9_gram21_left_eq box27823_9_gram21_right_eq box27823_9_gram22_checked box27823_9_gram49_checked

private def box27823_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram20_right.bind (run row27823Orientation.signs 7 0xa1b871b561b584b1ba81b781b041))).map Grid.toRows)
private def box27823_9_gram50_run0 : Option (Grid 12) := box27823_9_gram50_run0Rows.map Grid.ofRows
private theorem box27823_9_gram50_run0_eq : (box27823_9_gram20_right.bind (run row27823Orientation.signs 7 0xa1b871b561b584b1ba81b781b041)) = box27823_9_gram50_run0 := by decide +kernel

private theorem box27823_9_gram50_run : box27823_9_gram20_right.bind (run row27823Orientation.signs 7 0xa1b871b561b584b1ba81b781b041) = box27823_9_gram50_run0 :=
  box27823_9_gram50_run0_eq

private def box27823_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram50_run0 0 0 3 11 (-60982866599304) false).map Grid.toRows)
private def box27823_9_gram50_left : Option (Grid 12) := box27823_9_gram50_leftRows.map Grid.ofRows
private theorem box27823_9_gram50_left_eq : splitChild? row27823Orientation.signs box27823_9_gram50_run0 0 0 3 11 (-60982866599304) false = box27823_9_gram50_left := by decide +kernel

private def box27823_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram50_run0 0 0 3 11 (-60982866599304) true).map Grid.toRows)
private def box27823_9_gram50_right : Option (Grid 12) := box27823_9_gram50_rightRows.map Grid.ofRows
private theorem box27823_9_gram50_right_eq : splitChild? row27823Orientation.signs box27823_9_gram50_run0 0 0 3 11 (-60982866599304) true = box27823_9_gram50_right := by decide +kernel

private def box27823_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram50_left.bind (run row27823Orientation.signs 7 0xa394a981a041a18491b3849343b1))).map Grid.toRows)
private def box27823_9_gram51_run0 : Option (Grid 12) := box27823_9_gram51_run0Rows.map Grid.ofRows
private theorem box27823_9_gram51_run0_eq : (box27823_9_gram50_left.bind (run row27823Orientation.signs 7 0xa394a981a041a18491b3849343b1)) = box27823_9_gram51_run0 := by decide +kernel

private theorem box27823_9_gram51_run : box27823_9_gram50_left.bind (run row27823Orientation.signs 7 0xa394a981a041a18491b3849343b1) = box27823_9_gram51_run0 :=
  box27823_9_gram51_run0_eq

private def box27823_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram51_run0 0 0 1 11 (134466114140662) false).map Grid.toRows)
private def box27823_9_gram51_left : Option (Grid 12) := box27823_9_gram51_leftRows.map Grid.ofRows
private theorem box27823_9_gram51_left_eq : splitChild? row27823Orientation.signs box27823_9_gram51_run0 0 0 1 11 (134466114140662) false = box27823_9_gram51_left := by decide +kernel

private def box27823_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram51_run0 0 0 1 11 (134466114140662) true).map Grid.toRows)
private def box27823_9_gram51_right : Option (Grid 12) := box27823_9_gram51_rightRows.map Grid.ofRows
private theorem box27823_9_gram51_right_eq : splitChild? row27823Orientation.signs box27823_9_gram51_run0 0 0 1 11 (134466114140662) true = box27823_9_gram51_right := by decide +kernel

private def box27823_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram51_left.bind (run row27823Orientation.signs 8 0x3210b481215064a8849343b150b1b031))).map Grid.toRows)
private def box27823_9_gram52_run0 : Option (Grid 12) := box27823_9_gram52_run0Rows.map Grid.ofRows
private theorem box27823_9_gram52_run0_eq : (box27823_9_gram51_left.bind (run row27823Orientation.signs 8 0x3210b481215064a8849343b150b1b031)) = box27823_9_gram52_run0 := by decide +kernel

private theorem box27823_9_gram52_run : box27823_9_gram51_left.bind (run row27823Orientation.signs 8 0x3210b481215064a8849343b150b1b031) = box27823_9_gram52_run0 :=
  box27823_9_gram52_run0_eq

private def box27823_9_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram52_run0 0 0 3 11 (-79815596467999) false).map Grid.toRows)
private def box27823_9_gram52_left : Option (Grid 12) := box27823_9_gram52_leftRows.map Grid.ofRows
private theorem box27823_9_gram52_left_eq : splitChild? row27823Orientation.signs box27823_9_gram52_run0 0 0 3 11 (-79815596467999) false = box27823_9_gram52_left := by decide +kernel

private def box27823_9_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram52_run0 0 0 3 11 (-79815596467999) true).map Grid.toRows)
private def box27823_9_gram52_right : Option (Grid 12) := box27823_9_gram52_rightRows.map Grid.ofRows
private theorem box27823_9_gram52_right_eq : splitChild? row27823Orientation.signs box27823_9_gram52_run0 0 0 3 11 (-79815596467999) true = box27823_9_gram52_right := by decide +kernel

private def box27823_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram52_left.bind (run row27823Orientation.signs 32 0x10b3b0a2b062a2b0b21021a760b4b0a4a094a062a981a2b064a860b4a094a1848493a253a062a981a28140313250215064a8a3b460b4a18498b391b3b4938493b25343b150b1b031))).map Grid.toRows)
private def box27823_9_gram53_run0 : Option (Grid 12) := box27823_9_gram53_run0Rows.map Grid.ofRows
private theorem box27823_9_gram53_run0_eq : (box27823_9_gram52_left.bind (run row27823Orientation.signs 32 0x10b3b0a2b062a2b0b21021a760b4b0a4a094a062a981a2b064a860b4a094a1848493a253a062a981a28140313250215064a8a3b460b4a18498b391b3b4938493b25343b150b1b031)) = box27823_9_gram53_run0 := by decide +kernel

private def box27823_9_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram53_run0.bind (run row27823Orientation.signs 4 0x10b3b0a2b062a2b0))).map Grid.toRows)
private def box27823_9_gram53_run32 : Option (Grid 12) := box27823_9_gram53_run32Rows.map Grid.ofRows
private theorem box27823_9_gram53_run32_eq : (box27823_9_gram53_run0.bind (run row27823Orientation.signs 4 0x10b3b0a2b062a2b0)) = box27823_9_gram53_run32 := by decide +kernel

private theorem box27823_9_gram53_run : box27823_9_gram52_left.bind (run row27823Orientation.signs 36 0x10b3b0a2b062a2b0b21021a760b4b0a4a094a062a981a2b064a860b4a094a1848493a253a062a981a28140313250215064a8a3b460b4a18498b391b3b4938493b25343b150b1b031) = box27823_9_gram53_run32 :=
  run_from_eq row27823Orientation.signs 32 4 0x10b3b0a2b062a2b0b21021a760b4b0a4a094a062a981a2b064a860b4a094a1848493a253a062a981a28140313250215064a8a3b460b4a18498b391b3b4938493b25343b150b1b031 box27823_9_gram53_run0_eq (box27823_9_gram53_run32_eq)

def box27823_9_gram53 : Tree 12 := .close 36 0x10b3b0a2b062a2b0b21021a760b4b0a4a094a062a981a2b064a860b4a094a1848493a253a062a981a28140313250215064a8a3b460b4a18498b391b3b4938493b25343b150b1b031
private theorem box27823_9_gram53_checked : box27823_9_gram53.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram52_left = true :=
  Tree.checkToFrom_close_eq box27823_9_gram53_run (by decide +kernel)

private def box27823_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram52_right.bind (run row27823Orientation.signs 2 0x63b8a3b4))).map Grid.toRows)
private def box27823_9_gram54_run0 : Option (Grid 12) := box27823_9_gram54_run0Rows.map Grid.ofRows
private theorem box27823_9_gram54_run0_eq : (box27823_9_gram52_right.bind (run row27823Orientation.signs 2 0x63b8a3b4)) = box27823_9_gram54_run0 := by decide +kernel

private theorem box27823_9_gram54_run : box27823_9_gram52_right.bind (run row27823Orientation.signs 2 0x63b8a3b4) = box27823_9_gram54_run0 :=
  box27823_9_gram54_run0_eq

private def box27823_9_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram54_run0 0 0 1 11 (119715739936494) false).map Grid.toRows)
private def box27823_9_gram54_left : Option (Grid 12) := box27823_9_gram54_leftRows.map Grid.ofRows
private theorem box27823_9_gram54_left_eq : splitChild? row27823Orientation.signs box27823_9_gram54_run0 0 0 1 11 (119715739936494) false = box27823_9_gram54_left := by decide +kernel

private def box27823_9_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram54_run0 0 0 1 11 (119715739936494) true).map Grid.toRows)
private def box27823_9_gram54_right : Option (Grid 12) := box27823_9_gram54_rightRows.map Grid.ofRows
private theorem box27823_9_gram54_right_eq : splitChild? row27823Orientation.signs box27823_9_gram54_run0 0 0 1 11 (119715739936494) true = box27823_9_gram54_right := by decide +kernel

private def box27823_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram54_left.bind (run row27823Orientation.signs 5 0x3250a184a3b150b1b031))).map Grid.toRows)
private def box27823_9_gram55_run0 : Option (Grid 12) := box27823_9_gram55_run0Rows.map Grid.ofRows
private theorem box27823_9_gram55_run0_eq : (box27823_9_gram54_left.bind (run row27823Orientation.signs 5 0x3250a184a3b150b1b031)) = box27823_9_gram55_run0 := by decide +kernel

private theorem box27823_9_gram55_run : box27823_9_gram54_left.bind (run row27823Orientation.signs 5 0x3250a184a3b150b1b031) = box27823_9_gram55_run0 :=
  box27823_9_gram55_run0_eq

private def box27823_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram55_run0 0 0 3 11 (-70399231533652) false).map Grid.toRows)
private def box27823_9_gram55_left : Option (Grid 12) := box27823_9_gram55_leftRows.map Grid.ofRows
private theorem box27823_9_gram55_left_eq : splitChild? row27823Orientation.signs box27823_9_gram55_run0 0 0 3 11 (-70399231533652) false = box27823_9_gram55_left := by decide +kernel

private def box27823_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_9_gram55_run0 0 0 3 11 (-70399231533652) true).map Grid.toRows)
private def box27823_9_gram55_right : Option (Grid 12) := box27823_9_gram55_rightRows.map Grid.ofRows
private theorem box27823_9_gram55_right_eq : splitChild? row27823Orientation.signs box27823_9_gram55_run0 0 0 3 11 (-70399231533652) true = box27823_9_gram55_right := by decide +kernel

private def box27823_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram55_left.bind (run row27823Orientation.signs 32 0x312032b992b621b661b592b3b2a3a37265329210321021a7a2b3968121b0321073b821a7a3b4a18498b3a2b391b3b4938493b2539253a3b163b153b143b1b031))).map Grid.toRows)
private def box27823_9_gram56_run0 : Option (Grid 12) := box27823_9_gram56_run0Rows.map Grid.ofRows
private theorem box27823_9_gram56_run0_eq : (box27823_9_gram55_left.bind (run row27823Orientation.signs 32 0x312032b992b621b661b592b3b2a3a37265329210321021a7a2b3968121b0321073b821a7a3b4a18498b3a2b391b3b4938493b2539253a3b163b153b143b1b031)) = box27823_9_gram56_run0 := by decide +kernel

private theorem box27823_9_gram56_run : box27823_9_gram55_left.bind (run row27823Orientation.signs 32 0x312032b992b621b661b592b3b2a3a37265329210321021a7a2b3968121b0321073b821a7a3b4a18498b3a2b391b3b4938493b2539253a3b163b153b143b1b031) = box27823_9_gram56_run0 :=
  box27823_9_gram56_run0_eq

def box27823_9_gram56 : Tree 12 := .close 32 0x312032b992b621b661b592b3b2a3a37265329210321021a7a2b3968121b0321073b821a7a3b4a18498b3a2b391b3b4938493b2539253a3b163b153b143b1b031
private theorem box27823_9_gram56_checked : box27823_9_gram56.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram55_left = true :=
  Tree.checkToFrom_close_eq box27823_9_gram56_run (by decide +kernel)

private def box27823_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram55_right.bind (run row27823Orientation.signs 32 0xa84282b182a1a2814231a82142902190a18082309120b2109210321021a792b642b682a6a094a18491b381b380b3849381939083b253a06253b160b1439180919681a28161b021b0b21061b8b39821a798b3a2b382b391b380b3b253925353b160b1b031))).map Grid.toRows)
private def box27823_9_gram57_run0 : Option (Grid 12) := box27823_9_gram57_run0Rows.map Grid.ofRows
private theorem box27823_9_gram57_run0_eq : (box27823_9_gram55_right.bind (run row27823Orientation.signs 32 0xa84282b182a1a2814231a82142902190a18082309120b2109210321021a792b642b682a6a094a18491b381b380b3849381939083b253a06253b160b1439180919681a28161b021b0b21061b8b39821a798b3a2b382b391b380b3b253925353b160b1b031)) = box27823_9_gram57_run0 := by decide +kernel

private def box27823_9_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram57_run0.bind (run row27823Orientation.signs 18 0xa84282b182a1a2814231a82142902190a18082309120b2109210321021a792b642b682a6))).map Grid.toRows)
private def box27823_9_gram57_run32 : Option (Grid 12) := box27823_9_gram57_run32Rows.map Grid.ofRows
private theorem box27823_9_gram57_run32_eq : (box27823_9_gram57_run0.bind (run row27823Orientation.signs 18 0xa84282b182a1a2814231a82142902190a18082309120b2109210321021a792b642b682a6)) = box27823_9_gram57_run32 := by decide +kernel

private theorem box27823_9_gram57_run : box27823_9_gram55_right.bind (run row27823Orientation.signs 50 0xa84282b182a1a2814231a82142902190a18082309120b2109210321021a792b642b682a6a094a18491b381b380b3849381939083b253a06253b160b1439180919681a28161b021b0b21061b8b39821a798b3a2b382b391b380b3b253925353b160b1b031) = box27823_9_gram57_run32 :=
  run_from_eq row27823Orientation.signs 32 18 0xa84282b182a1a2814231a82142902190a18082309120b2109210321021a792b642b682a6a094a18491b381b380b3849381939083b253a06253b160b1439180919681a28161b021b0b21061b8b39821a798b3a2b382b391b380b3b253925353b160b1b031 box27823_9_gram57_run0_eq (box27823_9_gram57_run32_eq)

def box27823_9_gram57 : Tree 12 := .close 50 0xa84282b182a1a2814231a82142902190a18082309120b2109210321021a792b642b682a6a094a18491b381b380b3849381939083b253a06253b160b1439180919681a28161b021b0b21061b8b39821a798b3a2b382b391b380b3b253925353b160b1b031
private theorem box27823_9_gram57_checked : box27823_9_gram57.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram55_right = true :=
  Tree.checkToFrom_close_eq box27823_9_gram57_run (by decide +kernel)

def box27823_9_gram55 : Tree 12 := .split 5 0x3250a184a3b150b1b031 3 11 (-70399231533652) box27823_9_gram56 box27823_9_gram57
private theorem box27823_9_gram55_checked : box27823_9_gram55.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram54_left = true :=
  Tree.checkToFrom_split_eq box27823_9_gram55_run box27823_9_gram55_left_eq box27823_9_gram55_right_eq box27823_9_gram56_checked box27823_9_gram57_checked

private def box27823_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram54_right.bind (run row27823Orientation.signs 31 0x80b4b0a480a4a094a06260b18091ba81a981b481a2818271403182302130321061b821a771b581b4a18491b380b38493a25384b1a3b143b1b781b481b041))).map Grid.toRows)
private def box27823_9_gram58_run0 : Option (Grid 12) := box27823_9_gram58_run0Rows.map Grid.ofRows
private theorem box27823_9_gram58_run0_eq : (box27823_9_gram54_right.bind (run row27823Orientation.signs 31 0x80b4b0a480a4a094a06260b18091ba81a981b481a2818271403182302130321061b821a771b581b4a18491b380b38493a25384b1a3b143b1b781b481b041)) = box27823_9_gram58_run0 := by decide +kernel

private theorem box27823_9_gram58_run : box27823_9_gram54_right.bind (run row27823Orientation.signs 31 0x80b4b0a480a4a094a06260b18091ba81a981b481a2818271403182302130321061b821a771b581b4a18491b380b38493a25384b1a3b143b1b781b481b041) = box27823_9_gram58_run0 :=
  box27823_9_gram58_run0_eq

def box27823_9_gram58 : Tree 12 := .close 31 0x80b4b0a480a4a094a06260b18091ba81a981b481a2818271403182302130321061b821a771b581b4a18491b380b38493a25384b1a3b143b1b781b481b041
private theorem box27823_9_gram58_checked : box27823_9_gram58.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram54_right = true :=
  Tree.checkToFrom_close_eq box27823_9_gram58_run (by decide +kernel)

def box27823_9_gram54 : Tree 12 := .split 2 0x63b8a3b4 1 11 (119715739936494) box27823_9_gram55 box27823_9_gram58
private theorem box27823_9_gram54_checked : box27823_9_gram54.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram52_right = true :=
  Tree.checkToFrom_split_eq box27823_9_gram54_run box27823_9_gram54_left_eq box27823_9_gram54_right_eq box27823_9_gram55_checked box27823_9_gram58_checked

def box27823_9_gram52 : Tree 12 := .split 8 0x3210b481215064a8849343b150b1b031 3 11 (-79815596467999) box27823_9_gram53 box27823_9_gram54
private theorem box27823_9_gram52_checked : box27823_9_gram52.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram51_left = true :=
  Tree.checkToFrom_split_eq box27823_9_gram52_run box27823_9_gram52_left_eq box27823_9_gram52_right_eq box27823_9_gram53_checked box27823_9_gram54_checked

private def box27823_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram51_right.bind (run row27823Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box27823_9_gram59_run0 : Option (Grid 12) := box27823_9_gram59_run0Rows.map Grid.ofRows
private theorem box27823_9_gram59_run0_eq : (box27823_9_gram51_right.bind (run row27823Orientation.signs 1 0x43b1)) = box27823_9_gram59_run0 := by decide +kernel

private theorem box27823_9_gram59_run : box27823_9_gram51_right.bind (run row27823Orientation.signs 1 0x43b1) = box27823_9_gram59_run0 :=
  box27823_9_gram59_run0_eq

def box27823_9_gram59 : Tree 12 := .close 1 0x43b1
private theorem box27823_9_gram59_checked : box27823_9_gram59.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram51_right = true :=
  Tree.checkToFrom_close_eq box27823_9_gram59_run (by decide +kernel)

def box27823_9_gram51 : Tree 12 := .split 7 0xa394a981a041a18491b3849343b1 1 11 (134466114140662) box27823_9_gram52 box27823_9_gram59
private theorem box27823_9_gram51_checked : box27823_9_gram51.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram50_left = true :=
  Tree.checkToFrom_split_eq box27823_9_gram51_run box27823_9_gram51_left_eq box27823_9_gram51_right_eq box27823_9_gram52_checked box27823_9_gram59_checked

private def box27823_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_9_gram50_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_9_gram60_run0 : Option (Grid 12) := box27823_9_gram60_run0Rows.map Grid.ofRows
private theorem box27823_9_gram60_run0_eq : (box27823_9_gram50_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_9_gram60_run0 := by decide +kernel

private theorem box27823_9_gram60_run : box27823_9_gram50_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_9_gram60_run0 :=
  box27823_9_gram60_run0_eq

def box27823_9_gram60 : Tree 12 := .close 1 0x98b3
private theorem box27823_9_gram60_checked : box27823_9_gram60.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram50_right = true :=
  Tree.checkToFrom_close_eq box27823_9_gram60_run (by decide +kernel)

def box27823_9_gram50 : Tree 12 := .split 7 0xa1b871b561b584b1ba81b781b041 3 11 (-60982866599304) box27823_9_gram51 box27823_9_gram60
private theorem box27823_9_gram50_checked : box27823_9_gram50.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box27823_9_gram50_run box27823_9_gram50_left_eq box27823_9_gram50_right_eq box27823_9_gram51_checked box27823_9_gram60_checked

def box27823_9_gram20 : Tree 12 := .split 2 0x63b898b3 1 11 (104965365732326) box27823_9_gram21 box27823_9_gram50
theorem box27823_9_gram20_checked : box27823_9_gram20.checkToFrom row27823Orientation.signs (fun _ => false) box27823_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box27823_9_gram20_run box27823_9_gram20_left_eq box27823_9_gram20_right_eq box27823_9_gram21_checked box27823_9_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
