module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box05.Bounds

/-! # Gram checks for row 27823 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27823_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram0_right.bind (run row27823Orientation.signs 2 0x98b3b093))).map Grid.toRows)
private def box27823_5_gram18_run0 : Option (Grid 12) := box27823_5_gram18_run0Rows.map Grid.ofRows
private theorem box27823_5_gram18_run0_eq : (box27823_5_gram0_right.bind (run row27823Orientation.signs 2 0x98b3b093)) = box27823_5_gram18_run0 := by decide +kernel

private theorem box27823_5_gram18_run : box27823_5_gram0_right.bind (run row27823Orientation.signs 2 0x98b3b093) = box27823_5_gram18_run0 :=
  box27823_5_gram18_run0_eq

private def box27823_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram18_run0 0 0 1 11 (104534428700002) false).map Grid.toRows)
private def box27823_5_gram18_left : Option (Grid 12) := box27823_5_gram18_leftRows.map Grid.ofRows
private theorem box27823_5_gram18_left_eq : splitChild? row27823Orientation.signs box27823_5_gram18_run0 0 0 1 11 (104534428700002) false = box27823_5_gram18_left := by decide +kernel

private def box27823_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram18_run0 0 0 1 11 (104534428700002) true).map Grid.toRows)
private def box27823_5_gram18_right : Option (Grid 12) := box27823_5_gram18_rightRows.map Grid.ofRows
private theorem box27823_5_gram18_right_eq : splitChild? row27823Orientation.signs box27823_5_gram18_run0 0 0 1 11 (104534428700002) true = box27823_5_gram18_right := by decide +kernel

private theorem box27823_5_gram19_run : box27823_5_gram18_left.bind (run row27823Orientation.signs 0 0x0) = box27823_5_gram18_left :=
  run_from_zero row27823Orientation.signs 0 box27823_5_gram18_left

private def box27823_5_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram18_left 0 0 3 11 (-59660716642718) false).map Grid.toRows)
private def box27823_5_gram19_left : Option (Grid 12) := box27823_5_gram19_leftRows.map Grid.ofRows
private theorem box27823_5_gram19_left_eq : splitChild? row27823Orientation.signs box27823_5_gram18_left 0 0 3 11 (-59660716642718) false = box27823_5_gram19_left := by decide +kernel

private def box27823_5_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram18_left 0 0 3 11 (-59660716642718) true).map Grid.toRows)
private def box27823_5_gram19_right : Option (Grid 12) := box27823_5_gram19_rightRows.map Grid.ofRows
private theorem box27823_5_gram19_right_eq : splitChild? row27823Orientation.signs box27823_5_gram18_left 0 0 3 11 (-59660716642718) true = box27823_5_gram19_right := by decide +kernel

private theorem box27823_5_gram20_run : box27823_5_gram19_left.bind (run row27823Orientation.signs 0 0x0) = box27823_5_gram19_left :=
  run_from_zero row27823Orientation.signs 0 box27823_5_gram19_left

private def box27823_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram19_left 0 0 1 11 (65610845032795) false).map Grid.toRows)
private def box27823_5_gram20_left : Option (Grid 12) := box27823_5_gram20_leftRows.map Grid.ofRows
private theorem box27823_5_gram20_left_eq : splitChild? row27823Orientation.signs box27823_5_gram19_left 0 0 1 11 (65610845032795) false = box27823_5_gram20_left := by decide +kernel

private def box27823_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram19_left 0 0 1 11 (65610845032795) true).map Grid.toRows)
private def box27823_5_gram20_right : Option (Grid 12) := box27823_5_gram20_rightRows.map Grid.ofRows
private theorem box27823_5_gram20_right_eq : splitChild? row27823Orientation.signs box27823_5_gram19_left 0 0 1 11 (65610845032795) true = box27823_5_gram20_right := by decide +kernel

private def box27823_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram20_left.bind (run row27823Orientation.signs 30 0x92b6b231213032109253b15232b1b251b23121305310321032b150b1b251b03150212130321032b1b2512130321032b1b251213032b1b251321021b5))).map Grid.toRows)
private def box27823_5_gram21_run0 : Option (Grid 12) := box27823_5_gram21_run0Rows.map Grid.ofRows
private theorem box27823_5_gram21_run0_eq : (box27823_5_gram20_left.bind (run row27823Orientation.signs 30 0x92b6b231213032109253b15232b1b251b23121305310321032b150b1b251b03150212130321032b1b2512130321032b1b251213032b1b251321021b5)) = box27823_5_gram21_run0 := by decide +kernel

private theorem box27823_5_gram21_run : box27823_5_gram20_left.bind (run row27823Orientation.signs 30 0x92b6b231213032109253b15232b1b251b23121305310321032b150b1b251b03150212130321032b1b2512130321032b1b251213032b1b251321021b5) = box27823_5_gram21_run0 :=
  box27823_5_gram21_run0_eq

private def box27823_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram21_run0 0 0 3 11 (-79999297845234) false).map Grid.toRows)
private def box27823_5_gram21_left : Option (Grid 12) := box27823_5_gram21_leftRows.map Grid.ofRows
private theorem box27823_5_gram21_left_eq : splitChild? row27823Orientation.signs box27823_5_gram21_run0 0 0 3 11 (-79999297845234) false = box27823_5_gram21_left := by decide +kernel

private def box27823_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram21_run0 0 0 3 11 (-79999297845234) true).map Grid.toRows)
private def box27823_5_gram21_right : Option (Grid 12) := box27823_5_gram21_rightRows.map Grid.ofRows
private theorem box27823_5_gram21_right_eq : splitChild? row27823Orientation.signs box27823_5_gram21_run0 0 0 3 11 (-79999297845234) true = box27823_5_gram21_right := by decide +kernel

private def box27823_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram21_left.bind (run row27823Orientation.signs 32 0x605232b150b1b251b0312130321063b9968332b121306320321063b99683b152605232b150b1b251b231b03121306320321063b99683b15221306320321063b9605232b150b1b251b231b0312130321091b898b3))).map Grid.toRows)
private def box27823_5_gram22_run0 : Option (Grid 12) := box27823_5_gram22_run0Rows.map Grid.ofRows
private theorem box27823_5_gram22_run0_eq : (box27823_5_gram21_left.bind (run row27823Orientation.signs 32 0x605232b150b1b251b0312130321063b9968332b121306320321063b99683b152605232b150b1b251b231b03121306320321063b99683b15221306320321063b9605232b150b1b251b231b0312130321091b898b3)) = box27823_5_gram22_run0 := by decide +kernel

private def box27823_5_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram22_run0.bind (run row27823Orientation.signs 10 0x605232b150b1b251b0312130321063b9968332b1))).map Grid.toRows)
private def box27823_5_gram22_run32 : Option (Grid 12) := box27823_5_gram22_run32Rows.map Grid.ofRows
private theorem box27823_5_gram22_run32_eq : (box27823_5_gram22_run0.bind (run row27823Orientation.signs 10 0x605232b150b1b251b0312130321063b9968332b1)) = box27823_5_gram22_run32 := by decide +kernel

private theorem box27823_5_gram22_run : box27823_5_gram21_left.bind (run row27823Orientation.signs 42 0x605232b150b1b251b0312130321063b9968332b121306320321063b99683b152605232b150b1b251b231b03121306320321063b99683b15221306320321063b9605232b150b1b251b231b0312130321091b898b3) = box27823_5_gram22_run32 :=
  run_from_eq row27823Orientation.signs 32 10 0x605232b150b1b251b0312130321063b9968332b121306320321063b99683b152605232b150b1b251b231b03121306320321063b99683b15221306320321063b9605232b150b1b251b231b0312130321091b898b3 box27823_5_gram22_run0_eq (box27823_5_gram22_run32_eq)

private def box27823_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram22_run32 0 0 1 11 (47482026527737) false).map Grid.toRows)
private def box27823_5_gram22_left : Option (Grid 12) := box27823_5_gram22_leftRows.map Grid.ofRows
private theorem box27823_5_gram22_left_eq : splitChild? row27823Orientation.signs box27823_5_gram22_run32 0 0 1 11 (47482026527737) false = box27823_5_gram22_left := by decide +kernel

private def box27823_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram22_run32 0 0 1 11 (47482026527737) true).map Grid.toRows)
private def box27823_5_gram22_right : Option (Grid 12) := box27823_5_gram22_rightRows.map Grid.ofRows
private theorem box27823_5_gram22_right_eq : splitChild? row27823Orientation.signs box27823_5_gram22_run32 0 0 1 11 (47482026527737) true = box27823_5_gram22_right := by decide +kernel

private def box27823_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram22_left.bind (run row27823Orientation.signs 2 0x10b3b051))).map Grid.toRows)
private def box27823_5_gram23_run0 : Option (Grid 12) := box27823_5_gram23_run0Rows.map Grid.ofRows
private theorem box27823_5_gram23_run0_eq : (box27823_5_gram22_left.bind (run row27823Orientation.signs 2 0x10b3b051)) = box27823_5_gram23_run0 := by decide +kernel

private theorem box27823_5_gram23_run : box27823_5_gram22_left.bind (run row27823Orientation.signs 2 0x10b3b051) = box27823_5_gram23_run0 :=
  box27823_5_gram23_run0_eq

def box27823_5_gram23 : Tree 12 := .close 2 0x10b3b051
private theorem box27823_5_gram23_checked : box27823_5_gram23.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram22_left = true :=
  Tree.checkToFrom_close_eq box27823_5_gram23_run (by decide +kernel)

private def box27823_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram22_right.bind (run row27823Orientation.signs 32 0x312032b992b6b2939683b263923121306320321063b932b992b696836053b251923121306320321063b932b992b69653605365b2b2519231502121b063205310b210321063b991b3965365b2605253b132b150b1b251b051b231b0315021213063203210))).map Grid.toRows)
private def box27823_5_gram24_run0 : Option (Grid 12) := box27823_5_gram24_run0Rows.map Grid.ofRows
private theorem box27823_5_gram24_run0_eq : (box27823_5_gram22_right.bind (run row27823Orientation.signs 32 0x312032b992b6b2939683b263923121306320321063b932b992b696836053b251923121306320321063b932b992b69653605365b2b2519231502121b063205310b210321063b991b3965365b2605253b132b150b1b251b051b231b0315021213063203210)) = box27823_5_gram24_run0 := by decide +kernel

private def box27823_5_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram24_run0.bind (run row27823Orientation.signs 18 0x312032b992b6b2939683b263923121306320321063b932b992b696836053b25192312130))).map Grid.toRows)
private def box27823_5_gram24_run32 : Option (Grid 12) := box27823_5_gram24_run32Rows.map Grid.ofRows
private theorem box27823_5_gram24_run32_eq : (box27823_5_gram24_run0.bind (run row27823Orientation.signs 18 0x312032b992b6b2939683b263923121306320321063b932b992b696836053b25192312130)) = box27823_5_gram24_run32 := by decide +kernel

private theorem box27823_5_gram24_run : box27823_5_gram22_right.bind (run row27823Orientation.signs 50 0x312032b992b6b2939683b263923121306320321063b932b992b696836053b251923121306320321063b932b992b69653605365b2b2519231502121b063205310b210321063b991b3965365b2605253b132b150b1b251b051b231b0315021213063203210) = box27823_5_gram24_run32 :=
  run_from_eq row27823Orientation.signs 32 18 0x312032b992b6b2939683b263923121306320321063b932b992b696836053b251923121306320321063b932b992b69653605365b2b2519231502121b063205310b210321063b991b3965365b2605253b132b150b1b251b051b231b0315021213063203210 box27823_5_gram24_run0_eq (box27823_5_gram24_run32_eq)

def box27823_5_gram24 : Tree 12 := .close 50 0x312032b992b6b2939683b263923121306320321063b932b992b696836053b251923121306320321063b932b992b69653605365b2b2519231502121b063205310b210321063b991b3965365b2605253b132b150b1b251b051b231b0315021213063203210
private theorem box27823_5_gram24_checked : box27823_5_gram24.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box27823_5_gram24_run (by decide +kernel)

def box27823_5_gram22 : Tree 12 := .split 42 0x605232b150b1b251b0312130321063b9968332b121306320321063b99683b152605232b150b1b251b231b03121306320321063b99683b15221306320321063b9605232b150b1b251b231b0312130321091b898b3 1 11 (47482026527737) box27823_5_gram23 box27823_5_gram24
private theorem box27823_5_gram22_checked : box27823_5_gram22.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram21_left = true :=
  Tree.checkToFrom_split_eq box27823_5_gram22_run box27823_5_gram22_left_eq box27823_5_gram22_right_eq box27823_5_gram23_checked box27823_5_gram24_checked

private def box27823_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram21_right.bind (run row27823Orientation.signs 31 0xb062603232b1b251b051b23160316321502161b021306320321063b861a8a19491b381b321b391b260b2b152615232b1b251b051b231b031502121303210))).map Grid.toRows)
private def box27823_5_gram25_run0 : Option (Grid 12) := box27823_5_gram25_run0Rows.map Grid.ofRows
private theorem box27823_5_gram25_run0_eq : (box27823_5_gram21_right.bind (run row27823Orientation.signs 31 0xb062603232b1b251b051b23160316321502161b021306320321063b861a8a19491b381b321b391b260b2b152615232b1b251b051b231b031502121303210)) = box27823_5_gram25_run0 := by decide +kernel

private theorem box27823_5_gram25_run : box27823_5_gram21_right.bind (run row27823Orientation.signs 31 0xb062603232b1b251b051b23160316321502161b021306320321063b861a8a19491b381b321b391b260b2b152615232b1b251b051b231b031502121303210) = box27823_5_gram25_run0 :=
  box27823_5_gram25_run0_eq

def box27823_5_gram25 : Tree 12 := .close 31 0xb062603232b1b251b051b23160316321502161b021306320321063b861a8a19491b381b321b391b260b2b152615232b1b251b051b231b031502121303210
private theorem box27823_5_gram25_checked : box27823_5_gram25.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box27823_5_gram25_run (by decide +kernel)

def box27823_5_gram21 : Tree 12 := .split 30 0x92b6b231213032109253b15232b1b251b23121305310321032b150b1b251b03150212130321032b1b2512130321032b1b251213032b1b251321021b5 3 11 (-79999297845234) box27823_5_gram22 box27823_5_gram25
private theorem box27823_5_gram21_checked : box27823_5_gram21.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box27823_5_gram21_run box27823_5_gram21_left_eq box27823_5_gram21_right_eq box27823_5_gram22_checked box27823_5_gram25_checked

private def box27823_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram20_right.bind (run row27823Orientation.signs 1 0xb041))).map Grid.toRows)
private def box27823_5_gram26_run0 : Option (Grid 12) := box27823_5_gram26_run0Rows.map Grid.ofRows
private theorem box27823_5_gram26_run0_eq : (box27823_5_gram20_right.bind (run row27823Orientation.signs 1 0xb041)) = box27823_5_gram26_run0 := by decide +kernel

private theorem box27823_5_gram26_run : box27823_5_gram20_right.bind (run row27823Orientation.signs 1 0xb041) = box27823_5_gram26_run0 :=
  box27823_5_gram26_run0_eq

private def box27823_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram26_run0 0 0 3 11 (-79999297845234) false).map Grid.toRows)
private def box27823_5_gram26_left : Option (Grid 12) := box27823_5_gram26_leftRows.map Grid.ofRows
private theorem box27823_5_gram26_left_eq : splitChild? row27823Orientation.signs box27823_5_gram26_run0 0 0 3 11 (-79999297845234) false = box27823_5_gram26_left := by decide +kernel

private def box27823_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram26_run0 0 0 3 11 (-79999297845234) true).map Grid.toRows)
private def box27823_5_gram26_right : Option (Grid 12) := box27823_5_gram26_rightRows.map Grid.ofRows
private theorem box27823_5_gram26_right_eq : splitChild? row27823Orientation.signs box27823_5_gram26_run0 0 0 3 11 (-79999297845234) true = box27823_5_gram26_right := by decide +kernel

private def box27823_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram26_left.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_5_gram27_run0 : Option (Grid 12) := box27823_5_gram27_run0Rows.map Grid.ofRows
private theorem box27823_5_gram27_run0_eq : (box27823_5_gram26_left.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_5_gram27_run0 := by decide +kernel

private theorem box27823_5_gram27_run : box27823_5_gram26_left.bind (run row27823Orientation.signs 1 0x98b3) = box27823_5_gram27_run0 :=
  box27823_5_gram27_run0_eq

private def box27823_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram27_run0 0 0 1 11 (85072636866398) false).map Grid.toRows)
private def box27823_5_gram27_left : Option (Grid 12) := box27823_5_gram27_leftRows.map Grid.ofRows
private theorem box27823_5_gram27_left_eq : splitChild? row27823Orientation.signs box27823_5_gram27_run0 0 0 1 11 (85072636866398) false = box27823_5_gram27_left := by decide +kernel

private def box27823_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram27_run0 0 0 1 11 (85072636866398) true).map Grid.toRows)
private def box27823_5_gram27_right : Option (Grid 12) := box27823_5_gram27_rightRows.map Grid.ofRows
private theorem box27823_5_gram27_right_eq : splitChild? row27823Orientation.signs box27823_5_gram27_run0 0 0 1 11 (85072636866398) true = box27823_5_gram27_right := by decide +kernel

private def box27823_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram27_left.bind (run row27823Orientation.signs 2 0x91b881b3))).map Grid.toRows)
private def box27823_5_gram28_run0 : Option (Grid 12) := box27823_5_gram28_run0Rows.map Grid.ofRows
private theorem box27823_5_gram28_run0_eq : (box27823_5_gram27_left.bind (run row27823Orientation.signs 2 0x91b881b3)) = box27823_5_gram28_run0 := by decide +kernel

private theorem box27823_5_gram28_run : box27823_5_gram27_left.bind (run row27823Orientation.signs 2 0x91b881b3) = box27823_5_gram28_run0 :=
  box27823_5_gram28_run0_eq

private def box27823_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram28_run0 0 0 3 11 (-90168588446492) false).map Grid.toRows)
private def box27823_5_gram28_left : Option (Grid 12) := box27823_5_gram28_leftRows.map Grid.ofRows
private theorem box27823_5_gram28_left_eq : splitChild? row27823Orientation.signs box27823_5_gram28_run0 0 0 3 11 (-90168588446492) false = box27823_5_gram28_left := by decide +kernel

private def box27823_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram28_run0 0 0 3 11 (-90168588446492) true).map Grid.toRows)
private def box27823_5_gram28_right : Option (Grid 12) := box27823_5_gram28_rightRows.map Grid.ofRows
private theorem box27823_5_gram28_right_eq : splitChild? row27823Orientation.signs box27823_5_gram28_run0 0 0 3 11 (-90168588446492) true = box27823_5_gram28_right := by decide +kernel

private def box27823_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram28_left.bind (run row27823Orientation.signs 16 0xa094a06260b1a981a28161a8a1848493819321b061b898b391b3b25343b1b031))).map Grid.toRows)
private def box27823_5_gram29_run0 : Option (Grid 12) := box27823_5_gram29_run0Rows.map Grid.ofRows
private theorem box27823_5_gram29_run0_eq : (box27823_5_gram28_left.bind (run row27823Orientation.signs 16 0xa094a06260b1a981a28161a8a1848493819321b061b898b391b3b25343b1b031)) = box27823_5_gram29_run0 := by decide +kernel

private theorem box27823_5_gram29_run : box27823_5_gram28_left.bind (run row27823Orientation.signs 16 0xa094a06260b1a981a28161a8a1848493819321b061b898b391b3b25343b1b031) = box27823_5_gram29_run0 :=
  box27823_5_gram29_run0_eq

def box27823_5_gram29 : Tree 12 := .close 16 0xa094a06260b1a981a28161a8a1848493819321b061b898b391b3b25343b1b031
private theorem box27823_5_gram29_checked : box27823_5_gram29.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram28_left = true :=
  Tree.checkToFrom_close_eq box27823_5_gram29_run (by decide +kernel)

private def box27823_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram28_right.bind (run row27823Orientation.signs 17 0xa094a06260b1a981a28161a8a18484938193439121b061b8a19498b391b3b253b031))).map Grid.toRows)
private def box27823_5_gram30_run0 : Option (Grid 12) := box27823_5_gram30_run0Rows.map Grid.ofRows
private theorem box27823_5_gram30_run0_eq : (box27823_5_gram28_right.bind (run row27823Orientation.signs 17 0xa094a06260b1a981a28161a8a18484938193439121b061b8a19498b391b3b253b031)) = box27823_5_gram30_run0 := by decide +kernel

private theorem box27823_5_gram30_run : box27823_5_gram28_right.bind (run row27823Orientation.signs 17 0xa094a06260b1a981a28161a8a18484938193439121b061b8a19498b391b3b253b031) = box27823_5_gram30_run0 :=
  box27823_5_gram30_run0_eq

def box27823_5_gram30 : Tree 12 := .close 17 0xa094a06260b1a981a28161a8a18484938193439121b061b8a19498b391b3b253b031
private theorem box27823_5_gram30_checked : box27823_5_gram30.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box27823_5_gram30_run (by decide +kernel)

def box27823_5_gram28 : Tree 12 := .split 2 0x91b881b3 3 11 (-90168588446492) box27823_5_gram29 box27823_5_gram30
private theorem box27823_5_gram28_checked : box27823_5_gram28.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram27_left = true :=
  Tree.checkToFrom_split_eq box27823_5_gram28_run box27823_5_gram28_left_eq box27823_5_gram28_right_eq box27823_5_gram29_checked box27823_5_gram30_checked

private def box27823_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram27_right.bind (run row27823Orientation.signs 9 0x3210a186618461b864a8849384b143b1b041))).map Grid.toRows)
private def box27823_5_gram31_run0 : Option (Grid 12) := box27823_5_gram31_run0Rows.map Grid.ofRows
private theorem box27823_5_gram31_run0_eq : (box27823_5_gram27_right.bind (run row27823Orientation.signs 9 0x3210a186618461b864a8849384b143b1b041)) = box27823_5_gram31_run0 := by decide +kernel

private theorem box27823_5_gram31_run : box27823_5_gram27_right.bind (run row27823Orientation.signs 9 0x3210a186618461b864a8849384b143b1b041) = box27823_5_gram31_run0 :=
  box27823_5_gram31_run0_eq

private def box27823_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram31_run0 0 0 3 11 (-90168588446492) false).map Grid.toRows)
private def box27823_5_gram31_left : Option (Grid 12) := box27823_5_gram31_leftRows.map Grid.ofRows
private theorem box27823_5_gram31_left_eq : splitChild? row27823Orientation.signs box27823_5_gram31_run0 0 0 3 11 (-90168588446492) false = box27823_5_gram31_left := by decide +kernel

private def box27823_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram31_run0 0 0 3 11 (-90168588446492) true).map Grid.toRows)
private def box27823_5_gram31_right : Option (Grid 12) := box27823_5_gram31_rightRows.map Grid.ofRows
private theorem box27823_5_gram31_right_eq : splitChild? row27823Orientation.signs box27823_5_gram31_run0 0 0 3 11 (-90168588446492) true = box27823_5_gram31_right := by decide +kernel

private def box27823_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram31_left.bind (run row27823Orientation.signs 25 0x913090a49083a06280a4a094a253a06260b4a394a5b18091a981a28164a8a18484934031325098b391b3b49343b150b1b031))).map Grid.toRows)
private def box27823_5_gram32_run0 : Option (Grid 12) := box27823_5_gram32_run0Rows.map Grid.ofRows
private theorem box27823_5_gram32_run0_eq : (box27823_5_gram31_left.bind (run row27823Orientation.signs 25 0x913090a49083a06280a4a094a253a06260b4a394a5b18091a981a28164a8a18484934031325098b391b3b49343b150b1b031)) = box27823_5_gram32_run0 := by decide +kernel

private theorem box27823_5_gram32_run : box27823_5_gram31_left.bind (run row27823Orientation.signs 25 0x913090a49083a06280a4a094a253a06260b4a394a5b18091a981a28164a8a18484934031325098b391b3b49343b150b1b031) = box27823_5_gram32_run0 :=
  box27823_5_gram32_run0_eq

def box27823_5_gram32 : Tree 12 := .close 25 0x913090a49083a06280a4a094a253a06260b4a394a5b18091a981a28164a8a18484934031325098b391b3b49343b150b1b031
private theorem box27823_5_gram32_checked : box27823_5_gram32.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram31_left = true :=
  Tree.checkToFrom_close_eq box27823_5_gram32_run (by decide +kernel)

private def box27823_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram31_right.bind (run row27823Orientation.signs 15 0x913090a4a062a981a28121b091b860b4a18498b391b381b3b493b253b031))).map Grid.toRows)
private def box27823_5_gram33_run0 : Option (Grid 12) := box27823_5_gram33_run0Rows.map Grid.ofRows
private theorem box27823_5_gram33_run0_eq : (box27823_5_gram31_right.bind (run row27823Orientation.signs 15 0x913090a4a062a981a28121b091b860b4a18498b391b381b3b493b253b031)) = box27823_5_gram33_run0 := by decide +kernel

private theorem box27823_5_gram33_run : box27823_5_gram31_right.bind (run row27823Orientation.signs 15 0x913090a4a062a981a28121b091b860b4a18498b391b381b3b493b253b031) = box27823_5_gram33_run0 :=
  box27823_5_gram33_run0_eq

def box27823_5_gram33 : Tree 12 := .close 15 0x913090a4a062a981a28121b091b860b4a18498b391b381b3b493b253b031
private theorem box27823_5_gram33_checked : box27823_5_gram33.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram31_right = true :=
  Tree.checkToFrom_close_eq box27823_5_gram33_run (by decide +kernel)

def box27823_5_gram31 : Tree 12 := .split 9 0x3210a186618461b864a8849384b143b1b041 3 11 (-90168588446492) box27823_5_gram32 box27823_5_gram33
private theorem box27823_5_gram31_checked : box27823_5_gram31.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram27_right = true :=
  Tree.checkToFrom_split_eq box27823_5_gram31_run box27823_5_gram31_left_eq box27823_5_gram31_right_eq box27823_5_gram32_checked box27823_5_gram33_checked

def box27823_5_gram27 : Tree 12 := .split 1 0x98b3 1 11 (85072636866398) box27823_5_gram28 box27823_5_gram31
private theorem box27823_5_gram27_checked : box27823_5_gram27.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram26_left = true :=
  Tree.checkToFrom_split_eq box27823_5_gram27_run box27823_5_gram27_left_eq box27823_5_gram27_right_eq box27823_5_gram28_checked box27823_5_gram31_checked

private theorem box27823_5_gram34_run : box27823_5_gram26_right.bind (run row27823Orientation.signs 0 0x0) = box27823_5_gram26_right :=
  run_from_zero row27823Orientation.signs 0 box27823_5_gram26_right

private def box27823_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram26_right 0 0 1 11 (85072636866398) false).map Grid.toRows)
private def box27823_5_gram34_left : Option (Grid 12) := box27823_5_gram34_leftRows.map Grid.ofRows
private theorem box27823_5_gram34_left_eq : splitChild? row27823Orientation.signs box27823_5_gram26_right 0 0 1 11 (85072636866398) false = box27823_5_gram34_left := by decide +kernel

private def box27823_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram26_right 0 0 1 11 (85072636866398) true).map Grid.toRows)
private def box27823_5_gram34_right : Option (Grid 12) := box27823_5_gram34_rightRows.map Grid.ofRows
private theorem box27823_5_gram34_right_eq : splitChild? row27823Orientation.signs box27823_5_gram26_right 0 0 1 11 (85072636866398) true = box27823_5_gram34_right := by decide +kernel

private def box27823_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram34_left.bind (run row27823Orientation.signs 8 0xb251321021b0b2108493b25343b1b031))).map Grid.toRows)
private def box27823_5_gram35_run0 : Option (Grid 12) := box27823_5_gram35_run0Rows.map Grid.ofRows
private theorem box27823_5_gram35_run0_eq : (box27823_5_gram34_left.bind (run row27823Orientation.signs 8 0xb251321021b0b2108493b25343b1b031)) = box27823_5_gram35_run0 := by decide +kernel

private theorem box27823_5_gram35_run : box27823_5_gram34_left.bind (run row27823Orientation.signs 8 0xb251321021b0b2108493b25343b1b031) = box27823_5_gram35_run0 :=
  box27823_5_gram35_run0_eq

private def box27823_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram35_run0 0 0 3 11 (-69830007243976) false).map Grid.toRows)
private def box27823_5_gram35_left : Option (Grid 12) := box27823_5_gram35_leftRows.map Grid.ofRows
private theorem box27823_5_gram35_left_eq : splitChild? row27823Orientation.signs box27823_5_gram35_run0 0 0 3 11 (-69830007243976) false = box27823_5_gram35_left := by decide +kernel

private def box27823_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram35_run0 0 0 3 11 (-69830007243976) true).map Grid.toRows)
private def box27823_5_gram35_right : Option (Grid 12) := box27823_5_gram35_rightRows.map Grid.ofRows
private theorem box27823_5_gram35_right_eq : splitChild? row27823Orientation.signs box27823_5_gram35_run0 0 0 3 11 (-69830007243976) true = box27823_5_gram35_right := by decide +kernel

private def box27823_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram35_left.bind (run row27823Orientation.signs 13 0xb16261b021b061a8a1848193849061b8a19498b391b380b3b031))).map Grid.toRows)
private def box27823_5_gram36_run0 : Option (Grid 12) := box27823_5_gram36_run0Rows.map Grid.ofRows
private theorem box27823_5_gram36_run0_eq : (box27823_5_gram35_left.bind (run row27823Orientation.signs 13 0xb16261b021b061a8a1848193849061b8a19498b391b380b3b031)) = box27823_5_gram36_run0 := by decide +kernel

private theorem box27823_5_gram36_run : box27823_5_gram35_left.bind (run row27823Orientation.signs 13 0xb16261b021b061a8a1848193849061b8a19498b391b380b3b031) = box27823_5_gram36_run0 :=
  box27823_5_gram36_run0_eq

def box27823_5_gram36 : Tree 12 := .close 13 0xb16261b021b061a8a1848193849061b8a19498b391b380b3b031
private theorem box27823_5_gram36_checked : box27823_5_gram36.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram35_left = true :=
  Tree.checkToFrom_close_eq box27823_5_gram36_run (by decide +kernel)

private def box27823_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram35_right.bind (run row27823Orientation.signs 18 0x321021a8a18482b332b1a281b261826161b021b08490b21061b898b382b381b380b3b031))).map Grid.toRows)
private def box27823_5_gram37_run0 : Option (Grid 12) := box27823_5_gram37_run0Rows.map Grid.ofRows
private theorem box27823_5_gram37_run0_eq : (box27823_5_gram35_right.bind (run row27823Orientation.signs 18 0x321021a8a18482b332b1a281b261826161b021b08490b21061b898b382b381b380b3b031)) = box27823_5_gram37_run0 := by decide +kernel

private theorem box27823_5_gram37_run : box27823_5_gram35_right.bind (run row27823Orientation.signs 18 0x321021a8a18482b332b1a281b261826161b021b08490b21061b898b382b381b380b3b031) = box27823_5_gram37_run0 :=
  box27823_5_gram37_run0_eq

def box27823_5_gram37 : Tree 12 := .close 18 0x321021a8a18482b332b1a281b261826161b021b08490b21061b898b382b381b380b3b031
private theorem box27823_5_gram37_checked : box27823_5_gram37.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram35_right = true :=
  Tree.checkToFrom_close_eq box27823_5_gram37_run (by decide +kernel)

def box27823_5_gram35 : Tree 12 := .split 8 0xb251321021b0b2108493b25343b1b031 3 11 (-69830007243976) box27823_5_gram36 box27823_5_gram37
private theorem box27823_5_gram35_checked : box27823_5_gram35.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram34_left = true :=
  Tree.checkToFrom_split_eq box27823_5_gram35_run box27823_5_gram35_left_eq box27823_5_gram35_right_eq box27823_5_gram36_checked box27823_5_gram37_checked

private theorem box27823_5_gram38_run : box27823_5_gram34_right.bind (run row27823Orientation.signs 0 0x0) = box27823_5_gram34_right :=
  run_from_zero row27823Orientation.signs 0 box27823_5_gram34_right

private def box27823_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram34_right 0 0 3 11 (-69830007243976) false).map Grid.toRows)
private def box27823_5_gram38_left : Option (Grid 12) := box27823_5_gram38_leftRows.map Grid.ofRows
private theorem box27823_5_gram38_left_eq : splitChild? row27823Orientation.signs box27823_5_gram34_right 0 0 3 11 (-69830007243976) false = box27823_5_gram38_left := by decide +kernel

private def box27823_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram34_right 0 0 3 11 (-69830007243976) true).map Grid.toRows)
private def box27823_5_gram38_right : Option (Grid 12) := box27823_5_gram38_rightRows.map Grid.ofRows
private theorem box27823_5_gram38_right_eq : splitChild? row27823Orientation.signs box27823_5_gram34_right 0 0 3 11 (-69830007243976) true = box27823_5_gram38_right := by decide +kernel

private def box27823_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram38_left.bind (run row27823Orientation.signs 31 0xa490a940a910a194a094a06260b1a981a28161a8a184a19482b3a98184903210a19484938091a981903121b061b898b391b381b380b3b25353b143b1b031))).map Grid.toRows)
private def box27823_5_gram39_run0 : Option (Grid 12) := box27823_5_gram39_run0Rows.map Grid.ofRows
private theorem box27823_5_gram39_run0_eq : (box27823_5_gram38_left.bind (run row27823Orientation.signs 31 0xa490a940a910a194a094a06260b1a981a28161a8a184a19482b3a98184903210a19484938091a981903121b061b898b391b381b380b3b25353b143b1b031)) = box27823_5_gram39_run0 := by decide +kernel

private theorem box27823_5_gram39_run : box27823_5_gram38_left.bind (run row27823Orientation.signs 31 0xa490a940a910a194a094a06260b1a981a28161a8a184a19482b3a98184903210a19484938091a981903121b061b898b391b381b380b3b25353b143b1b031) = box27823_5_gram39_run0 :=
  box27823_5_gram39_run0_eq

def box27823_5_gram39 : Tree 12 := .close 31 0xa490a940a910a194a094a06260b1a981a28161a8a184a19482b3a98184903210a19484938091a981903121b061b898b391b381b380b3b25353b143b1b031
private theorem box27823_5_gram39_checked : box27823_5_gram39.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram38_left = true :=
  Tree.checkToFrom_close_eq box27823_5_gram39_run (by decide +kernel)

private def box27823_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram38_right.bind (run row27823Orientation.signs 21 0xa094a06260b1a981a281a18482b38490321080918261903161b021b061b898b391b381b380b3b253b031))).map Grid.toRows)
private def box27823_5_gram40_run0 : Option (Grid 12) := box27823_5_gram40_run0Rows.map Grid.ofRows
private theorem box27823_5_gram40_run0_eq : (box27823_5_gram38_right.bind (run row27823Orientation.signs 21 0xa094a06260b1a981a281a18482b38490321080918261903161b021b061b898b391b381b380b3b253b031)) = box27823_5_gram40_run0 := by decide +kernel

private theorem box27823_5_gram40_run : box27823_5_gram38_right.bind (run row27823Orientation.signs 21 0xa094a06260b1a981a281a18482b38490321080918261903161b021b061b898b391b381b380b3b253b031) = box27823_5_gram40_run0 :=
  box27823_5_gram40_run0_eq

def box27823_5_gram40 : Tree 12 := .close 21 0xa094a06260b1a981a281a18482b38490321080918261903161b021b061b898b391b381b380b3b253b031
private theorem box27823_5_gram40_checked : box27823_5_gram40.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram38_right = true :=
  Tree.checkToFrom_close_eq box27823_5_gram40_run (by decide +kernel)

def box27823_5_gram38 : Tree 12 := .split 0 0x0 3 11 (-69830007243976) box27823_5_gram39 box27823_5_gram40
private theorem box27823_5_gram38_checked : box27823_5_gram38.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram34_right = true :=
  Tree.checkToFrom_split_eq box27823_5_gram38_run box27823_5_gram38_left_eq box27823_5_gram38_right_eq box27823_5_gram39_checked box27823_5_gram40_checked

def box27823_5_gram34 : Tree 12 := .split 0 0x0 1 11 (85072636866398) box27823_5_gram35 box27823_5_gram38
private theorem box27823_5_gram34_checked : box27823_5_gram34.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram26_right = true :=
  Tree.checkToFrom_split_eq box27823_5_gram34_run box27823_5_gram34_left_eq box27823_5_gram34_right_eq box27823_5_gram35_checked box27823_5_gram38_checked

def box27823_5_gram26 : Tree 12 := .split 1 0xb041 3 11 (-79999297845234) box27823_5_gram27 box27823_5_gram34
private theorem box27823_5_gram26_checked : box27823_5_gram26.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram20_right = true :=
  Tree.checkToFrom_split_eq box27823_5_gram26_run box27823_5_gram26_left_eq box27823_5_gram26_right_eq box27823_5_gram27_checked box27823_5_gram34_checked

def box27823_5_gram20 : Tree 12 := .split 0 0x0 1 11 (65610845032795) box27823_5_gram21 box27823_5_gram26
private theorem box27823_5_gram20_checked : box27823_5_gram20.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram19_left = true :=
  Tree.checkToFrom_split_eq box27823_5_gram20_run box27823_5_gram20_left_eq box27823_5_gram20_right_eq box27823_5_gram21_checked box27823_5_gram26_checked

private def box27823_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram19_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_5_gram41_run0 : Option (Grid 12) := box27823_5_gram41_run0Rows.map Grid.ofRows
private theorem box27823_5_gram41_run0_eq : (box27823_5_gram19_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_5_gram41_run0 := by decide +kernel

private theorem box27823_5_gram41_run : box27823_5_gram19_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_5_gram41_run0 :=
  box27823_5_gram41_run0_eq

def box27823_5_gram41 : Tree 12 := .close 1 0x98b3
private theorem box27823_5_gram41_checked : box27823_5_gram41.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram19_right = true :=
  Tree.checkToFrom_close_eq box27823_5_gram41_run (by decide +kernel)

def box27823_5_gram19 : Tree 12 := .split 0 0x0 3 11 (-59660716642718) box27823_5_gram20 box27823_5_gram41
private theorem box27823_5_gram19_checked : box27823_5_gram19.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram18_left = true :=
  Tree.checkToFrom_split_eq box27823_5_gram19_run box27823_5_gram19_left_eq box27823_5_gram19_right_eq box27823_5_gram20_checked box27823_5_gram41_checked

private def box27823_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram18_right.bind (run row27823Orientation.signs 6 0xa1b871b584b1ba81b781b041))).map Grid.toRows)
private def box27823_5_gram42_run0 : Option (Grid 12) := box27823_5_gram42_run0Rows.map Grid.ofRows
private theorem box27823_5_gram42_run0_eq : (box27823_5_gram18_right.bind (run row27823Orientation.signs 6 0xa1b871b584b1ba81b781b041)) = box27823_5_gram42_run0 := by decide +kernel

private theorem box27823_5_gram42_run : box27823_5_gram18_right.bind (run row27823Orientation.signs 6 0xa1b871b584b1ba81b781b041) = box27823_5_gram42_run0 :=
  box27823_5_gram42_run0_eq

private def box27823_5_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram42_run0 0 0 3 11 (-59660716642718) false).map Grid.toRows)
private def box27823_5_gram42_left : Option (Grid 12) := box27823_5_gram42_leftRows.map Grid.ofRows
private theorem box27823_5_gram42_left_eq : splitChild? row27823Orientation.signs box27823_5_gram42_run0 0 0 3 11 (-59660716642718) false = box27823_5_gram42_left := by decide +kernel

private def box27823_5_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram42_run0 0 0 3 11 (-59660716642718) true).map Grid.toRows)
private def box27823_5_gram42_right : Option (Grid 12) := box27823_5_gram42_rightRows.map Grid.ofRows
private theorem box27823_5_gram42_right_eq : splitChild? row27823Orientation.signs box27823_5_gram42_run0 0 0 3 11 (-59660716642718) true = box27823_5_gram42_right := by decide +kernel

private def box27823_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram42_left.bind (run row27823Orientation.signs 5 0xa04173b8a184849343b1))).map Grid.toRows)
private def box27823_5_gram43_run0 : Option (Grid 12) := box27823_5_gram43_run0Rows.map Grid.ofRows
private theorem box27823_5_gram43_run0_eq : (box27823_5_gram42_left.bind (run row27823Orientation.signs 5 0xa04173b8a184849343b1)) = box27823_5_gram43_run0 := by decide +kernel

private theorem box27823_5_gram43_run : box27823_5_gram42_left.bind (run row27823Orientation.signs 5 0xa04173b8a184849343b1) = box27823_5_gram43_run0 :=
  box27823_5_gram43_run0_eq

private def box27823_5_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram43_run0 0 0 1 11 (139259660174833) false).map Grid.toRows)
private def box27823_5_gram43_left : Option (Grid 12) := box27823_5_gram43_leftRows.map Grid.ofRows
private theorem box27823_5_gram43_left_eq : splitChild? row27823Orientation.signs box27823_5_gram43_run0 0 0 1 11 (139259660174833) false = box27823_5_gram43_left := by decide +kernel

private def box27823_5_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram43_run0 0 0 1 11 (139259660174833) true).map Grid.toRows)
private def box27823_5_gram43_right : Option (Grid 12) := box27823_5_gram43_rightRows.map Grid.ofRows
private theorem box27823_5_gram43_right_eq : splitChild? row27823Orientation.signs box27823_5_gram43_run0 0 0 1 11 (139259660174833) true = box27823_5_gram43_right := by decide +kernel

private def box27823_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram43_left.bind (run row27823Orientation.signs 3 0x3210a28164a8))).map Grid.toRows)
private def box27823_5_gram44_run0 : Option (Grid 12) := box27823_5_gram44_run0Rows.map Grid.ofRows
private theorem box27823_5_gram44_run0_eq : (box27823_5_gram43_left.bind (run row27823Orientation.signs 3 0x3210a28164a8)) = box27823_5_gram44_run0 := by decide +kernel

private theorem box27823_5_gram44_run : box27823_5_gram43_left.bind (run row27823Orientation.signs 3 0x3210a28164a8) = box27823_5_gram44_run0 :=
  box27823_5_gram44_run0_eq

private def box27823_5_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram44_run0 0 0 3 11 (-79999297845234) false).map Grid.toRows)
private def box27823_5_gram44_left : Option (Grid 12) := box27823_5_gram44_leftRows.map Grid.ofRows
private theorem box27823_5_gram44_left_eq : splitChild? row27823Orientation.signs box27823_5_gram44_run0 0 0 3 11 (-79999297845234) false = box27823_5_gram44_left := by decide +kernel

private def box27823_5_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram44_run0 0 0 3 11 (-79999297845234) true).map Grid.toRows)
private def box27823_5_gram44_right : Option (Grid 12) := box27823_5_gram44_rightRows.map Grid.ofRows
private theorem box27823_5_gram44_right_eq : splitChild? row27823Orientation.signs box27823_5_gram44_run0 0 0 3 11 (-79999297845234) true = box27823_5_gram44_right := by decide +kernel

private def box27823_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram44_left.bind (run row27823Orientation.signs 31 0xa062a2312130a310321021a7a253a372a062a2812130321021a760b4a394a094a1848493a981a2814031215073b8a18498b391b3b493849343b150b1b031))).map Grid.toRows)
private def box27823_5_gram45_run0 : Option (Grid 12) := box27823_5_gram45_run0Rows.map Grid.ofRows
private theorem box27823_5_gram45_run0_eq : (box27823_5_gram44_left.bind (run row27823Orientation.signs 31 0xa062a2312130a310321021a7a253a372a062a2812130321021a760b4a394a094a1848493a981a2814031215073b8a18498b391b3b493849343b150b1b031)) = box27823_5_gram45_run0 := by decide +kernel

private theorem box27823_5_gram45_run : box27823_5_gram44_left.bind (run row27823Orientation.signs 31 0xa062a2312130a310321021a7a253a372a062a2812130321021a760b4a394a094a1848493a981a2814031215073b8a18498b391b3b493849343b150b1b031) = box27823_5_gram45_run0 :=
  box27823_5_gram45_run0_eq

def box27823_5_gram45 : Tree 12 := .close 31 0xa062a2312130a310321021a7a253a372a062a2812130321021a760b4a394a094a1848493a981a2814031215073b8a18498b391b3b493849343b150b1b031
private theorem box27823_5_gram45_checked : box27823_5_gram45.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram44_left = true :=
  Tree.checkToFrom_close_eq box27823_5_gram45_run (by decide +kernel)

private def box27823_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram44_right.bind (run row27823Orientation.signs 5 0xa394a98163b898b391b3))).map Grid.toRows)
private def box27823_5_gram46_run0 : Option (Grid 12) := box27823_5_gram46_run0Rows.map Grid.ofRows
private theorem box27823_5_gram46_run0_eq : (box27823_5_gram44_right.bind (run row27823Orientation.signs 5 0xa394a98163b898b391b3)) = box27823_5_gram46_run0 := by decide +kernel

private theorem box27823_5_gram46_run : box27823_5_gram44_right.bind (run row27823Orientation.signs 5 0xa394a98163b898b391b3) = box27823_5_gram46_run0 :=
  box27823_5_gram46_run0_eq

private def box27823_5_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram46_run0 0 0 1 11 (121897044437417) false).map Grid.toRows)
private def box27823_5_gram46_left : Option (Grid 12) := box27823_5_gram46_leftRows.map Grid.ofRows
private theorem box27823_5_gram46_left_eq : splitChild? row27823Orientation.signs box27823_5_gram46_run0 0 0 1 11 (121897044437417) false = box27823_5_gram46_left := by decide +kernel

private def box27823_5_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_5_gram46_run0 0 0 1 11 (121897044437417) true).map Grid.toRows)
private def box27823_5_gram46_right : Option (Grid 12) := box27823_5_gram46_rightRows.map Grid.ofRows
private theorem box27823_5_gram46_right_eq : splitChild? row27823Orientation.signs box27823_5_gram46_run0 0 0 1 11 (121897044437417) true = box27823_5_gram46_right := by decide +kernel

private def box27823_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram46_left.bind (run row27823Orientation.signs 32 0xb083b06260b1b081b21021b661b5b0a480a4a062653260b1a2812130b210321021a782a661b582b3a253a3726372a562a5326532a2812130b210321021a782b3a3726372a28182712130321021a782b3a28182712130321021a782b3a2818271321021a782b3a2818271321021a7a0948091a981a2815341549082b3b48140313250215061a8a3b4a184849384b154b143b150b1b481b031))).map Grid.toRows)
private def box27823_5_gram47_run0 : Option (Grid 12) := box27823_5_gram47_run0Rows.map Grid.ofRows
private theorem box27823_5_gram47_run0_eq : (box27823_5_gram46_left.bind (run row27823Orientation.signs 32 0xb083b06260b1b081b21021b661b5b0a480a4a062653260b1a2812130b210321021a782a661b582b3a253a3726372a562a5326532a2812130b210321021a782b3a3726372a28182712130321021a782b3a28182712130321021a782b3a2818271321021a782b3a2818271321021a7a0948091a981a2815341549082b3b48140313250215061a8a3b4a184849384b154b143b150b1b481b031)) = box27823_5_gram47_run0 := by decide +kernel

private def box27823_5_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram47_run0.bind (run row27823Orientation.signs 32 0xb083b06260b1b081b21021b661b5b0a480a4a062653260b1a2812130b210321021a782a661b582b3a253a3726372a562a5326532a2812130b210321021a782b3a3726372a28182712130321021a782b3a281827121303210))).map Grid.toRows)
private def box27823_5_gram47_run32 : Option (Grid 12) := box27823_5_gram47_run32Rows.map Grid.ofRows
private theorem box27823_5_gram47_run32_eq : (box27823_5_gram47_run0.bind (run row27823Orientation.signs 32 0xb083b06260b1b081b21021b661b5b0a480a4a062653260b1a2812130b210321021a782a661b582b3a253a3726372a562a5326532a2812130b210321021a782b3a3726372a28182712130321021a782b3a281827121303210)) = box27823_5_gram47_run32 := by decide +kernel

private def box27823_5_gram47_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram47_run32.bind (run row27823Orientation.signs 12 0xb083b06260b1b081b21021b661b5b0a480a4a062653260b1))).map Grid.toRows)
private def box27823_5_gram47_run64 : Option (Grid 12) := box27823_5_gram47_run64Rows.map Grid.ofRows
private theorem box27823_5_gram47_run64_eq : (box27823_5_gram47_run32.bind (run row27823Orientation.signs 12 0xb083b06260b1b081b21021b661b5b0a480a4a062653260b1)) = box27823_5_gram47_run64 := by decide +kernel

private theorem box27823_5_gram47_run : box27823_5_gram46_left.bind (run row27823Orientation.signs 76 0xb083b06260b1b081b21021b661b5b0a480a4a062653260b1a2812130b210321021a782a661b582b3a253a3726372a562a5326532a2812130b210321021a782b3a3726372a28182712130321021a782b3a28182712130321021a782b3a2818271321021a782b3a2818271321021a7a0948091a981a2815341549082b3b48140313250215061a8a3b4a184849384b154b143b150b1b481b031) = box27823_5_gram47_run64 :=
  run_from_eq row27823Orientation.signs 32 44 0xb083b06260b1b081b21021b661b5b0a480a4a062653260b1a2812130b210321021a782a661b582b3a253a3726372a562a5326532a2812130b210321021a782b3a3726372a28182712130321021a782b3a28182712130321021a782b3a2818271321021a782b3a2818271321021a7a0948091a981a2815341549082b3b48140313250215061a8a3b4a184849384b154b143b150b1b481b031 box27823_5_gram47_run0_eq (run_from_eq row27823Orientation.signs 32 12 0xb083b06260b1b081b21021b661b5b0a480a4a062653260b1a2812130b210321021a782a661b582b3a253a3726372a562a5326532a2812130b210321021a782b3a3726372a28182712130321021a782b3a281827121303210 box27823_5_gram47_run32_eq (box27823_5_gram47_run64_eq))

def box27823_5_gram47 : Tree 12 := .close 76 0xb083b06260b1b081b21021b661b5b0a480a4a062653260b1a2812130b210321021a782a661b582b3a253a3726372a562a5326532a2812130b210321021a782b3a3726372a28182712130321021a782b3a28182712130321021a782b3a2818271321021a782b3a2818271321021a7a0948091a981a2815341549082b3b48140313250215061a8a3b4a184849384b154b143b150b1b481b031
private theorem box27823_5_gram47_checked : box27823_5_gram47.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram46_left = true :=
  Tree.checkToFrom_close_eq box27823_5_gram47_run (by decide +kernel)

private def box27823_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram46_right.bind (run row27823Orientation.signs 22 0xa094a062a981a2818271403182302130321021a771b581b4a184608491b380b3b493849384b143b1b781b041))).map Grid.toRows)
private def box27823_5_gram48_run0 : Option (Grid 12) := box27823_5_gram48_run0Rows.map Grid.ofRows
private theorem box27823_5_gram48_run0_eq : (box27823_5_gram46_right.bind (run row27823Orientation.signs 22 0xa094a062a981a2818271403182302130321021a771b581b4a184608491b380b3b493849384b143b1b781b041)) = box27823_5_gram48_run0 := by decide +kernel

private theorem box27823_5_gram48_run : box27823_5_gram46_right.bind (run row27823Orientation.signs 22 0xa094a062a981a2818271403182302130321021a771b581b4a184608491b380b3b493849384b143b1b781b041) = box27823_5_gram48_run0 :=
  box27823_5_gram48_run0_eq

def box27823_5_gram48 : Tree 12 := .close 22 0xa094a062a981a2818271403182302130321021a771b581b4a184608491b380b3b493849384b143b1b781b041
private theorem box27823_5_gram48_checked : box27823_5_gram48.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram46_right = true :=
  Tree.checkToFrom_close_eq box27823_5_gram48_run (by decide +kernel)

def box27823_5_gram46 : Tree 12 := .split 5 0xa394a98163b898b391b3 1 11 (121897044437417) box27823_5_gram47 box27823_5_gram48
private theorem box27823_5_gram46_checked : box27823_5_gram46.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram44_right = true :=
  Tree.checkToFrom_split_eq box27823_5_gram46_run box27823_5_gram46_left_eq box27823_5_gram46_right_eq box27823_5_gram47_checked box27823_5_gram48_checked

def box27823_5_gram44 : Tree 12 := .split 3 0x3210a28164a8 3 11 (-79999297845234) box27823_5_gram45 box27823_5_gram46
private theorem box27823_5_gram44_checked : box27823_5_gram44.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram43_left = true :=
  Tree.checkToFrom_split_eq box27823_5_gram44_run box27823_5_gram44_left_eq box27823_5_gram44_right_eq box27823_5_gram45_checked box27823_5_gram46_checked

private def box27823_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram43_right.bind (run row27823Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box27823_5_gram49_run0 : Option (Grid 12) := box27823_5_gram49_run0Rows.map Grid.ofRows
private theorem box27823_5_gram49_run0_eq : (box27823_5_gram43_right.bind (run row27823Orientation.signs 1 0x43b1)) = box27823_5_gram49_run0 := by decide +kernel

private theorem box27823_5_gram49_run : box27823_5_gram43_right.bind (run row27823Orientation.signs 1 0x43b1) = box27823_5_gram49_run0 :=
  box27823_5_gram49_run0_eq

def box27823_5_gram49 : Tree 12 := .close 1 0x43b1
private theorem box27823_5_gram49_checked : box27823_5_gram49.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram43_right = true :=
  Tree.checkToFrom_close_eq box27823_5_gram49_run (by decide +kernel)

def box27823_5_gram43 : Tree 12 := .split 5 0xa04173b8a184849343b1 1 11 (139259660174833) box27823_5_gram44 box27823_5_gram49
private theorem box27823_5_gram43_checked : box27823_5_gram43.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram42_left = true :=
  Tree.checkToFrom_split_eq box27823_5_gram43_run box27823_5_gram43_left_eq box27823_5_gram43_right_eq box27823_5_gram44_checked box27823_5_gram49_checked

private def box27823_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_5_gram42_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_5_gram50_run0 : Option (Grid 12) := box27823_5_gram50_run0Rows.map Grid.ofRows
private theorem box27823_5_gram50_run0_eq : (box27823_5_gram42_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_5_gram50_run0 := by decide +kernel

private theorem box27823_5_gram50_run : box27823_5_gram42_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_5_gram50_run0 :=
  box27823_5_gram50_run0_eq

def box27823_5_gram50 : Tree 12 := .close 1 0x98b3
private theorem box27823_5_gram50_checked : box27823_5_gram50.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram42_right = true :=
  Tree.checkToFrom_close_eq box27823_5_gram50_run (by decide +kernel)

def box27823_5_gram42 : Tree 12 := .split 6 0xa1b871b584b1ba81b781b041 3 11 (-59660716642718) box27823_5_gram43 box27823_5_gram50
private theorem box27823_5_gram42_checked : box27823_5_gram42.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram18_right = true :=
  Tree.checkToFrom_split_eq box27823_5_gram42_run box27823_5_gram42_left_eq box27823_5_gram42_right_eq box27823_5_gram43_checked box27823_5_gram50_checked

def box27823_5_gram18 : Tree 12 := .split 2 0x98b3b093 1 11 (104534428700002) box27823_5_gram19 box27823_5_gram42
theorem box27823_5_gram18_checked : box27823_5_gram18.checkToFrom row27823Orientation.signs (fun _ => false) box27823_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27823_5_gram18_run box27823_5_gram18_left_eq box27823_5_gram18_right_eq box27823_5_gram19_checked box27823_5_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
