module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box07.Bounds

/-! # Gram checks for row 27823 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27823_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram0_right.bind (run row27823Orientation.signs 2 0x63b898b3))).map Grid.toRows)
private def box27823_7_gram20_run0 : Option (Grid 12) := box27823_7_gram20_run0Rows.map Grid.ofRows
private theorem box27823_7_gram20_run0_eq : (box27823_7_gram0_right.bind (run row27823Orientation.signs 2 0x63b898b3)) = box27823_7_gram20_run0 := by decide +kernel

private theorem box27823_7_gram20_run : box27823_7_gram0_right.bind (run row27823Orientation.signs 2 0x63b898b3) = box27823_7_gram20_run0 :=
  box27823_7_gram20_run0_eq

private def box27823_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram20_run0 0 0 1 11 (104752209949254) false).map Grid.toRows)
private def box27823_7_gram20_left : Option (Grid 12) := box27823_7_gram20_leftRows.map Grid.ofRows
private theorem box27823_7_gram20_left_eq : splitChild? row27823Orientation.signs box27823_7_gram20_run0 0 0 1 11 (104752209949254) false = box27823_7_gram20_left := by decide +kernel

private def box27823_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram20_run0 0 0 1 11 (104752209949254) true).map Grid.toRows)
private def box27823_7_gram20_right : Option (Grid 12) := box27823_7_gram20_rightRows.map Grid.ofRows
private theorem box27823_7_gram20_right_eq : splitChild? row27823Orientation.signs box27823_7_gram20_run0 0 0 1 11 (104752209949254) true = box27823_7_gram20_right := by decide +kernel

private theorem box27823_7_gram21_run : box27823_7_gram20_left.bind (run row27823Orientation.signs 0 0x0) = box27823_7_gram20_left :=
  run_from_zero row27823Orientation.signs 0 box27823_7_gram20_left

private def box27823_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram20_left 0 0 3 11 (-60350063063018) false).map Grid.toRows)
private def box27823_7_gram21_left : Option (Grid 12) := box27823_7_gram21_leftRows.map Grid.ofRows
private theorem box27823_7_gram21_left_eq : splitChild? row27823Orientation.signs box27823_7_gram20_left 0 0 3 11 (-60350063063018) false = box27823_7_gram21_left := by decide +kernel

private def box27823_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram20_left 0 0 3 11 (-60350063063018) true).map Grid.toRows)
private def box27823_7_gram21_right : Option (Grid 12) := box27823_7_gram21_rightRows.map Grid.ofRows
private theorem box27823_7_gram21_right_eq : splitChild? row27823Orientation.signs box27823_7_gram20_left 0 0 3 11 (-60350063063018) true = box27823_7_gram21_right := by decide +kernel

private theorem box27823_7_gram22_run : box27823_7_gram21_left.bind (run row27823Orientation.signs 0 0x0) = box27823_7_gram21_left :=
  run_from_zero row27823Orientation.signs 0 box27823_7_gram21_left

private def box27823_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram21_left 0 0 1 11 (67748846630491) false).map Grid.toRows)
private def box27823_7_gram22_left : Option (Grid 12) := box27823_7_gram22_leftRows.map Grid.ofRows
private theorem box27823_7_gram22_left_eq : splitChild? row27823Orientation.signs box27823_7_gram21_left 0 0 1 11 (67748846630491) false = box27823_7_gram22_left := by decide +kernel

private def box27823_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram21_left 0 0 1 11 (67748846630491) true).map Grid.toRows)
private def box27823_7_gram22_right : Option (Grid 12) := box27823_7_gram22_rightRows.map Grid.ofRows
private theorem box27823_7_gram22_right_eq : splitChild? row27823Orientation.signs box27823_7_gram21_left 0 0 1 11 (67748846630491) true = box27823_7_gram22_right := by decide +kernel

private def box27823_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram22_left.bind (run row27823Orientation.signs 16 0x2130321032b1b2512130321032b1b251213032b1b2512130321032b1b25121b5))).map Grid.toRows)
private def box27823_7_gram23_run0 : Option (Grid 12) := box27823_7_gram23_run0Rows.map Grid.ofRows
private theorem box27823_7_gram23_run0_eq : (box27823_7_gram22_left.bind (run row27823Orientation.signs 16 0x2130321032b1b2512130321032b1b251213032b1b2512130321032b1b25121b5)) = box27823_7_gram23_run0 := by decide +kernel

private theorem box27823_7_gram23_run : box27823_7_gram22_left.bind (run row27823Orientation.signs 16 0x2130321032b1b2512130321032b1b251213032b1b2512130321032b1b25121b5) = box27823_7_gram23_run0 :=
  box27823_7_gram23_run0_eq

private def box27823_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram23_run0 0 0 3 11 (-79951793858137) false).map Grid.toRows)
private def box27823_7_gram23_left : Option (Grid 12) := box27823_7_gram23_leftRows.map Grid.ofRows
private theorem box27823_7_gram23_left_eq : splitChild? row27823Orientation.signs box27823_7_gram23_run0 0 0 3 11 (-79951793858137) false = box27823_7_gram23_left := by decide +kernel

private def box27823_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram23_run0 0 0 3 11 (-79951793858137) true).map Grid.toRows)
private def box27823_7_gram23_right : Option (Grid 12) := box27823_7_gram23_rightRows.map Grid.ofRows
private theorem box27823_7_gram23_right_eq : splitChild? row27823Orientation.signs box27823_7_gram23_run0 0 0 3 11 (-79951793858137) true = box27823_7_gram23_right := by decide +kernel

private def box27823_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram23_left.bind (run row27823Orientation.signs 2 0x91b898b3))).map Grid.toRows)
private def box27823_7_gram24_run0 : Option (Grid 12) := box27823_7_gram24_run0Rows.map Grid.ofRows
private theorem box27823_7_gram24_run0_eq : (box27823_7_gram23_left.bind (run row27823Orientation.signs 2 0x91b898b3)) = box27823_7_gram24_run0 := by decide +kernel

private theorem box27823_7_gram24_run : box27823_7_gram23_left.bind (run row27823Orientation.signs 2 0x91b898b3) = box27823_7_gram24_run0 :=
  box27823_7_gram24_run0_eq

private def box27823_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram24_run0 0 0 1 11 (49715094571088) false).map Grid.toRows)
private def box27823_7_gram24_left : Option (Grid 12) := box27823_7_gram24_leftRows.map Grid.ofRows
private theorem box27823_7_gram24_left_eq : splitChild? row27823Orientation.signs box27823_7_gram24_run0 0 0 1 11 (49715094571088) false = box27823_7_gram24_left := by decide +kernel

private def box27823_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram24_run0 0 0 1 11 (49715094571088) true).map Grid.toRows)
private def box27823_7_gram24_right : Option (Grid 12) := box27823_7_gram24_rightRows.map Grid.ofRows
private theorem box27823_7_gram24_right_eq : splitChild? row27823Orientation.signs box27823_7_gram24_run0 0 0 1 11 (49715094571088) true = box27823_7_gram24_right := by decide +kernel

private def box27823_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram24_left.bind (run row27823Orientation.signs 4 0x10b3b051b0315021))).map Grid.toRows)
private def box27823_7_gram25_run0 : Option (Grid 12) := box27823_7_gram25_run0Rows.map Grid.ofRows
private theorem box27823_7_gram25_run0_eq : (box27823_7_gram24_left.bind (run row27823Orientation.signs 4 0x10b3b051b0315021)) = box27823_7_gram25_run0 := by decide +kernel

private theorem box27823_7_gram25_run : box27823_7_gram24_left.bind (run row27823Orientation.signs 4 0x10b3b051b0315021) = box27823_7_gram25_run0 :=
  box27823_7_gram25_run0_eq

def box27823_7_gram25 : Tree 12 := .close 4 0x10b3b051b0315021
private theorem box27823_7_gram25_checked : box27823_7_gram25.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box27823_7_gram25_run (by decide +kernel)

private def box27823_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram24_right.bind (run row27823Orientation.signs 32 0x21b661b3b162613221306320321063b932b992b69683b2636053502161b0213063205310321063b932b992b665b361b396836053b251b0519231502121306320321063b932b992b665b396836053b2512130632063b932b992b665b39683605365b2b2519231632063b9968360536320321063b99683605321b0632063b99653605363205310321063b9965365b232b1b251b051502121b063205310b210321091b3605232b150b1b251b051b231b031502121303210))).map Grid.toRows)
private def box27823_7_gram26_run0 : Option (Grid 12) := box27823_7_gram26_run0Rows.map Grid.ofRows
private theorem box27823_7_gram26_run0_eq : (box27823_7_gram24_right.bind (run row27823Orientation.signs 32 0x21b661b3b162613221306320321063b932b992b69683b2636053502161b0213063205310321063b932b992b665b361b396836053b251b0519231502121306320321063b932b992b665b396836053b2512130632063b932b992b665b39683605365b2b2519231632063b9968360536320321063b99683605321b0632063b99653605363205310321063b9965365b232b1b251b051502121b063205310b210321091b3605232b150b1b251b051b231b031502121303210)) = box27823_7_gram26_run0 := by decide +kernel

private def box27823_7_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram26_run0.bind (run row27823Orientation.signs 32 0x21b661b3b162613221306320321063b932b992b69683b2636053502161b0213063205310321063b932b992b665b361b396836053b251b0519231502121306320321063b932b992b665b396836053b2512130632063b932b992b665b39683605365b2b2519231632063b9968360536320321063b99683))).map Grid.toRows)
private def box27823_7_gram26_run32 : Option (Grid 12) := box27823_7_gram26_run32Rows.map Grid.ofRows
private theorem box27823_7_gram26_run32_eq : (box27823_7_gram26_run0.bind (run row27823Orientation.signs 32 0x21b661b3b162613221306320321063b932b992b69683b2636053502161b0213063205310321063b932b992b665b361b396836053b251b0519231502121306320321063b932b992b665b396836053b2512130632063b932b992b665b39683605365b2b2519231632063b9968360536320321063b99683)) = box27823_7_gram26_run32 := by decide +kernel

private def box27823_7_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram26_run32.bind (run row27823Orientation.signs 27 0x21b661b3b162613221306320321063b932b992b69683b2636053502161b0213063205310321063b932b992b665b361b396836053b251))).map Grid.toRows)
private def box27823_7_gram26_run64 : Option (Grid 12) := box27823_7_gram26_run64Rows.map Grid.ofRows
private theorem box27823_7_gram26_run64_eq : (box27823_7_gram26_run32.bind (run row27823Orientation.signs 27 0x21b661b3b162613221306320321063b932b992b69683b2636053502161b0213063205310321063b932b992b665b361b396836053b251)) = box27823_7_gram26_run64 := by decide +kernel

private theorem box27823_7_gram26_run : box27823_7_gram24_right.bind (run row27823Orientation.signs 91 0x21b661b3b162613221306320321063b932b992b69683b2636053502161b0213063205310321063b932b992b665b361b396836053b251b0519231502121306320321063b932b992b665b396836053b2512130632063b932b992b665b39683605365b2b2519231632063b9968360536320321063b99683605321b0632063b99653605363205310321063b9965365b232b1b251b051502121b063205310b210321091b3605232b150b1b251b051b231b031502121303210) = box27823_7_gram26_run64 :=
  run_from_eq row27823Orientation.signs 32 59 0x21b661b3b162613221306320321063b932b992b69683b2636053502161b0213063205310321063b932b992b665b361b396836053b251b0519231502121306320321063b932b992b665b396836053b2512130632063b932b992b665b39683605365b2b2519231632063b9968360536320321063b99683605321b0632063b99653605363205310321063b9965365b232b1b251b051502121b063205310b210321091b3605232b150b1b251b051b231b031502121303210 box27823_7_gram26_run0_eq (run_from_eq row27823Orientation.signs 32 27 0x21b661b3b162613221306320321063b932b992b69683b2636053502161b0213063205310321063b932b992b665b361b396836053b251b0519231502121306320321063b932b992b665b396836053b2512130632063b932b992b665b39683605365b2b2519231632063b9968360536320321063b99683 box27823_7_gram26_run32_eq (box27823_7_gram26_run64_eq))

def box27823_7_gram26 : Tree 12 := .close 91 0x21b661b3b162613221306320321063b932b992b69683b2636053502161b0213063205310321063b932b992b665b361b396836053b251b0519231502121306320321063b932b992b665b396836053b2512130632063b932b992b665b39683605365b2b2519231632063b9968360536320321063b99683605321b0632063b99653605363205310321063b9965365b232b1b251b051502121b063205310b210321091b3605232b150b1b251b051b231b031502121303210
private theorem box27823_7_gram26_checked : box27823_7_gram26.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box27823_7_gram26_run (by decide +kernel)

def box27823_7_gram24 : Tree 12 := .split 2 0x91b898b3 1 11 (49715094571088) box27823_7_gram25 box27823_7_gram26
private theorem box27823_7_gram24_checked : box27823_7_gram24.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram23_left = true :=
  Tree.checkToFrom_split_eq box27823_7_gram24_run box27823_7_gram24_left_eq box27823_7_gram24_right_eq box27823_7_gram25_checked box27823_7_gram26_checked

private def box27823_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram23_right.bind (run row27823Orientation.signs 22 0xb162613232b1b251632161b021306320321063b861b881b321b360b2b15232b1b251b051b231b03150213210))).map Grid.toRows)
private def box27823_7_gram27_run0 : Option (Grid 12) := box27823_7_gram27_run0Rows.map Grid.ofRows
private theorem box27823_7_gram27_run0_eq : (box27823_7_gram23_right.bind (run row27823Orientation.signs 22 0xb162613232b1b251632161b021306320321063b861b881b321b360b2b15232b1b251b051b231b03150213210)) = box27823_7_gram27_run0 := by decide +kernel

private theorem box27823_7_gram27_run : box27823_7_gram23_right.bind (run row27823Orientation.signs 22 0xb162613232b1b251632161b021306320321063b861b881b321b360b2b15232b1b251b051b231b03150213210) = box27823_7_gram27_run0 :=
  box27823_7_gram27_run0_eq

def box27823_7_gram27 : Tree 12 := .close 22 0xb162613232b1b251632161b021306320321063b861b881b321b360b2b15232b1b251b051b231b03150213210
private theorem box27823_7_gram27_checked : box27823_7_gram27.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box27823_7_gram27_run (by decide +kernel)

def box27823_7_gram23 : Tree 12 := .split 16 0x2130321032b1b2512130321032b1b251213032b1b2512130321032b1b25121b5 3 11 (-79951793858137) box27823_7_gram24 box27823_7_gram27
private theorem box27823_7_gram23_checked : box27823_7_gram23.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box27823_7_gram23_run box27823_7_gram23_left_eq box27823_7_gram23_right_eq box27823_7_gram24_checked box27823_7_gram27_checked

private def box27823_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram22_right.bind (run row27823Orientation.signs 1 0xb041))).map Grid.toRows)
private def box27823_7_gram28_run0 : Option (Grid 12) := box27823_7_gram28_run0Rows.map Grid.ofRows
private theorem box27823_7_gram28_run0_eq : (box27823_7_gram22_right.bind (run row27823Orientation.signs 1 0xb041)) = box27823_7_gram28_run0 := by decide +kernel

private theorem box27823_7_gram28_run : box27823_7_gram22_right.bind (run row27823Orientation.signs 1 0xb041) = box27823_7_gram28_run0 :=
  box27823_7_gram28_run0_eq

private def box27823_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram28_run0 0 0 3 11 (-79951793858137) false).map Grid.toRows)
private def box27823_7_gram28_left : Option (Grid 12) := box27823_7_gram28_leftRows.map Grid.ofRows
private theorem box27823_7_gram28_left_eq : splitChild? row27823Orientation.signs box27823_7_gram28_run0 0 0 3 11 (-79951793858137) false = box27823_7_gram28_left := by decide +kernel

private def box27823_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram28_run0 0 0 3 11 (-79951793858137) true).map Grid.toRows)
private def box27823_7_gram28_right : Option (Grid 12) := box27823_7_gram28_rightRows.map Grid.ofRows
private theorem box27823_7_gram28_right_eq : splitChild? row27823Orientation.signs box27823_7_gram28_run0 0 0 3 11 (-79951793858137) true = box27823_7_gram28_right := by decide +kernel

private def box27823_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram28_left.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_7_gram29_run0 : Option (Grid 12) := box27823_7_gram29_run0Rows.map Grid.ofRows
private theorem box27823_7_gram29_run0_eq : (box27823_7_gram28_left.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_7_gram29_run0 := by decide +kernel

private theorem box27823_7_gram29_run : box27823_7_gram28_left.bind (run row27823Orientation.signs 1 0x98b3) = box27823_7_gram29_run0 :=
  box27823_7_gram29_run0_eq

private def box27823_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram29_run0 0 0 1 11 (86250528289872) false).map Grid.toRows)
private def box27823_7_gram29_left : Option (Grid 12) := box27823_7_gram29_leftRows.map Grid.ofRows
private theorem box27823_7_gram29_left_eq : splitChild? row27823Orientation.signs box27823_7_gram29_run0 0 0 1 11 (86250528289872) false = box27823_7_gram29_left := by decide +kernel

private def box27823_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram29_run0 0 0 1 11 (86250528289872) true).map Grid.toRows)
private def box27823_7_gram29_right : Option (Grid 12) := box27823_7_gram29_rightRows.map Grid.ofRows
private theorem box27823_7_gram29_right_eq : splitChild? row27823Orientation.signs box27823_7_gram29_run0 0 0 1 11 (86250528289872) true = box27823_7_gram29_right := by decide +kernel

private def box27823_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram29_left.bind (run row27823Orientation.signs 3 0x91b881b384b1))).map Grid.toRows)
private def box27823_7_gram30_run0 : Option (Grid 12) := box27823_7_gram30_run0Rows.map Grid.ofRows
private theorem box27823_7_gram30_run0_eq : (box27823_7_gram29_left.bind (run row27823Orientation.signs 3 0x91b881b384b1)) = box27823_7_gram30_run0 := by decide +kernel

private theorem box27823_7_gram30_run : box27823_7_gram29_left.bind (run row27823Orientation.signs 3 0x91b881b384b1) = box27823_7_gram30_run0 :=
  box27823_7_gram30_run0_eq

private def box27823_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram30_run0 0 0 3 11 (-89752659255697) false).map Grid.toRows)
private def box27823_7_gram30_left : Option (Grid 12) := box27823_7_gram30_leftRows.map Grid.ofRows
private theorem box27823_7_gram30_left_eq : splitChild? row27823Orientation.signs box27823_7_gram30_run0 0 0 3 11 (-89752659255697) false = box27823_7_gram30_left := by decide +kernel

private def box27823_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram30_run0 0 0 3 11 (-89752659255697) true).map Grid.toRows)
private def box27823_7_gram30_right : Option (Grid 12) := box27823_7_gram30_rightRows.map Grid.ofRows
private theorem box27823_7_gram30_right_eq : splitChild? row27823Orientation.signs box27823_7_gram30_run0 0 0 3 11 (-89752659255697) true = box27823_7_gram30_right := by decide +kernel

private def box27823_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram30_left.bind (run row27823Orientation.signs 21 0xa094a062a981a281608161a8a1848493819382b160b14391903161b021b061b898b391b380b3b253b031))).map Grid.toRows)
private def box27823_7_gram31_run0 : Option (Grid 12) := box27823_7_gram31_run0Rows.map Grid.ofRows
private theorem box27823_7_gram31_run0_eq : (box27823_7_gram30_left.bind (run row27823Orientation.signs 21 0xa094a062a981a281608161a8a1848493819382b160b14391903161b021b061b898b391b380b3b253b031)) = box27823_7_gram31_run0 := by decide +kernel

private theorem box27823_7_gram31_run : box27823_7_gram30_left.bind (run row27823Orientation.signs 21 0xa094a062a981a281608161a8a1848493819382b160b14391903161b021b061b898b391b380b3b253b031) = box27823_7_gram31_run0 :=
  box27823_7_gram31_run0_eq

def box27823_7_gram31 : Tree 12 := .close 21 0xa094a062a981a281608161a8a1848493819382b160b14391903161b021b061b898b391b380b3b253b031
private theorem box27823_7_gram31_checked : box27823_7_gram31.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box27823_7_gram31_run (by decide +kernel)

private def box27823_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram30_right.bind (run row27823Orientation.signs 18 0xa094a06260b1a981a28161a8a184849381934391903121b061b8a19498b391b3b253b031))).map Grid.toRows)
private def box27823_7_gram32_run0 : Option (Grid 12) := box27823_7_gram32_run0Rows.map Grid.ofRows
private theorem box27823_7_gram32_run0_eq : (box27823_7_gram30_right.bind (run row27823Orientation.signs 18 0xa094a06260b1a981a28161a8a184849381934391903121b061b8a19498b391b3b253b031)) = box27823_7_gram32_run0 := by decide +kernel

private theorem box27823_7_gram32_run : box27823_7_gram30_right.bind (run row27823Orientation.signs 18 0xa094a06260b1a981a28161a8a184849381934391903121b061b8a19498b391b3b253b031) = box27823_7_gram32_run0 :=
  box27823_7_gram32_run0_eq

def box27823_7_gram32 : Tree 12 := .close 18 0xa094a06260b1a981a28161a8a184849381934391903121b061b8a19498b391b3b253b031
private theorem box27823_7_gram32_checked : box27823_7_gram32.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box27823_7_gram32_run (by decide +kernel)

def box27823_7_gram30 : Tree 12 := .split 3 0x91b881b384b1 3 11 (-89752659255697) box27823_7_gram31 box27823_7_gram32
private theorem box27823_7_gram30_checked : box27823_7_gram30.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box27823_7_gram30_run box27823_7_gram30_left_eq box27823_7_gram30_right_eq box27823_7_gram31_checked box27823_7_gram32_checked

private def box27823_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram29_right.bind (run row27823Orientation.signs 7 0x321064a861b3849384b143b1b041))).map Grid.toRows)
private def box27823_7_gram33_run0 : Option (Grid 12) := box27823_7_gram33_run0Rows.map Grid.ofRows
private theorem box27823_7_gram33_run0_eq : (box27823_7_gram29_right.bind (run row27823Orientation.signs 7 0x321064a861b3849384b143b1b041)) = box27823_7_gram33_run0 := by decide +kernel

private theorem box27823_7_gram33_run : box27823_7_gram29_right.bind (run row27823Orientation.signs 7 0x321064a861b3849384b143b1b041) = box27823_7_gram33_run0 :=
  box27823_7_gram33_run0_eq

private def box27823_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram33_run0 0 0 3 11 (-89752659255697) false).map Grid.toRows)
private def box27823_7_gram33_left : Option (Grid 12) := box27823_7_gram33_leftRows.map Grid.ofRows
private theorem box27823_7_gram33_left_eq : splitChild? row27823Orientation.signs box27823_7_gram33_run0 0 0 3 11 (-89752659255697) false = box27823_7_gram33_left := by decide +kernel

private def box27823_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram33_run0 0 0 3 11 (-89752659255697) true).map Grid.toRows)
private def box27823_7_gram33_right : Option (Grid 12) := box27823_7_gram33_rightRows.map Grid.ofRows
private theorem box27823_7_gram33_right_eq : splitChild? row27823Orientation.signs box27823_7_gram33_run0 0 0 3 11 (-89752659255697) true = box27823_7_gram33_right := by decide +kernel

private def box27823_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram33_left.bind (run row27823Orientation.signs 32 0x9140913090a4a062a98191409083a253a310321021a780a4a062a25360b4a394a094a5b1a9815341a041914064a8a1848493908354b180914031549032502150a18671b5618498b395b391b3b493b75343b150b1b031))).map Grid.toRows)
private def box27823_7_gram34_run0 : Option (Grid 12) := box27823_7_gram34_run0Rows.map Grid.ofRows
private theorem box27823_7_gram34_run0_eq : (box27823_7_gram33_left.bind (run row27823Orientation.signs 32 0x9140913090a4a062a98191409083a253a310321021a780a4a062a25360b4a394a094a5b1a9815341a041914064a8a1848493908354b180914031549032502150a18671b5618498b395b391b3b493b75343b150b1b031)) = box27823_7_gram34_run0 := by decide +kernel

private def box27823_7_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram34_run0.bind (run row27823Orientation.signs 11 0x9140913090a4a062a98191409083a253a310321021a7))).map Grid.toRows)
private def box27823_7_gram34_run32 : Option (Grid 12) := box27823_7_gram34_run32Rows.map Grid.ofRows
private theorem box27823_7_gram34_run32_eq : (box27823_7_gram34_run0.bind (run row27823Orientation.signs 11 0x9140913090a4a062a98191409083a253a310321021a7)) = box27823_7_gram34_run32 := by decide +kernel

private theorem box27823_7_gram34_run : box27823_7_gram33_left.bind (run row27823Orientation.signs 43 0x9140913090a4a062a98191409083a253a310321021a780a4a062a25360b4a394a094a5b1a9815341a041914064a8a1848493908354b180914031549032502150a18671b5618498b395b391b3b493b75343b150b1b031) = box27823_7_gram34_run32 :=
  run_from_eq row27823Orientation.signs 32 11 0x9140913090a4a062a98191409083a253a310321021a780a4a062a25360b4a394a094a5b1a9815341a041914064a8a1848493908354b180914031549032502150a18671b5618498b395b391b3b493b75343b150b1b031 box27823_7_gram34_run0_eq (box27823_7_gram34_run32_eq)

def box27823_7_gram34 : Tree 12 := .close 43 0x9140913090a4a062a98191409083a253a310321021a780a4a062a25360b4a394a094a5b1a9815341a041914064a8a1848493908354b180914031549032502150a18671b5618498b395b391b3b493b75343b150b1b031
private theorem box27823_7_gram34_checked : box27823_7_gram34.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram33_left = true :=
  Tree.checkToFrom_close_eq box27823_7_gram34_run (by decide +kernel)

private def box27823_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram33_right.bind (run row27823Orientation.signs 29 0x90a49083a06280a1a2b060a8a094a06260b18091a981a28161a8a18484939053ba8121b0a186618498b395b391b381b380b3b25353b150b1b031))).map Grid.toRows)
private def box27823_7_gram35_run0 : Option (Grid 12) := box27823_7_gram35_run0Rows.map Grid.ofRows
private theorem box27823_7_gram35_run0_eq : (box27823_7_gram33_right.bind (run row27823Orientation.signs 29 0x90a49083a06280a1a2b060a8a094a06260b18091a981a28161a8a18484939053ba8121b0a186618498b395b391b381b380b3b25353b150b1b031)) = box27823_7_gram35_run0 := by decide +kernel

private theorem box27823_7_gram35_run : box27823_7_gram33_right.bind (run row27823Orientation.signs 29 0x90a49083a06280a1a2b060a8a094a06260b18091a981a28161a8a18484939053ba8121b0a186618498b395b391b381b380b3b25353b150b1b031) = box27823_7_gram35_run0 :=
  box27823_7_gram35_run0_eq

def box27823_7_gram35 : Tree 12 := .close 29 0x90a49083a06280a1a2b060a8a094a06260b18091a981a28161a8a18484939053ba8121b0a186618498b395b391b381b380b3b25353b150b1b031
private theorem box27823_7_gram35_checked : box27823_7_gram35.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram33_right = true :=
  Tree.checkToFrom_close_eq box27823_7_gram35_run (by decide +kernel)

def box27823_7_gram33 : Tree 12 := .split 7 0x321064a861b3849384b143b1b041 3 11 (-89752659255697) box27823_7_gram34 box27823_7_gram35
private theorem box27823_7_gram33_checked : box27823_7_gram33.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram29_right = true :=
  Tree.checkToFrom_split_eq box27823_7_gram33_run box27823_7_gram33_left_eq box27823_7_gram33_right_eq box27823_7_gram34_checked box27823_7_gram35_checked

def box27823_7_gram29 : Tree 12 := .split 1 0x98b3 1 11 (86250528289872) box27823_7_gram30 box27823_7_gram33
private theorem box27823_7_gram29_checked : box27823_7_gram29.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram28_left = true :=
  Tree.checkToFrom_split_eq box27823_7_gram29_run box27823_7_gram29_left_eq box27823_7_gram29_right_eq box27823_7_gram30_checked box27823_7_gram33_checked

private def box27823_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram28_right.bind (run row27823Orientation.signs 2 0x8593a3b8))).map Grid.toRows)
private def box27823_7_gram36_run0 : Option (Grid 12) := box27823_7_gram36_run0Rows.map Grid.ofRows
private theorem box27823_7_gram36_run0_eq : (box27823_7_gram28_right.bind (run row27823Orientation.signs 2 0x8593a3b8)) = box27823_7_gram36_run0 := by decide +kernel

private theorem box27823_7_gram36_run : box27823_7_gram28_right.bind (run row27823Orientation.signs 2 0x8593a3b8) = box27823_7_gram36_run0 :=
  box27823_7_gram36_run0_eq

private def box27823_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram36_run0 0 0 1 11 (86250528289872) false).map Grid.toRows)
private def box27823_7_gram36_left : Option (Grid 12) := box27823_7_gram36_leftRows.map Grid.ofRows
private theorem box27823_7_gram36_left_eq : splitChild? row27823Orientation.signs box27823_7_gram36_run0 0 0 1 11 (86250528289872) false = box27823_7_gram36_left := by decide +kernel

private def box27823_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram36_run0 0 0 1 11 (86250528289872) true).map Grid.toRows)
private def box27823_7_gram36_right : Option (Grid 12) := box27823_7_gram36_rightRows.map Grid.ofRows
private theorem box27823_7_gram36_right_eq : splitChild? row27823Orientation.signs box27823_7_gram36_run0 0 0 1 11 (86250528289872) true = box27823_7_gram36_right := by decide +kernel

private def box27823_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram36_left.bind (run row27823Orientation.signs 14 0xb25161b021b03210b251425121b05490b21061b881b3b253b0315021))).map Grid.toRows)
private def box27823_7_gram37_run0 : Option (Grid 12) := box27823_7_gram37_run0Rows.map Grid.ofRows
private theorem box27823_7_gram37_run0_eq : (box27823_7_gram36_left.bind (run row27823Orientation.signs 14 0xb25161b021b03210b251425121b05490b21061b881b3b253b0315021)) = box27823_7_gram37_run0 := by decide +kernel

private theorem box27823_7_gram37_run : box27823_7_gram36_left.bind (run row27823Orientation.signs 14 0xb25161b021b03210b251425121b05490b21061b881b3b253b0315021) = box27823_7_gram37_run0 :=
  box27823_7_gram37_run0_eq

private def box27823_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram37_run0 0 0 3 11 (-70150928460578) false).map Grid.toRows)
private def box27823_7_gram37_left : Option (Grid 12) := box27823_7_gram37_leftRows.map Grid.ofRows
private theorem box27823_7_gram37_left_eq : splitChild? row27823Orientation.signs box27823_7_gram37_run0 0 0 3 11 (-70150928460578) false = box27823_7_gram37_left := by decide +kernel

private def box27823_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram37_run0 0 0 3 11 (-70150928460578) true).map Grid.toRows)
private def box27823_7_gram37_right : Option (Grid 12) := box27823_7_gram37_rightRows.map Grid.ofRows
private theorem box27823_7_gram37_right_eq : splitChild? row27823Orientation.signs box27823_7_gram37_run0 0 0 3 11 (-70150928460578) true = box27823_7_gram37_right := by decide +kernel

private def box27823_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram37_left.bind (run row27823Orientation.signs 32 0xba43a3b2b4a2ba62a381a281b26182614231ba21a82121b0321061a842a6a18482b3b4816481a2818261b25161b021b08490819332b160b143919031a19498b391b380b3b031))).map Grid.toRows)
private def box27823_7_gram38_run0 : Option (Grid 12) := box27823_7_gram38_run0Rows.map Grid.ofRows
private theorem box27823_7_gram38_run0_eq : (box27823_7_gram37_left.bind (run row27823Orientation.signs 32 0xba43a3b2b4a2ba62a381a281b26182614231ba21a82121b0321061a842a6a18482b3b4816481a2818261b25161b021b08490819332b160b143919031a19498b391b380b3b031)) = box27823_7_gram38_run0 := by decide +kernel

private def box27823_7_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram38_run0.bind (run row27823Orientation.signs 3 0xba43a3b2b4a2))).map Grid.toRows)
private def box27823_7_gram38_run32 : Option (Grid 12) := box27823_7_gram38_run32Rows.map Grid.ofRows
private theorem box27823_7_gram38_run32_eq : (box27823_7_gram38_run0.bind (run row27823Orientation.signs 3 0xba43a3b2b4a2)) = box27823_7_gram38_run32 := by decide +kernel

private theorem box27823_7_gram38_run : box27823_7_gram37_left.bind (run row27823Orientation.signs 35 0xba43a3b2b4a2ba62a381a281b26182614231ba21a82121b0321061a842a6a18482b3b4816481a2818261b25161b021b08490819332b160b143919031a19498b391b380b3b031) = box27823_7_gram38_run32 :=
  run_from_eq row27823Orientation.signs 32 3 0xba43a3b2b4a2ba62a381a281b26182614231ba21a82121b0321061a842a6a18482b3b4816481a2818261b25161b021b08490819332b160b143919031a19498b391b380b3b031 box27823_7_gram38_run0_eq (box27823_7_gram38_run32_eq)

def box27823_7_gram38 : Tree 12 := .close 35 0xba43a3b2b4a2ba62a381a281b26182614231ba21a82121b0321061a842a6a18482b3b4816481a2818261b25161b021b08490819332b160b143919031a19498b391b380b3b031
private theorem box27823_7_gram38_checked : box27823_7_gram38.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram37_left = true :=
  Tree.checkToFrom_close_eq box27823_7_gram38_run (by decide +kernel)

private def box27823_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram37_right.bind (run row27823Orientation.signs 22 0x321021a832b6a18482b332b1b26161b021b084906320b21063b898b381b380b3905353b132b160b150b1b031))).map Grid.toRows)
private def box27823_7_gram39_run0 : Option (Grid 12) := box27823_7_gram39_run0Rows.map Grid.ofRows
private theorem box27823_7_gram39_run0_eq : (box27823_7_gram37_right.bind (run row27823Orientation.signs 22 0x321021a832b6a18482b332b1b26161b021b084906320b21063b898b381b380b3905353b132b160b150b1b031)) = box27823_7_gram39_run0 := by decide +kernel

private theorem box27823_7_gram39_run : box27823_7_gram37_right.bind (run row27823Orientation.signs 22 0x321021a832b6a18482b332b1b26161b021b084906320b21063b898b381b380b3905353b132b160b150b1b031) = box27823_7_gram39_run0 :=
  box27823_7_gram39_run0_eq

def box27823_7_gram39 : Tree 12 := .close 22 0x321021a832b6a18482b332b1b26161b021b084906320b21063b898b381b380b3905353b132b160b150b1b031
private theorem box27823_7_gram39_checked : box27823_7_gram39.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box27823_7_gram39_run (by decide +kernel)

def box27823_7_gram37 : Tree 12 := .split 14 0xb25161b021b03210b251425121b05490b21061b881b3b253b0315021 3 11 (-70150928460578) box27823_7_gram38 box27823_7_gram39
private theorem box27823_7_gram37_checked : box27823_7_gram37.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram36_left = true :=
  Tree.checkToFrom_split_eq box27823_7_gram37_run box27823_7_gram37_left_eq box27823_7_gram37_right_eq box27823_7_gram38_checked box27823_7_gram39_checked

private theorem box27823_7_gram40_run : box27823_7_gram36_right.bind (run row27823Orientation.signs 0 0x0) = box27823_7_gram36_right :=
  run_from_zero row27823Orientation.signs 0 box27823_7_gram36_right

private def box27823_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram36_right 0 0 3 11 (-70150928460578) false).map Grid.toRows)
private def box27823_7_gram40_left : Option (Grid 12) := box27823_7_gram40_leftRows.map Grid.ofRows
private theorem box27823_7_gram40_left_eq : splitChild? row27823Orientation.signs box27823_7_gram36_right 0 0 3 11 (-70150928460578) false = box27823_7_gram40_left := by decide +kernel

private def box27823_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram36_right 0 0 3 11 (-70150928460578) true).map Grid.toRows)
private def box27823_7_gram40_right : Option (Grid 12) := box27823_7_gram40_rightRows.map Grid.ofRows
private theorem box27823_7_gram40_right_eq : splitChild? row27823Orientation.signs box27823_7_gram36_right 0 0 3 11 (-70150928460578) true = box27823_7_gram40_right := by decide +kernel

private def box27823_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram40_left.bind (run row27823Orientation.signs 6 0xba8161b881b3b25353b1b031))).map Grid.toRows)
private def box27823_7_gram41_run0 : Option (Grid 12) := box27823_7_gram41_run0Rows.map Grid.ofRows
private theorem box27823_7_gram41_run0_eq : (box27823_7_gram40_left.bind (run row27823Orientation.signs 6 0xba8161b881b3b25353b1b031)) = box27823_7_gram41_run0 := by decide +kernel

private theorem box27823_7_gram41_run : box27823_7_gram40_left.bind (run row27823Orientation.signs 6 0xba8161b881b3b25353b1b031) = box27823_7_gram41_run0 :=
  box27823_7_gram41_run0_eq

private def box27823_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram41_run0 0 0 1 11 (95501369119563) false).map Grid.toRows)
private def box27823_7_gram41_left : Option (Grid 12) := box27823_7_gram41_leftRows.map Grid.ofRows
private theorem box27823_7_gram41_left_eq : splitChild? row27823Orientation.signs box27823_7_gram41_run0 0 0 1 11 (95501369119563) false = box27823_7_gram41_left := by decide +kernel

private def box27823_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram41_run0 0 0 1 11 (95501369119563) true).map Grid.toRows)
private def box27823_7_gram41_right : Option (Grid 12) := box27823_7_gram41_rightRows.map Grid.ofRows
private theorem box27823_7_gram41_right_eq : splitChild? row27823Orientation.signs box27823_7_gram41_run0 0 0 1 11 (95501369119563) true = box27823_7_gram41_right := by decide +kernel

private def box27823_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram41_left.bind (run row27823Orientation.signs 32 0xa82121b0b21021a771b5a184a2b38493a18282b14391ba81b781a281b261826161b021b0b210321061b871b5b785a3b485b391b381b3b493b25384b1a3b153b143b160b1b03161b021b0))).map Grid.toRows)
private def box27823_7_gram42_run0 : Option (Grid 12) := box27823_7_gram42_run0Rows.map Grid.ofRows
private theorem box27823_7_gram42_run0_eq : (box27823_7_gram41_left.bind (run row27823Orientation.signs 32 0xa82121b0b21021a771b5a184a2b38493a18282b14391ba81b781a281b261826161b021b0b210321061b871b5b785a3b485b391b381b3b493b25384b1a3b153b143b160b1b03161b021b0)) = box27823_7_gram42_run0 := by decide +kernel

private def box27823_7_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram42_run0.bind (run row27823Orientation.signs 5 0xa82121b0b21021a771b5))).map Grid.toRows)
private def box27823_7_gram42_run32 : Option (Grid 12) := box27823_7_gram42_run32Rows.map Grid.ofRows
private theorem box27823_7_gram42_run32_eq : (box27823_7_gram42_run0.bind (run row27823Orientation.signs 5 0xa82121b0b21021a771b5)) = box27823_7_gram42_run32 := by decide +kernel

private theorem box27823_7_gram42_run : box27823_7_gram41_left.bind (run row27823Orientation.signs 37 0xa82121b0b21021a771b5a184a2b38493a18282b14391ba81b781a281b261826161b021b0b210321061b871b5b785a3b485b391b381b3b493b25384b1a3b153b143b160b1b03161b021b0) = box27823_7_gram42_run32 :=
  run_from_eq row27823Orientation.signs 32 5 0xa82121b0b21021a771b5a184a2b38493a18282b14391ba81b781a281b261826161b021b0b210321061b871b5b785a3b485b391b381b3b493b25384b1a3b153b143b160b1b03161b021b0 box27823_7_gram42_run0_eq (box27823_7_gram42_run32_eq)

def box27823_7_gram42 : Tree 12 := .close 37 0xa82121b0b21021a771b5a184a2b38493a18282b14391ba81b781a281b261826161b021b0b210321061b871b5b785a3b485b391b381b3b493b25384b1a3b153b143b160b1b03161b021b0
private theorem box27823_7_gram42_checked : box27823_7_gram42.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram41_left = true :=
  Tree.checkToFrom_close_eq box27823_7_gram42_run (by decide +kernel)

private def box27823_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram41_right.bind (run row27823Orientation.signs 32 0xa8218230321021a771b5a184a2b38491ba81b781b261826161b021b0325061b871b5b785a3b485b391b381b380b3b4938493b25384b1a3b153b143b160b150b1ba81b031))).map Grid.toRows)
private def box27823_7_gram43_run0 : Option (Grid 12) := box27823_7_gram43_run0Rows.map Grid.ofRows
private theorem box27823_7_gram43_run0_eq : (box27823_7_gram41_right.bind (run row27823Orientation.signs 32 0xa8218230321021a771b5a184a2b38491ba81b781b261826161b021b0325061b871b5b785a3b485b391b381b380b3b4938493b25384b1a3b153b143b160b150b1ba81b031)) = box27823_7_gram43_run0 := by decide +kernel

private def box27823_7_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram43_run0.bind (run row27823Orientation.signs 2 0xa8218230))).map Grid.toRows)
private def box27823_7_gram43_run32 : Option (Grid 12) := box27823_7_gram43_run32Rows.map Grid.ofRows
private theorem box27823_7_gram43_run32_eq : (box27823_7_gram43_run0.bind (run row27823Orientation.signs 2 0xa8218230)) = box27823_7_gram43_run32 := by decide +kernel

private theorem box27823_7_gram43_run : box27823_7_gram41_right.bind (run row27823Orientation.signs 34 0xa8218230321021a771b5a184a2b38491ba81b781b261826161b021b0325061b871b5b785a3b485b391b381b380b3b4938493b25384b1a3b153b143b160b150b1ba81b031) = box27823_7_gram43_run32 :=
  run_from_eq row27823Orientation.signs 32 2 0xa8218230321021a771b5a184a2b38491ba81b781b261826161b021b0325061b871b5b785a3b485b391b381b380b3b4938493b25384b1a3b153b143b160b150b1ba81b031 box27823_7_gram43_run0_eq (box27823_7_gram43_run32_eq)

def box27823_7_gram43 : Tree 12 := .close 34 0xa8218230321021a771b5a184a2b38491ba81b781b261826161b021b0325061b871b5b785a3b485b391b381b380b3b4938493b25384b1a3b153b143b160b150b1ba81b031
private theorem box27823_7_gram43_checked : box27823_7_gram43.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram41_right = true :=
  Tree.checkToFrom_close_eq box27823_7_gram43_run (by decide +kernel)

def box27823_7_gram41 : Tree 12 := .split 6 0xba8161b881b3b25353b1b031 1 11 (95501369119563) box27823_7_gram42 box27823_7_gram43
private theorem box27823_7_gram41_checked : box27823_7_gram41.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram40_left = true :=
  Tree.checkToFrom_split_eq box27823_7_gram41_run box27823_7_gram41_left_eq box27823_7_gram41_right_eq box27823_7_gram42_checked box27823_7_gram43_checked

private def box27823_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram40_right.bind (run row27823Orientation.signs 25 0xa094a06260b1a981a28161a8a18482b3b25384903210819380918261903161b021b061b898b391b381b380b3b25353b1b031))).map Grid.toRows)
private def box27823_7_gram44_run0 : Option (Grid 12) := box27823_7_gram44_run0Rows.map Grid.ofRows
private theorem box27823_7_gram44_run0_eq : (box27823_7_gram40_right.bind (run row27823Orientation.signs 25 0xa094a06260b1a981a28161a8a18482b3b25384903210819380918261903161b021b061b898b391b381b380b3b25353b1b031)) = box27823_7_gram44_run0 := by decide +kernel

private theorem box27823_7_gram44_run : box27823_7_gram40_right.bind (run row27823Orientation.signs 25 0xa094a06260b1a981a28161a8a18482b3b25384903210819380918261903161b021b061b898b391b381b380b3b25353b1b031) = box27823_7_gram44_run0 :=
  box27823_7_gram44_run0_eq

def box27823_7_gram44 : Tree 12 := .close 25 0xa094a06260b1a981a28161a8a18482b3b25384903210819380918261903161b021b061b898b391b381b380b3b25353b1b031
private theorem box27823_7_gram44_checked : box27823_7_gram44.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram40_right = true :=
  Tree.checkToFrom_close_eq box27823_7_gram44_run (by decide +kernel)

def box27823_7_gram40 : Tree 12 := .split 0 0x0 3 11 (-70150928460578) box27823_7_gram41 box27823_7_gram44
private theorem box27823_7_gram40_checked : box27823_7_gram40.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram36_right = true :=
  Tree.checkToFrom_split_eq box27823_7_gram40_run box27823_7_gram40_left_eq box27823_7_gram40_right_eq box27823_7_gram41_checked box27823_7_gram44_checked

def box27823_7_gram36 : Tree 12 := .split 2 0x8593a3b8 1 11 (86250528289872) box27823_7_gram37 box27823_7_gram40
private theorem box27823_7_gram36_checked : box27823_7_gram36.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram28_right = true :=
  Tree.checkToFrom_split_eq box27823_7_gram36_run box27823_7_gram36_left_eq box27823_7_gram36_right_eq box27823_7_gram37_checked box27823_7_gram40_checked

def box27823_7_gram28 : Tree 12 := .split 1 0xb041 3 11 (-79951793858137) box27823_7_gram29 box27823_7_gram36
private theorem box27823_7_gram28_checked : box27823_7_gram28.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box27823_7_gram28_run box27823_7_gram28_left_eq box27823_7_gram28_right_eq box27823_7_gram29_checked box27823_7_gram36_checked

def box27823_7_gram22 : Tree 12 := .split 0 0x0 1 11 (67748846630491) box27823_7_gram23 box27823_7_gram28
private theorem box27823_7_gram22_checked : box27823_7_gram22.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram21_left = true :=
  Tree.checkToFrom_split_eq box27823_7_gram22_run box27823_7_gram22_left_eq box27823_7_gram22_right_eq box27823_7_gram23_checked box27823_7_gram28_checked

private def box27823_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram21_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_7_gram45_run0 : Option (Grid 12) := box27823_7_gram45_run0Rows.map Grid.ofRows
private theorem box27823_7_gram45_run0_eq : (box27823_7_gram21_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_7_gram45_run0 := by decide +kernel

private theorem box27823_7_gram45_run : box27823_7_gram21_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_7_gram45_run0 :=
  box27823_7_gram45_run0_eq

def box27823_7_gram45 : Tree 12 := .close 1 0x98b3
private theorem box27823_7_gram45_checked : box27823_7_gram45.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box27823_7_gram45_run (by decide +kernel)

def box27823_7_gram21 : Tree 12 := .split 0 0x0 3 11 (-60350063063018) box27823_7_gram22 box27823_7_gram45
private theorem box27823_7_gram21_checked : box27823_7_gram21.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box27823_7_gram21_run box27823_7_gram21_left_eq box27823_7_gram21_right_eq box27823_7_gram22_checked box27823_7_gram45_checked

private def box27823_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram20_right.bind (run row27823Orientation.signs 6 0xa1b871b584b1ba81b781b041))).map Grid.toRows)
private def box27823_7_gram46_run0 : Option (Grid 12) := box27823_7_gram46_run0Rows.map Grid.ofRows
private theorem box27823_7_gram46_run0_eq : (box27823_7_gram20_right.bind (run row27823Orientation.signs 6 0xa1b871b584b1ba81b781b041)) = box27823_7_gram46_run0 := by decide +kernel

private theorem box27823_7_gram46_run : box27823_7_gram20_right.bind (run row27823Orientation.signs 6 0xa1b871b584b1ba81b781b041) = box27823_7_gram46_run0 :=
  box27823_7_gram46_run0_eq

private def box27823_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram46_run0 0 0 3 11 (-60350063063018) false).map Grid.toRows)
private def box27823_7_gram46_left : Option (Grid 12) := box27823_7_gram46_leftRows.map Grid.ofRows
private theorem box27823_7_gram46_left_eq : splitChild? row27823Orientation.signs box27823_7_gram46_run0 0 0 3 11 (-60350063063018) false = box27823_7_gram46_left := by decide +kernel

private def box27823_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram46_run0 0 0 3 11 (-60350063063018) true).map Grid.toRows)
private def box27823_7_gram46_right : Option (Grid 12) := box27823_7_gram46_rightRows.map Grid.ofRows
private theorem box27823_7_gram46_right_eq : splitChild? row27823Orientation.signs box27823_7_gram46_run0 0 0 3 11 (-60350063063018) true = box27823_7_gram46_right := by decide +kernel

private def box27823_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram46_left.bind (run row27823Orientation.signs 7 0xa394a981a041a18491b3849343b1))).map Grid.toRows)
private def box27823_7_gram47_run0 : Option (Grid 12) := box27823_7_gram47_run0Rows.map Grid.ofRows
private theorem box27823_7_gram47_run0_eq : (box27823_7_gram46_left.bind (run row27823Orientation.signs 7 0xa394a981a041a18491b3849343b1)) = box27823_7_gram47_run0 := by decide +kernel

private theorem box27823_7_gram47_run : box27823_7_gram46_left.bind (run row27823Orientation.signs 7 0xa394a981a041a18491b3849343b1) = box27823_7_gram47_run0 :=
  box27823_7_gram47_run0_eq

private def box27823_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram47_run0 0 0 1 11 (136912359851934) false).map Grid.toRows)
private def box27823_7_gram47_left : Option (Grid 12) := box27823_7_gram47_leftRows.map Grid.ofRows
private theorem box27823_7_gram47_left_eq : splitChild? row27823Orientation.signs box27823_7_gram47_run0 0 0 1 11 (136912359851934) false = box27823_7_gram47_left := by decide +kernel

private def box27823_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram47_run0 0 0 1 11 (136912359851934) true).map Grid.toRows)
private def box27823_7_gram47_right : Option (Grid 12) := box27823_7_gram47_rightRows.map Grid.ofRows
private theorem box27823_7_gram47_right_eq : splitChild? row27823Orientation.signs box27823_7_gram47_run0 0 0 1 11 (136912359851934) true = box27823_7_gram47_right := by decide +kernel

private def box27823_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram47_left.bind (run row27823Orientation.signs 5 0x3210a281215050b1b031))).map Grid.toRows)
private def box27823_7_gram48_run0 : Option (Grid 12) := box27823_7_gram48_run0Rows.map Grid.ofRows
private theorem box27823_7_gram48_run0_eq : (box27823_7_gram47_left.bind (run row27823Orientation.signs 5 0x3210a281215050b1b031)) = box27823_7_gram48_run0 := by decide +kernel

private theorem box27823_7_gram48_run : box27823_7_gram47_left.bind (run row27823Orientation.signs 5 0x3210a281215050b1b031) = box27823_7_gram48_run0 :=
  box27823_7_gram48_run0_eq

private def box27823_7_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram48_run0 0 0 3 11 (-79951793858137) false).map Grid.toRows)
private def box27823_7_gram48_left : Option (Grid 12) := box27823_7_gram48_leftRows.map Grid.ofRows
private theorem box27823_7_gram48_left_eq : splitChild? row27823Orientation.signs box27823_7_gram48_run0 0 0 3 11 (-79951793858137) false = box27823_7_gram48_left := by decide +kernel

private def box27823_7_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram48_run0 0 0 3 11 (-79951793858137) true).map Grid.toRows)
private def box27823_7_gram48_right : Option (Grid 12) := box27823_7_gram48_rightRows.map Grid.ofRows
private theorem box27823_7_gram48_right_eq : splitChild? row27823Orientation.signs box27823_7_gram48_run0 0 0 3 11 (-79951793858137) true = box27823_7_gram48_right := by decide +kernel

private def box27823_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram48_left.bind (run row27823Orientation.signs 29 0x42b6b2a342312130b210321021a7a394a253a372a981a28121304210321064a821a7a1848493a253325073b8a3b498b391b3b49343b150b1b031))).map Grid.toRows)
private def box27823_7_gram49_run0 : Option (Grid 12) := box27823_7_gram49_run0Rows.map Grid.ofRows
private theorem box27823_7_gram49_run0_eq : (box27823_7_gram48_left.bind (run row27823Orientation.signs 29 0x42b6b2a342312130b210321021a7a394a253a372a981a28121304210321064a821a7a1848493a253325073b8a3b498b391b3b49343b150b1b031)) = box27823_7_gram49_run0 := by decide +kernel

private theorem box27823_7_gram49_run : box27823_7_gram48_left.bind (run row27823Orientation.signs 29 0x42b6b2a342312130b210321021a7a394a253a372a981a28121304210321064a821a7a1848493a253325073b8a3b498b391b3b49343b150b1b031) = box27823_7_gram49_run0 :=
  box27823_7_gram49_run0_eq

def box27823_7_gram49 : Tree 12 := .close 29 0x42b6b2a342312130b210321021a7a394a253a372a981a28121304210321064a821a7a1848493a253325073b8a3b498b391b3b49343b150b1b031
private theorem box27823_7_gram49_checked : box27823_7_gram49.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram48_left = true :=
  Tree.checkToFrom_close_eq box27823_7_gram49_run (by decide +kernel)

private def box27823_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram48_right.bind (run row27823Orientation.signs 1 0x63b8))).map Grid.toRows)
private def box27823_7_gram50_run0 : Option (Grid 12) := box27823_7_gram50_run0Rows.map Grid.ofRows
private theorem box27823_7_gram50_run0_eq : (box27823_7_gram48_right.bind (run row27823Orientation.signs 1 0x63b8)) = box27823_7_gram50_run0 := by decide +kernel

private theorem box27823_7_gram50_run : box27823_7_gram48_right.bind (run row27823Orientation.signs 1 0x63b8) = box27823_7_gram50_run0 :=
  box27823_7_gram50_run0_eq

private def box27823_7_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram50_run0 0 0 1 11 (120832284900594) false).map Grid.toRows)
private def box27823_7_gram50_left : Option (Grid 12) := box27823_7_gram50_leftRows.map Grid.ofRows
private theorem box27823_7_gram50_left_eq : splitChild? row27823Orientation.signs box27823_7_gram50_run0 0 0 1 11 (120832284900594) false = box27823_7_gram50_left := by decide +kernel

private def box27823_7_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram50_run0 0 0 1 11 (120832284900594) true).map Grid.toRows)
private def box27823_7_gram50_right : Option (Grid 12) := box27823_7_gram50_rightRows.map Grid.ofRows
private theorem box27823_7_gram50_right_eq : splitChild? row27823Orientation.signs box27823_7_gram50_run0 0 0 1 11 (120832284900594) true = box27823_7_gram50_right := by decide +kernel

private def box27823_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram50_left.bind (run row27823Orientation.signs 8 0x325064a8a184849384b143b150b1b031))).map Grid.toRows)
private def box27823_7_gram51_run0 : Option (Grid 12) := box27823_7_gram51_run0Rows.map Grid.ofRows
private theorem box27823_7_gram51_run0_eq : (box27823_7_gram50_left.bind (run row27823Orientation.signs 8 0x325064a8a184849384b143b150b1b031)) = box27823_7_gram51_run0 := by decide +kernel

private theorem box27823_7_gram51_run : box27823_7_gram50_left.bind (run row27823Orientation.signs 8 0x325064a8a184849384b143b150b1b031) = box27823_7_gram51_run0 :=
  box27823_7_gram51_run0_eq

private def box27823_7_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram51_run0 0 0 3 11 (-70150928460578) false).map Grid.toRows)
private def box27823_7_gram51_left : Option (Grid 12) := box27823_7_gram51_leftRows.map Grid.ofRows
private theorem box27823_7_gram51_left_eq : splitChild? row27823Orientation.signs box27823_7_gram51_run0 0 0 3 11 (-70150928460578) false = box27823_7_gram51_left := by decide +kernel

private def box27823_7_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_7_gram51_run0 0 0 3 11 (-70150928460578) true).map Grid.toRows)
private def box27823_7_gram51_right : Option (Grid 12) := box27823_7_gram51_rightRows.map Grid.ofRows
private theorem box27823_7_gram51_right_eq : splitChild? row27823Orientation.signs box27823_7_gram51_run0 0 0 3 11 (-70150928460578) true = box27823_7_gram51_right := by decide +kernel

private def box27823_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram51_left.bind (run row27823Orientation.signs 32 0xa094a9b3908380a2a362a0628091ba81a2b0a8409140b210321021a782a660b4b0a4a2b382b3a3726372a062a2b02130b210321021a760b4a094a2b39083a0628091a981a281827140313250215073b864a8a3b460b4a18498b382b391b380b3b4938493b25353b143b150b1b031))).map Grid.toRows)
private def box27823_7_gram52_run0 : Option (Grid 12) := box27823_7_gram52_run0Rows.map Grid.ofRows
private theorem box27823_7_gram52_run0_eq : (box27823_7_gram51_left.bind (run row27823Orientation.signs 32 0xa094a9b3908380a2a362a0628091ba81a2b0a8409140b210321021a782a660b4b0a4a2b382b3a3726372a062a2b02130b210321021a760b4a094a2b39083a0628091a981a281827140313250215073b864a8a3b460b4a18498b382b391b380b3b4938493b25353b143b150b1b031)) = box27823_7_gram52_run0 := by decide +kernel

private def box27823_7_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram52_run0.bind (run row27823Orientation.signs 23 0xa094a9b3908380a2a362a0628091ba81a2b0a8409140b210321021a782a660b4b0a4a2b382b3a3726372a062a2b0))).map Grid.toRows)
private def box27823_7_gram52_run32 : Option (Grid 12) := box27823_7_gram52_run32Rows.map Grid.ofRows
private theorem box27823_7_gram52_run32_eq : (box27823_7_gram52_run0.bind (run row27823Orientation.signs 23 0xa094a9b3908380a2a362a0628091ba81a2b0a8409140b210321021a782a660b4b0a4a2b382b3a3726372a062a2b0)) = box27823_7_gram52_run32 := by decide +kernel

private theorem box27823_7_gram52_run : box27823_7_gram51_left.bind (run row27823Orientation.signs 55 0xa094a9b3908380a2a362a0628091ba81a2b0a8409140b210321021a782a660b4b0a4a2b382b3a3726372a062a2b02130b210321021a760b4a094a2b39083a0628091a981a281827140313250215073b864a8a3b460b4a18498b382b391b380b3b4938493b25353b143b150b1b031) = box27823_7_gram52_run32 :=
  run_from_eq row27823Orientation.signs 32 23 0xa094a9b3908380a2a362a0628091ba81a2b0a8409140b210321021a782a660b4b0a4a2b382b3a3726372a062a2b02130b210321021a760b4a094a2b39083a0628091a981a281827140313250215073b864a8a3b460b4a18498b382b391b380b3b4938493b25353b143b150b1b031 box27823_7_gram52_run0_eq (box27823_7_gram52_run32_eq)

def box27823_7_gram52 : Tree 12 := .close 55 0xa094a9b3908380a2a362a0628091ba81a2b0a8409140b210321021a782a660b4b0a4a2b382b3a3726372a062a2b02130b210321021a760b4a094a2b39083a0628091a981a281827140313250215073b864a8a3b460b4a18498b382b391b380b3b4938493b25353b143b150b1b031
private theorem box27823_7_gram52_checked : box27823_7_gram52.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram51_left = true :=
  Tree.checkToFrom_close_eq box27823_7_gram52_run (by decide +kernel)

private def box27823_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram51_right.bind (run row27823Orientation.signs 30 0x60b260a2a2812180a8408230b210321021a782a6a094a18481b3849381939083a06243918091a981a28121b0608498b382b391b380b3b25353b1b031))).map Grid.toRows)
private def box27823_7_gram53_run0 : Option (Grid 12) := box27823_7_gram53_run0Rows.map Grid.ofRows
private theorem box27823_7_gram53_run0_eq : (box27823_7_gram51_right.bind (run row27823Orientation.signs 30 0x60b260a2a2812180a8408230b210321021a782a6a094a18481b3849381939083a06243918091a981a28121b0608498b382b391b380b3b25353b1b031)) = box27823_7_gram53_run0 := by decide +kernel

private theorem box27823_7_gram53_run : box27823_7_gram51_right.bind (run row27823Orientation.signs 30 0x60b260a2a2812180a8408230b210321021a782a6a094a18481b3849381939083a06243918091a981a28121b0608498b382b391b380b3b25353b1b031) = box27823_7_gram53_run0 :=
  box27823_7_gram53_run0_eq

def box27823_7_gram53 : Tree 12 := .close 30 0x60b260a2a2812180a8408230b210321021a782a6a094a18481b3849381939083a06243918091a981a28121b0608498b382b391b380b3b25353b1b031
private theorem box27823_7_gram53_checked : box27823_7_gram53.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram51_right = true :=
  Tree.checkToFrom_close_eq box27823_7_gram53_run (by decide +kernel)

def box27823_7_gram51 : Tree 12 := .split 8 0x325064a8a184849384b143b150b1b031 3 11 (-70150928460578) box27823_7_gram52 box27823_7_gram53
private theorem box27823_7_gram51_checked : box27823_7_gram51.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram50_left = true :=
  Tree.checkToFrom_split_eq box27823_7_gram51_run box27823_7_gram51_left_eq box27823_7_gram51_right_eq box27823_7_gram52_checked box27823_7_gram53_checked

private def box27823_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram50_right.bind (run row27823Orientation.signs 29 0x80b4b0a480a4a094a06260b18091ba81a981b481a281403182302130321061b861a821a771b581b4a18491b380b3849384b143b1b781b041b431))).map Grid.toRows)
private def box27823_7_gram54_run0 : Option (Grid 12) := box27823_7_gram54_run0Rows.map Grid.ofRows
private theorem box27823_7_gram54_run0_eq : (box27823_7_gram50_right.bind (run row27823Orientation.signs 29 0x80b4b0a480a4a094a06260b18091ba81a981b481a281403182302130321061b861a821a771b581b4a18491b380b3849384b143b1b781b041b431)) = box27823_7_gram54_run0 := by decide +kernel

private theorem box27823_7_gram54_run : box27823_7_gram50_right.bind (run row27823Orientation.signs 29 0x80b4b0a480a4a094a06260b18091ba81a981b481a281403182302130321061b861a821a771b581b4a18491b380b3849384b143b1b781b041b431) = box27823_7_gram54_run0 :=
  box27823_7_gram54_run0_eq

def box27823_7_gram54 : Tree 12 := .close 29 0x80b4b0a480a4a094a06260b18091ba81a981b481a281403182302130321061b861a821a771b581b4a18491b380b3849384b143b1b781b041b431
private theorem box27823_7_gram54_checked : box27823_7_gram54.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram50_right = true :=
  Tree.checkToFrom_close_eq box27823_7_gram54_run (by decide +kernel)

def box27823_7_gram50 : Tree 12 := .split 1 0x63b8 1 11 (120832284900594) box27823_7_gram51 box27823_7_gram54
private theorem box27823_7_gram50_checked : box27823_7_gram50.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram48_right = true :=
  Tree.checkToFrom_split_eq box27823_7_gram50_run box27823_7_gram50_left_eq box27823_7_gram50_right_eq box27823_7_gram51_checked box27823_7_gram54_checked

def box27823_7_gram48 : Tree 12 := .split 5 0x3210a281215050b1b031 3 11 (-79951793858137) box27823_7_gram49 box27823_7_gram50
private theorem box27823_7_gram48_checked : box27823_7_gram48.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram47_left = true :=
  Tree.checkToFrom_split_eq box27823_7_gram48_run box27823_7_gram48_left_eq box27823_7_gram48_right_eq box27823_7_gram49_checked box27823_7_gram50_checked

private def box27823_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram47_right.bind (run row27823Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box27823_7_gram55_run0 : Option (Grid 12) := box27823_7_gram55_run0Rows.map Grid.ofRows
private theorem box27823_7_gram55_run0_eq : (box27823_7_gram47_right.bind (run row27823Orientation.signs 1 0x43b1)) = box27823_7_gram55_run0 := by decide +kernel

private theorem box27823_7_gram55_run : box27823_7_gram47_right.bind (run row27823Orientation.signs 1 0x43b1) = box27823_7_gram55_run0 :=
  box27823_7_gram55_run0_eq

def box27823_7_gram55 : Tree 12 := .close 1 0x43b1
private theorem box27823_7_gram55_checked : box27823_7_gram55.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram47_right = true :=
  Tree.checkToFrom_close_eq box27823_7_gram55_run (by decide +kernel)

def box27823_7_gram47 : Tree 12 := .split 7 0xa394a981a041a18491b3849343b1 1 11 (136912359851934) box27823_7_gram48 box27823_7_gram55
private theorem box27823_7_gram47_checked : box27823_7_gram47.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram46_left = true :=
  Tree.checkToFrom_split_eq box27823_7_gram47_run box27823_7_gram47_left_eq box27823_7_gram47_right_eq box27823_7_gram48_checked box27823_7_gram55_checked

private def box27823_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_7_gram46_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_7_gram56_run0 : Option (Grid 12) := box27823_7_gram56_run0Rows.map Grid.ofRows
private theorem box27823_7_gram56_run0_eq : (box27823_7_gram46_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_7_gram56_run0 := by decide +kernel

private theorem box27823_7_gram56_run : box27823_7_gram46_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_7_gram56_run0 :=
  box27823_7_gram56_run0_eq

def box27823_7_gram56 : Tree 12 := .close 1 0x98b3
private theorem box27823_7_gram56_checked : box27823_7_gram56.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram46_right = true :=
  Tree.checkToFrom_close_eq box27823_7_gram56_run (by decide +kernel)

def box27823_7_gram46 : Tree 12 := .split 6 0xa1b871b584b1ba81b781b041 3 11 (-60350063063018) box27823_7_gram47 box27823_7_gram56
private theorem box27823_7_gram46_checked : box27823_7_gram46.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box27823_7_gram46_run box27823_7_gram46_left_eq box27823_7_gram46_right_eq box27823_7_gram47_checked box27823_7_gram56_checked

def box27823_7_gram20 : Tree 12 := .split 2 0x63b898b3 1 11 (104752209949254) box27823_7_gram21 box27823_7_gram46
theorem box27823_7_gram20_checked : box27823_7_gram20.checkToFrom row27823Orientation.signs (fun _ => false) box27823_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27823_7_gram20_run box27823_7_gram20_left_eq box27823_7_gram20_right_eq box27823_7_gram21_checked box27823_7_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
