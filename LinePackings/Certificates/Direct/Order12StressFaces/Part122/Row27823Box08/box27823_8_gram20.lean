module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27823Box08.Bounds

/-! # Gram checks for row 27823 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27823_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram0_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_8_gram20_run0 : Option (Grid 12) := box27823_8_gram20_run0Rows.map Grid.ofRows
private theorem box27823_8_gram20_run0_eq : (box27823_8_gram0_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_8_gram20_run0 := by decide +kernel

private theorem box27823_8_gram20_run : box27823_8_gram0_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_8_gram20_run0 :=
  box27823_8_gram20_run0_eq

private def box27823_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram20_run0 0 0 1 11 (104859493136864) false).map Grid.toRows)
private def box27823_8_gram20_left : Option (Grid 12) := box27823_8_gram20_leftRows.map Grid.ofRows
private theorem box27823_8_gram20_left_eq : splitChild? row27823Orientation.signs box27823_8_gram20_run0 0 0 1 11 (104859493136864) false = box27823_8_gram20_left := by decide +kernel

private def box27823_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram20_run0 0 0 1 11 (104859493136864) true).map Grid.toRows)
private def box27823_8_gram20_right : Option (Grid 12) := box27823_8_gram20_rightRows.map Grid.ofRows
private theorem box27823_8_gram20_right_eq : splitChild? row27823Orientation.signs box27823_8_gram20_run0 0 0 1 11 (104859493136864) true = box27823_8_gram20_right := by decide +kernel

private theorem box27823_8_gram21_run : box27823_8_gram20_left.bind (run row27823Orientation.signs 0 0x0) = box27823_8_gram20_left :=
  run_from_zero row27823Orientation.signs 0 box27823_8_gram20_left

private def box27823_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram20_left 0 0 3 11 (-60673682656509) false).map Grid.toRows)
private def box27823_8_gram21_left : Option (Grid 12) := box27823_8_gram21_leftRows.map Grid.ofRows
private theorem box27823_8_gram21_left_eq : splitChild? row27823Orientation.signs box27823_8_gram20_left 0 0 3 11 (-60673682656509) false = box27823_8_gram21_left := by decide +kernel

private def box27823_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram20_left 0 0 3 11 (-60673682656509) true).map Grid.toRows)
private def box27823_8_gram21_right : Option (Grid 12) := box27823_8_gram21_rightRows.map Grid.ofRows
private theorem box27823_8_gram21_right_eq : splitChild? row27823Orientation.signs box27823_8_gram20_left 0 0 3 11 (-60673682656509) true = box27823_8_gram21_right := by decide +kernel

private theorem box27823_8_gram22_run : box27823_8_gram21_left.bind (run row27823Orientation.signs 0 0x0) = box27823_8_gram21_left :=
  run_from_zero row27823Orientation.signs 0 box27823_8_gram21_left

private def box27823_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram21_left 0 0 1 11 (68860783523590) false).map Grid.toRows)
private def box27823_8_gram22_left : Option (Grid 12) := box27823_8_gram22_leftRows.map Grid.ofRows
private theorem box27823_8_gram22_left_eq : splitChild? row27823Orientation.signs box27823_8_gram21_left 0 0 1 11 (68860783523590) false = box27823_8_gram22_left := by decide +kernel

private def box27823_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram21_left 0 0 1 11 (68860783523590) true).map Grid.toRows)
private def box27823_8_gram22_right : Option (Grid 12) := box27823_8_gram22_rightRows.map Grid.ofRows
private theorem box27823_8_gram22_right_eq : splitChild? row27823Orientation.signs box27823_8_gram21_left 0 0 1 11 (68860783523590) true = box27823_8_gram22_right := by decide +kernel

private def box27823_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram22_left.bind (run row27823Orientation.signs 16 0x2130321032b1b2512130321032b1b251213032b1b2512130321032b1b25121b5))).map Grid.toRows)
private def box27823_8_gram23_run0 : Option (Grid 12) := box27823_8_gram23_run0Rows.map Grid.ofRows
private theorem box27823_8_gram23_run0_eq : (box27823_8_gram22_left.bind (run row27823Orientation.signs 16 0x2130321032b1b2512130321032b1b251213032b1b2512130321032b1b25121b5)) = box27823_8_gram23_run0 := by decide +kernel

private theorem box27823_8_gram23_run : box27823_8_gram22_left.bind (run row27823Orientation.signs 16 0x2130321032b1b2512130321032b1b251213032b1b2512130321032b1b25121b5) = box27823_8_gram23_run0 :=
  box27823_8_gram23_run0_eq

private def box27823_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram23_run0 0 0 3 11 (-79895006785718) false).map Grid.toRows)
private def box27823_8_gram23_left : Option (Grid 12) := box27823_8_gram23_leftRows.map Grid.ofRows
private theorem box27823_8_gram23_left_eq : splitChild? row27823Orientation.signs box27823_8_gram23_run0 0 0 3 11 (-79895006785718) false = box27823_8_gram23_left := by decide +kernel

private def box27823_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram23_run0 0 0 3 11 (-79895006785718) true).map Grid.toRows)
private def box27823_8_gram23_right : Option (Grid 12) := box27823_8_gram23_rightRows.map Grid.ofRows
private theorem box27823_8_gram23_right_eq : splitChild? row27823Orientation.signs box27823_8_gram23_run0 0 0 3 11 (-79895006785718) true = box27823_8_gram23_right := by decide +kernel

private def box27823_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram23_left.bind (run row27823Orientation.signs 2 0x98b35021))).map Grid.toRows)
private def box27823_8_gram24_run0 : Option (Grid 12) := box27823_8_gram24_run0Rows.map Grid.ofRows
private theorem box27823_8_gram24_run0_eq : (box27823_8_gram23_left.bind (run row27823Orientation.signs 2 0x98b35021)) = box27823_8_gram24_run0 := by decide +kernel

private theorem box27823_8_gram24_run : box27823_8_gram23_left.bind (run row27823Orientation.signs 2 0x98b35021) = box27823_8_gram24_run0 :=
  box27823_8_gram24_run0_eq

private def box27823_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram24_run0 0 0 1 11 (50861428716953) false).map Grid.toRows)
private def box27823_8_gram24_left : Option (Grid 12) := box27823_8_gram24_leftRows.map Grid.ofRows
private theorem box27823_8_gram24_left_eq : splitChild? row27823Orientation.signs box27823_8_gram24_run0 0 0 1 11 (50861428716953) false = box27823_8_gram24_left := by decide +kernel

private def box27823_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram24_run0 0 0 1 11 (50861428716953) true).map Grid.toRows)
private def box27823_8_gram24_right : Option (Grid 12) := box27823_8_gram24_rightRows.map Grid.ofRows
private theorem box27823_8_gram24_right_eq : splitChild? row27823Orientation.signs box27823_8_gram24_run0 0 0 1 11 (50861428716953) true = box27823_8_gram24_right := by decide +kernel

private def box27823_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram24_left.bind (run row27823Orientation.signs 3 0x10b3b051b031))).map Grid.toRows)
private def box27823_8_gram25_run0 : Option (Grid 12) := box27823_8_gram25_run0Rows.map Grid.ofRows
private theorem box27823_8_gram25_run0_eq : (box27823_8_gram24_left.bind (run row27823Orientation.signs 3 0x10b3b051b031)) = box27823_8_gram25_run0 := by decide +kernel

private theorem box27823_8_gram25_run : box27823_8_gram24_left.bind (run row27823Orientation.signs 3 0x10b3b051b031) = box27823_8_gram25_run0 :=
  box27823_8_gram25_run0_eq

def box27823_8_gram25 : Tree 12 := .close 3 0x10b3b051b031
private theorem box27823_8_gram25_checked : box27823_8_gram25.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box27823_8_gram25_run (by decide +kernel)

private def box27823_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram24_right.bind (run row27823Orientation.signs 32 0x63b965b396836053632063b965b396836053632063b996836053632063b995b39683605332b1b251b05163205310321063b996836053502121b0632063b99683605363205310321063b9965365b232b1b251b051502121b063205310321063b995b3968332b1b251b051502121b063205310321063b9b251b051502121b032b1b251b051b210605250b1b031))).map Grid.toRows)
private def box27823_8_gram26_run0 : Option (Grid 12) := box27823_8_gram26_run0Rows.map Grid.ofRows
private theorem box27823_8_gram26_run0_eq : (box27823_8_gram24_right.bind (run row27823Orientation.signs 32 0x63b965b396836053632063b965b396836053632063b996836053632063b995b39683605332b1b251b05163205310321063b996836053502121b0632063b99683605363205310321063b9965365b232b1b251b051502121b063205310321063b995b3968332b1b251b051502121b063205310321063b9b251b051502121b032b1b251b051b210605250b1b031)) = box27823_8_gram26_run0 := by decide +kernel

private def box27823_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram26_run0.bind (run row27823Orientation.signs 32 0x63b965b396836053632063b965b396836053632063b996836053632063b995b39683605332b1b251b05163205310321063b996836053502121b0632063b99683605363205310321063b99653))).map Grid.toRows)
private def box27823_8_gram26_run32 : Option (Grid 12) := box27823_8_gram26_run32Rows.map Grid.ofRows
private theorem box27823_8_gram26_run32_eq : (box27823_8_gram26_run0.bind (run row27823Orientation.signs 32 0x63b965b396836053632063b965b396836053632063b996836053632063b995b39683605332b1b251b05163205310321063b996836053502121b0632063b99683605363205310321063b99653)) = box27823_8_gram26_run32 := by decide +kernel

private def box27823_8_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram26_run32.bind (run row27823Orientation.signs 6 0x63b965b396836053632063b9))).map Grid.toRows)
private def box27823_8_gram26_run64 : Option (Grid 12) := box27823_8_gram26_run64Rows.map Grid.ofRows
private theorem box27823_8_gram26_run64_eq : (box27823_8_gram26_run32.bind (run row27823Orientation.signs 6 0x63b965b396836053632063b9)) = box27823_8_gram26_run64 := by decide +kernel

private theorem box27823_8_gram26_run : box27823_8_gram24_right.bind (run row27823Orientation.signs 70 0x63b965b396836053632063b965b396836053632063b996836053632063b995b39683605332b1b251b05163205310321063b996836053502121b0632063b99683605363205310321063b9965365b232b1b251b051502121b063205310321063b995b3968332b1b251b051502121b063205310321063b9b251b051502121b032b1b251b051b210605250b1b031) = box27823_8_gram26_run64 :=
  run_from_eq row27823Orientation.signs 32 38 0x63b965b396836053632063b965b396836053632063b996836053632063b995b39683605332b1b251b05163205310321063b996836053502121b0632063b99683605363205310321063b9965365b232b1b251b051502121b063205310321063b995b3968332b1b251b051502121b063205310321063b9b251b051502121b032b1b251b051b210605250b1b031 box27823_8_gram26_run0_eq (run_from_eq row27823Orientation.signs 32 6 0x63b965b396836053632063b965b396836053632063b996836053632063b995b39683605332b1b251b05163205310321063b996836053502121b0632063b99683605363205310321063b99653 box27823_8_gram26_run32_eq (box27823_8_gram26_run64_eq))

private def box27823_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram26_run64 0 0 3 11 (-89505668850322) false).map Grid.toRows)
private def box27823_8_gram26_left : Option (Grid 12) := box27823_8_gram26_leftRows.map Grid.ofRows
private theorem box27823_8_gram26_left_eq : splitChild? row27823Orientation.signs box27823_8_gram26_run64 0 0 3 11 (-89505668850322) false = box27823_8_gram26_left := by decide +kernel

private def box27823_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram26_run64 0 0 3 11 (-89505668850322) true).map Grid.toRows)
private def box27823_8_gram26_right : Option (Grid 12) := box27823_8_gram26_rightRows.map Grid.ofRows
private theorem box27823_8_gram26_right_eq : splitChild? row27823Orientation.signs box27823_8_gram26_run64 0 0 3 11 (-89505668850322) true = box27823_8_gram26_right := by decide +kernel

private def box27823_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram26_left.bind (run row27823Orientation.signs 24 0xa821213032b992b6a184849381939683a18282b14391a2819231632063b9a19498b391b381b39683605353b143b16320))).map Grid.toRows)
private def box27823_8_gram27_run0 : Option (Grid 12) := box27823_8_gram27_run0Rows.map Grid.ofRows
private theorem box27823_8_gram27_run0_eq : (box27823_8_gram26_left.bind (run row27823Orientation.signs 24 0xa821213032b992b6a184849381939683a18282b14391a2819231632063b9a19498b391b381b39683605353b143b16320)) = box27823_8_gram27_run0 := by decide +kernel

private theorem box27823_8_gram27_run : box27823_8_gram26_left.bind (run row27823Orientation.signs 24 0xa821213032b992b6a184849381939683a18282b14391a2819231632063b9a19498b391b381b39683605353b143b16320) = box27823_8_gram27_run0 :=
  box27823_8_gram27_run0_eq

def box27823_8_gram27 : Tree 12 := .close 24 0xa821213032b992b6a184849381939683a18282b14391a2819231632063b9a19498b391b381b39683605353b143b16320
private theorem box27823_8_gram27_checked : box27823_8_gram27.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box27823_8_gram27_run (by decide +kernel)

private def box27823_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram26_right.bind (run row27823Orientation.signs 19 0xb162613261b021306320b21063b961b39653605365b260b253b152b132b150b1b231b0316320))).map Grid.toRows)
private def box27823_8_gram28_run0 : Option (Grid 12) := box27823_8_gram28_run0Rows.map Grid.ofRows
private theorem box27823_8_gram28_run0_eq : (box27823_8_gram26_right.bind (run row27823Orientation.signs 19 0xb162613261b021306320b21063b961b39653605365b260b253b152b132b150b1b231b0316320)) = box27823_8_gram28_run0 := by decide +kernel

private theorem box27823_8_gram28_run : box27823_8_gram26_right.bind (run row27823Orientation.signs 19 0xb162613261b021306320b21063b961b39653605365b260b253b152b132b150b1b231b0316320) = box27823_8_gram28_run0 :=
  box27823_8_gram28_run0_eq

def box27823_8_gram28 : Tree 12 := .close 19 0xb162613261b021306320b21063b961b39653605365b260b253b152b132b150b1b231b0316320
private theorem box27823_8_gram28_checked : box27823_8_gram28.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box27823_8_gram28_run (by decide +kernel)

def box27823_8_gram26 : Tree 12 := .split 70 0x63b965b396836053632063b965b396836053632063b996836053632063b995b39683605332b1b251b05163205310321063b996836053502121b0632063b99683605363205310321063b9965365b232b1b251b051502121b063205310321063b995b3968332b1b251b051502121b063205310321063b9b251b051502121b032b1b251b051b210605250b1b031 3 11 (-89505668850322) box27823_8_gram27 box27823_8_gram28
private theorem box27823_8_gram26_checked : box27823_8_gram26.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box27823_8_gram26_run box27823_8_gram26_left_eq box27823_8_gram26_right_eq box27823_8_gram27_checked box27823_8_gram28_checked

def box27823_8_gram24 : Tree 12 := .split 2 0x98b35021 1 11 (50861428716953) box27823_8_gram25 box27823_8_gram26
private theorem box27823_8_gram24_checked : box27823_8_gram24.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram23_left = true :=
  Tree.checkToFrom_split_eq box27823_8_gram24_run box27823_8_gram24_left_eq box27823_8_gram24_right_eq box27823_8_gram25_checked box27823_8_gram26_checked

private def box27823_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram23_right.bind (run row27823Orientation.signs 23 0xb162613232b1b251632161b021306320321063b861b881b321b360b2b15232b1b251b051b231b031502121303210))).map Grid.toRows)
private def box27823_8_gram29_run0 : Option (Grid 12) := box27823_8_gram29_run0Rows.map Grid.ofRows
private theorem box27823_8_gram29_run0_eq : (box27823_8_gram23_right.bind (run row27823Orientation.signs 23 0xb162613232b1b251632161b021306320321063b861b881b321b360b2b15232b1b251b051b231b031502121303210)) = box27823_8_gram29_run0 := by decide +kernel

private theorem box27823_8_gram29_run : box27823_8_gram23_right.bind (run row27823Orientation.signs 23 0xb162613232b1b251632161b021306320321063b861b881b321b360b2b15232b1b251b051b231b031502121303210) = box27823_8_gram29_run0 :=
  box27823_8_gram29_run0_eq

def box27823_8_gram29 : Tree 12 := .close 23 0xb162613232b1b251632161b021306320321063b861b881b321b360b2b15232b1b251b051b231b031502121303210
private theorem box27823_8_gram29_checked : box27823_8_gram29.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box27823_8_gram29_run (by decide +kernel)

def box27823_8_gram23 : Tree 12 := .split 16 0x2130321032b1b2512130321032b1b251213032b1b2512130321032b1b25121b5 3 11 (-79895006785718) box27823_8_gram24 box27823_8_gram29
private theorem box27823_8_gram23_checked : box27823_8_gram23.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box27823_8_gram23_run box27823_8_gram23_left_eq box27823_8_gram23_right_eq box27823_8_gram24_checked box27823_8_gram29_checked

private def box27823_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram22_right.bind (run row27823Orientation.signs 1 0xb041))).map Grid.toRows)
private def box27823_8_gram30_run0 : Option (Grid 12) := box27823_8_gram30_run0Rows.map Grid.ofRows
private theorem box27823_8_gram30_run0_eq : (box27823_8_gram22_right.bind (run row27823Orientation.signs 1 0xb041)) = box27823_8_gram30_run0 := by decide +kernel

private theorem box27823_8_gram30_run : box27823_8_gram22_right.bind (run row27823Orientation.signs 1 0xb041) = box27823_8_gram30_run0 :=
  box27823_8_gram30_run0_eq

private def box27823_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram30_run0 0 0 3 11 (-79895006785718) false).map Grid.toRows)
private def box27823_8_gram30_left : Option (Grid 12) := box27823_8_gram30_leftRows.map Grid.ofRows
private theorem box27823_8_gram30_left_eq : splitChild? row27823Orientation.signs box27823_8_gram30_run0 0 0 3 11 (-79895006785718) false = box27823_8_gram30_left := by decide +kernel

private def box27823_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram30_run0 0 0 3 11 (-79895006785718) true).map Grid.toRows)
private def box27823_8_gram30_right : Option (Grid 12) := box27823_8_gram30_rightRows.map Grid.ofRows
private theorem box27823_8_gram30_right_eq : splitChild? row27823Orientation.signs box27823_8_gram30_run0 0 0 3 11 (-79895006785718) true = box27823_8_gram30_right := by decide +kernel

private def box27823_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram30_left.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_8_gram31_run0 : Option (Grid 12) := box27823_8_gram31_run0Rows.map Grid.ofRows
private theorem box27823_8_gram31_run0_eq : (box27823_8_gram30_left.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_8_gram31_run0 := by decide +kernel

private theorem box27823_8_gram31_run : box27823_8_gram30_left.bind (run row27823Orientation.signs 1 0x98b3) = box27823_8_gram31_run0 :=
  box27823_8_gram31_run0_eq

private def box27823_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram31_run0 0 0 1 11 (86860138330227) false).map Grid.toRows)
private def box27823_8_gram31_left : Option (Grid 12) := box27823_8_gram31_leftRows.map Grid.ofRows
private theorem box27823_8_gram31_left_eq : splitChild? row27823Orientation.signs box27823_8_gram31_run0 0 0 1 11 (86860138330227) false = box27823_8_gram31_left := by decide +kernel

private def box27823_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram31_run0 0 0 1 11 (86860138330227) true).map Grid.toRows)
private def box27823_8_gram31_right : Option (Grid 12) := box27823_8_gram31_rightRows.map Grid.ofRows
private theorem box27823_8_gram31_right_eq : splitChild? row27823Orientation.signs box27823_8_gram31_run0 0 0 1 11 (86860138330227) true = box27823_8_gram31_right := by decide +kernel

private def box27823_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram31_left.bind (run row27823Orientation.signs 2 0x91b881b3))).map Grid.toRows)
private def box27823_8_gram32_run0 : Option (Grid 12) := box27823_8_gram32_run0Rows.map Grid.ofRows
private theorem box27823_8_gram32_run0_eq : (box27823_8_gram31_left.bind (run row27823Orientation.signs 2 0x91b881b3)) = box27823_8_gram32_run0 := by decide +kernel

private theorem box27823_8_gram32_run : box27823_8_gram31_left.bind (run row27823Orientation.signs 2 0x91b881b3) = box27823_8_gram32_run0 :=
  box27823_8_gram32_run0_eq

private def box27823_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram32_run0 0 0 3 11 (-89505668850322) false).map Grid.toRows)
private def box27823_8_gram32_left : Option (Grid 12) := box27823_8_gram32_leftRows.map Grid.ofRows
private theorem box27823_8_gram32_left_eq : splitChild? row27823Orientation.signs box27823_8_gram32_run0 0 0 3 11 (-89505668850322) false = box27823_8_gram32_left := by decide +kernel

private def box27823_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram32_run0 0 0 3 11 (-89505668850322) true).map Grid.toRows)
private def box27823_8_gram32_right : Option (Grid 12) := box27823_8_gram32_rightRows.map Grid.ofRows
private theorem box27823_8_gram32_right_eq : splitChild? row27823Orientation.signs box27823_8_gram32_run0 0 0 3 11 (-89505668850322) true = box27823_8_gram32_right := by decide +kernel

private def box27823_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram32_left.bind (run row27823Orientation.signs 19 0xa094a06260b1a981a28161a8a184849381934391903121b061b898b391b3b25353b143b1b031))).map Grid.toRows)
private def box27823_8_gram33_run0 : Option (Grid 12) := box27823_8_gram33_run0Rows.map Grid.ofRows
private theorem box27823_8_gram33_run0_eq : (box27823_8_gram32_left.bind (run row27823Orientation.signs 19 0xa094a06260b1a981a28161a8a184849381934391903121b061b898b391b3b25353b143b1b031)) = box27823_8_gram33_run0 := by decide +kernel

private theorem box27823_8_gram33_run : box27823_8_gram32_left.bind (run row27823Orientation.signs 19 0xa094a06260b1a981a28161a8a184849381934391903121b061b898b391b3b25353b143b1b031) = box27823_8_gram33_run0 :=
  box27823_8_gram33_run0_eq

def box27823_8_gram33 : Tree 12 := .close 19 0xa094a06260b1a981a28161a8a184849381934391903121b061b898b391b3b25353b143b1b031
private theorem box27823_8_gram33_checked : box27823_8_gram33.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box27823_8_gram33_run (by decide +kernel)

private def box27823_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram32_right.bind (run row27823Orientation.signs 26 0xa094a062a981a281608161b021b061a8a18461b3b251403121b063b9a194849381934391a981b251903198b391b381b380b3b031))).map Grid.toRows)
private def box27823_8_gram34_run0 : Option (Grid 12) := box27823_8_gram34_run0Rows.map Grid.ofRows
private theorem box27823_8_gram34_run0_eq : (box27823_8_gram32_right.bind (run row27823Orientation.signs 26 0xa094a062a981a281608161b021b061a8a18461b3b251403121b063b9a194849381934391a981b251903198b391b381b380b3b031)) = box27823_8_gram34_run0 := by decide +kernel

private theorem box27823_8_gram34_run : box27823_8_gram32_right.bind (run row27823Orientation.signs 26 0xa094a062a981a281608161b021b061a8a18461b3b251403121b063b9a194849381934391a981b251903198b391b381b380b3b031) = box27823_8_gram34_run0 :=
  box27823_8_gram34_run0_eq

def box27823_8_gram34 : Tree 12 := .close 26 0xa094a062a981a281608161b021b061a8a18461b3b251403121b063b9a194849381934391a981b251903198b391b381b380b3b031
private theorem box27823_8_gram34_checked : box27823_8_gram34.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box27823_8_gram34_run (by decide +kernel)

def box27823_8_gram32 : Tree 12 := .split 2 0x91b881b3 3 11 (-89505668850322) box27823_8_gram33 box27823_8_gram34
private theorem box27823_8_gram32_checked : box27823_8_gram32.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram31_left = true :=
  Tree.checkToFrom_split_eq box27823_8_gram32_run box27823_8_gram32_left_eq box27823_8_gram32_right_eq box27823_8_gram33_checked box27823_8_gram34_checked

private def box27823_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram31_right.bind (run row27823Orientation.signs 8 0x32104031a1b861b884b143b1ba81b041))).map Grid.toRows)
private def box27823_8_gram35_run0 : Option (Grid 12) := box27823_8_gram35_run0Rows.map Grid.ofRows
private theorem box27823_8_gram35_run0_eq : (box27823_8_gram31_right.bind (run row27823Orientation.signs 8 0x32104031a1b861b884b143b1ba81b041)) = box27823_8_gram35_run0 := by decide +kernel

private theorem box27823_8_gram35_run : box27823_8_gram31_right.bind (run row27823Orientation.signs 8 0x32104031a1b861b884b143b1ba81b041) = box27823_8_gram35_run0 :=
  box27823_8_gram35_run0_eq

private def box27823_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram35_run0 0 0 3 11 (-89505668850322) false).map Grid.toRows)
private def box27823_8_gram35_left : Option (Grid 12) := box27823_8_gram35_leftRows.map Grid.ofRows
private theorem box27823_8_gram35_left_eq : splitChild? row27823Orientation.signs box27823_8_gram35_run0 0 0 3 11 (-89505668850322) false = box27823_8_gram35_left := by decide +kernel

private def box27823_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram35_run0 0 0 3 11 (-89505668850322) true).map Grid.toRows)
private def box27823_8_gram35_right : Option (Grid 12) := box27823_8_gram35_rightRows.map Grid.ofRows
private theorem box27823_8_gram35_right_eq : splitChild? row27823Orientation.signs box27823_8_gram35_run0 0 0 3 11 (-89505668850322) true = box27823_8_gram35_right := by decide +kernel

private def box27823_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram35_left.bind (run row27823Orientation.signs 32 0x9140913090a4a9b3a062a2b0a310a062a2b0a094908380a4a0628091b253a2535341914060b4a394a094a5b154b1a981a041549064a8a1848493908380914031325098b391b380b3b49343b150b1b031))).map Grid.toRows)
private def box27823_8_gram36_run0 : Option (Grid 12) := box27823_8_gram36_run0Rows.map Grid.ofRows
private theorem box27823_8_gram36_run0_eq : (box27823_8_gram35_left.bind (run row27823Orientation.signs 32 0x9140913090a4a9b3a062a2b0a310a062a2b0a094908380a4a0628091b253a2535341914060b4a394a094a5b154b1a981a041549064a8a1848493908380914031325098b391b380b3b49343b150b1b031)) = box27823_8_gram36_run0 := by decide +kernel

private def box27823_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram36_run0.bind (run row27823Orientation.signs 8 0x9140913090a4a9b3a062a2b0a310a062))).map Grid.toRows)
private def box27823_8_gram36_run32 : Option (Grid 12) := box27823_8_gram36_run32Rows.map Grid.ofRows
private theorem box27823_8_gram36_run32_eq : (box27823_8_gram36_run0.bind (run row27823Orientation.signs 8 0x9140913090a4a9b3a062a2b0a310a062)) = box27823_8_gram36_run32 := by decide +kernel

private theorem box27823_8_gram36_run : box27823_8_gram35_left.bind (run row27823Orientation.signs 40 0x9140913090a4a9b3a062a2b0a310a062a2b0a094908380a4a0628091b253a2535341914060b4a394a094a5b154b1a981a041549064a8a1848493908380914031325098b391b380b3b49343b150b1b031) = box27823_8_gram36_run32 :=
  run_from_eq row27823Orientation.signs 32 8 0x9140913090a4a9b3a062a2b0a310a062a2b0a094908380a4a0628091b253a2535341914060b4a394a094a5b154b1a981a041549064a8a1848493908380914031325098b391b380b3b49343b150b1b031 box27823_8_gram36_run0_eq (box27823_8_gram36_run32_eq)

def box27823_8_gram36 : Tree 12 := .close 40 0x9140913090a4a9b3a062a2b0a310a062a2b0a094908380a4a0628091b253a2535341914060b4a394a094a5b154b1a981a041549064a8a1848493908380914031325098b391b380b3b49343b150b1b031
private theorem box27823_8_gram36_checked : box27823_8_gram36.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram35_left = true :=
  Tree.checkToFrom_close_eq box27823_8_gram36_run (by decide +kernel)

private def box27823_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram35_right.bind (run row27823Orientation.signs 32 0xa094a9849083a06280a184a0a84060a8a062a2b060a8a094a06260b18091a981a28161a8a18484939053ba8121b098b395b391b381b380b3b25353b150b1b031))).map Grid.toRows)
private def box27823_8_gram37_run0 : Option (Grid 12) := box27823_8_gram37_run0Rows.map Grid.ofRows
private theorem box27823_8_gram37_run0_eq : (box27823_8_gram35_right.bind (run row27823Orientation.signs 32 0xa094a9849083a06280a184a0a84060a8a062a2b060a8a094a06260b18091a981a28161a8a18484939053ba8121b098b395b391b381b380b3b25353b150b1b031)) = box27823_8_gram37_run0 := by decide +kernel

private theorem box27823_8_gram37_run : box27823_8_gram35_right.bind (run row27823Orientation.signs 32 0xa094a9849083a06280a184a0a84060a8a062a2b060a8a094a06260b18091a981a28161a8a18484939053ba8121b098b395b391b381b380b3b25353b150b1b031) = box27823_8_gram37_run0 :=
  box27823_8_gram37_run0_eq

def box27823_8_gram37 : Tree 12 := .close 32 0xa094a9849083a06280a184a0a84060a8a062a2b060a8a094a06260b18091a981a28161a8a18484939053ba8121b098b395b391b381b380b3b25353b150b1b031
private theorem box27823_8_gram37_checked : box27823_8_gram37.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box27823_8_gram37_run (by decide +kernel)

def box27823_8_gram35 : Tree 12 := .split 8 0x32104031a1b861b884b143b1ba81b041 3 11 (-89505668850322) box27823_8_gram36 box27823_8_gram37
private theorem box27823_8_gram35_checked : box27823_8_gram35.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram31_right = true :=
  Tree.checkToFrom_split_eq box27823_8_gram35_run box27823_8_gram35_left_eq box27823_8_gram35_right_eq box27823_8_gram36_checked box27823_8_gram37_checked

def box27823_8_gram31 : Tree 12 := .split 1 0x98b3 1 11 (86860138330227) box27823_8_gram32 box27823_8_gram35
private theorem box27823_8_gram31_checked : box27823_8_gram31.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram30_left = true :=
  Tree.checkToFrom_split_eq box27823_8_gram31_run box27823_8_gram31_left_eq box27823_8_gram31_right_eq box27823_8_gram32_checked box27823_8_gram35_checked

private def box27823_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram30_right.bind (run row27823Orientation.signs 1 0x8593))).map Grid.toRows)
private def box27823_8_gram38_run0 : Option (Grid 12) := box27823_8_gram38_run0Rows.map Grid.ofRows
private theorem box27823_8_gram38_run0_eq : (box27823_8_gram30_right.bind (run row27823Orientation.signs 1 0x8593)) = box27823_8_gram38_run0 := by decide +kernel

private theorem box27823_8_gram38_run : box27823_8_gram30_right.bind (run row27823Orientation.signs 1 0x8593) = box27823_8_gram38_run0 :=
  box27823_8_gram38_run0_eq

private def box27823_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram38_run0 0 0 1 11 (86860138330227) false).map Grid.toRows)
private def box27823_8_gram38_left : Option (Grid 12) := box27823_8_gram38_leftRows.map Grid.ofRows
private theorem box27823_8_gram38_left_eq : splitChild? row27823Orientation.signs box27823_8_gram38_run0 0 0 1 11 (86860138330227) false = box27823_8_gram38_left := by decide +kernel

private def box27823_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram38_run0 0 0 1 11 (86860138330227) true).map Grid.toRows)
private def box27823_8_gram38_right : Option (Grid 12) := box27823_8_gram38_rightRows.map Grid.ofRows
private theorem box27823_8_gram38_right_eq : splitChild? row27823Orientation.signs box27823_8_gram38_run0 0 0 1 11 (86860138330227) true = box27823_8_gram38_right := by decide +kernel

private def box27823_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram38_left.bind (run row27823Orientation.signs 12 0xb251502161b021b0321061b8b25121b0b21081b3b251b031))).map Grid.toRows)
private def box27823_8_gram39_run0 : Option (Grid 12) := box27823_8_gram39_run0Rows.map Grid.ofRows
private theorem box27823_8_gram39_run0_eq : (box27823_8_gram38_left.bind (run row27823Orientation.signs 12 0xb251502161b021b0321061b8b25121b0b21081b3b251b031)) = box27823_8_gram39_run0 := by decide +kernel

private theorem box27823_8_gram39_run : box27823_8_gram38_left.bind (run row27823Orientation.signs 12 0xb251502161b021b0321061b8b25121b0b21081b3b251b031) = box27823_8_gram39_run0 :=
  box27823_8_gram39_run0_eq

private def box27823_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram39_run0 0 0 3 11 (-70284344721114) false).map Grid.toRows)
private def box27823_8_gram39_left : Option (Grid 12) := box27823_8_gram39_leftRows.map Grid.ofRows
private theorem box27823_8_gram39_left_eq : splitChild? row27823Orientation.signs box27823_8_gram39_run0 0 0 3 11 (-70284344721114) false = box27823_8_gram39_left := by decide +kernel

private def box27823_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram39_run0 0 0 3 11 (-70284344721114) true).map Grid.toRows)
private def box27823_8_gram39_right : Option (Grid 12) := box27823_8_gram39_rightRows.map Grid.ofRows
private theorem box27823_8_gram39_right_eq : splitChild? row27823Orientation.signs box27823_8_gram39_run0 0 0 3 11 (-70284344721114) true = box27823_8_gram39_right := by decide +kernel

private def box27823_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram39_left.bind (run row27823Orientation.signs 32 0xb4a2ba62a281b26182614231ba21a82161b021b061a842a6a18482b3b4816481a281b25184903210403132b160b1439180914251903161b021b05490a19498b391b381b380b3b031))).map Grid.toRows)
private def box27823_8_gram40_run0 : Option (Grid 12) := box27823_8_gram40_run0Rows.map Grid.ofRows
private theorem box27823_8_gram40_run0_eq : (box27823_8_gram39_left.bind (run row27823Orientation.signs 32 0xb4a2ba62a281b26182614231ba21a82161b021b061a842a6a18482b3b4816481a281b25184903210403132b160b1439180914251903161b021b05490a19498b391b381b380b3b031)) = box27823_8_gram40_run0 := by decide +kernel

private def box27823_8_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram40_run0.bind (run row27823Orientation.signs 4 0xb4a2ba62a281b261))).map Grid.toRows)
private def box27823_8_gram40_run32 : Option (Grid 12) := box27823_8_gram40_run32Rows.map Grid.ofRows
private theorem box27823_8_gram40_run32_eq : (box27823_8_gram40_run0.bind (run row27823Orientation.signs 4 0xb4a2ba62a281b261)) = box27823_8_gram40_run32 := by decide +kernel

private theorem box27823_8_gram40_run : box27823_8_gram39_left.bind (run row27823Orientation.signs 36 0xb4a2ba62a281b26182614231ba21a82161b021b061a842a6a18482b3b4816481a281b25184903210403132b160b1439180914251903161b021b05490a19498b391b381b380b3b031) = box27823_8_gram40_run32 :=
  run_from_eq row27823Orientation.signs 32 4 0xb4a2ba62a281b26182614231ba21a82161b021b061a842a6a18482b3b4816481a281b25184903210403132b160b1439180914251903161b021b05490a19498b391b381b380b3b031 box27823_8_gram40_run0_eq (box27823_8_gram40_run32_eq)

def box27823_8_gram40 : Tree 12 := .close 36 0xb4a2ba62a281b26182614231ba21a82161b021b061a842a6a18482b3b4816481a281b25184903210403132b160b1439180914251903161b021b05490a19498b391b381b380b3b031
private theorem box27823_8_gram40_checked : box27823_8_gram40.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram39_left = true :=
  Tree.checkToFrom_close_eq box27823_8_gram40_run (by decide +kernel)

private def box27823_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram39_right.bind (run row27823Orientation.signs 25 0x321021a832b6a18482b332b1a281b26161b021b084906320b21063b861b898b382b381b380b3905353b132b160b150b1b031))).map Grid.toRows)
private def box27823_8_gram41_run0 : Option (Grid 12) := box27823_8_gram41_run0Rows.map Grid.ofRows
private theorem box27823_8_gram41_run0_eq : (box27823_8_gram39_right.bind (run row27823Orientation.signs 25 0x321021a832b6a18482b332b1a281b26161b021b084906320b21063b861b898b382b381b380b3905353b132b160b150b1b031)) = box27823_8_gram41_run0 := by decide +kernel

private theorem box27823_8_gram41_run : box27823_8_gram39_right.bind (run row27823Orientation.signs 25 0x321021a832b6a18482b332b1a281b26161b021b084906320b21063b861b898b382b381b380b3905353b132b160b150b1b031) = box27823_8_gram41_run0 :=
  box27823_8_gram41_run0_eq

def box27823_8_gram41 : Tree 12 := .close 25 0x321021a832b6a18482b332b1a281b26161b021b084906320b21063b861b898b382b381b380b3905353b132b160b150b1b031
private theorem box27823_8_gram41_checked : box27823_8_gram41.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram39_right = true :=
  Tree.checkToFrom_close_eq box27823_8_gram41_run (by decide +kernel)

def box27823_8_gram39 : Tree 12 := .split 12 0xb251502161b021b0321061b8b25121b0b21081b3b251b031 3 11 (-70284344721114) box27823_8_gram40 box27823_8_gram41
private theorem box27823_8_gram39_checked : box27823_8_gram39.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram38_left = true :=
  Tree.checkToFrom_split_eq box27823_8_gram39_run box27823_8_gram39_left_eq box27823_8_gram39_right_eq box27823_8_gram40_checked box27823_8_gram41_checked

private def box27823_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram38_right.bind (run row27823Orientation.signs 5 0x321021b0a1b8b253b031))).map Grid.toRows)
private def box27823_8_gram42_run0 : Option (Grid 12) := box27823_8_gram42_run0Rows.map Grid.ofRows
private theorem box27823_8_gram42_run0_eq : (box27823_8_gram38_right.bind (run row27823Orientation.signs 5 0x321021b0a1b8b253b031)) = box27823_8_gram42_run0 := by decide +kernel

private theorem box27823_8_gram42_run : box27823_8_gram38_right.bind (run row27823Orientation.signs 5 0x321021b0a1b8b253b031) = box27823_8_gram42_run0 :=
  box27823_8_gram42_run0_eq

private def box27823_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram42_run0 0 0 3 11 (-70284344721114) false).map Grid.toRows)
private def box27823_8_gram42_left : Option (Grid 12) := box27823_8_gram42_leftRows.map Grid.ofRows
private theorem box27823_8_gram42_left_eq : splitChild? row27823Orientation.signs box27823_8_gram42_run0 0 0 3 11 (-70284344721114) false = box27823_8_gram42_left := by decide +kernel

private def box27823_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram42_run0 0 0 3 11 (-70284344721114) true).map Grid.toRows)
private def box27823_8_gram42_right : Option (Grid 12) := box27823_8_gram42_rightRows.map Grid.ofRows
private theorem box27823_8_gram42_right_eq : splitChild? row27823Orientation.signs box27823_8_gram42_run0 0 0 3 11 (-70284344721114) true = box27823_8_gram42_right := by decide +kernel

private def box27823_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram42_left.bind (run row27823Orientation.signs 5 0xa98161b898b391b381b3))).map Grid.toRows)
private def box27823_8_gram43_run0 : Option (Grid 12) := box27823_8_gram43_run0Rows.map Grid.ofRows
private theorem box27823_8_gram43_run0_eq : (box27823_8_gram42_left.bind (run row27823Orientation.signs 5 0xa98161b898b391b381b3)) = box27823_8_gram43_run0 := by decide +kernel

private theorem box27823_8_gram43_run : box27823_8_gram42_left.bind (run row27823Orientation.signs 5 0xa98161b898b391b381b3) = box27823_8_gram43_run0 :=
  box27823_8_gram43_run0_eq

private def box27823_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram43_run0 0 0 1 11 (95859815733545) false).map Grid.toRows)
private def box27823_8_gram43_left : Option (Grid 12) := box27823_8_gram43_leftRows.map Grid.ofRows
private theorem box27823_8_gram43_left_eq : splitChild? row27823Orientation.signs box27823_8_gram43_run0 0 0 1 11 (95859815733545) false = box27823_8_gram43_left := by decide +kernel

private def box27823_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram43_run0 0 0 1 11 (95859815733545) true).map Grid.toRows)
private def box27823_8_gram43_right : Option (Grid 12) := box27823_8_gram43_rightRows.map Grid.ofRows
private theorem box27823_8_gram43_right_eq : splitChild? row27823Orientation.signs box27823_8_gram43_run0 0 0 1 11 (95859815733545) true = box27823_8_gram43_right := by decide +kernel

private def box27823_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram43_left.bind (run row27823Orientation.signs 29 0xa82121b08230321021a771b5a1848493a18282b14391b781a281b261826161b021b0b21071b5b785a19485b391b381b3b25353b182b180b1b031))).map Grid.toRows)
private def box27823_8_gram44_run0 : Option (Grid 12) := box27823_8_gram44_run0Rows.map Grid.ofRows
private theorem box27823_8_gram44_run0_eq : (box27823_8_gram43_left.bind (run row27823Orientation.signs 29 0xa82121b08230321021a771b5a1848493a18282b14391b781a281b261826161b021b0b21071b5b785a19485b391b381b3b25353b182b180b1b031)) = box27823_8_gram44_run0 := by decide +kernel

private theorem box27823_8_gram44_run : box27823_8_gram43_left.bind (run row27823Orientation.signs 29 0xa82121b08230321021a771b5a1848493a18282b14391b781a281b261826161b021b0b21071b5b785a19485b391b381b3b25353b182b180b1b031) = box27823_8_gram44_run0 :=
  box27823_8_gram44_run0_eq

def box27823_8_gram44 : Tree 12 := .close 29 0xa82121b08230321021a771b5a1848493a18282b14391b781a281b261826161b021b0b21071b5b785a19485b391b381b3b25353b182b180b1b031
private theorem box27823_8_gram44_checked : box27823_8_gram44.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram43_left = true :=
  Tree.checkToFrom_close_eq box27823_8_gram44_run (by decide +kernel)

private def box27823_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram43_right.bind (run row27823Orientation.signs 25 0x90a49053a06260b1a981a2818271826161b021b061a871b5b785a18485b391b381b38493b25353b143b182b150b1b781b031))).map Grid.toRows)
private def box27823_8_gram45_run0 : Option (Grid 12) := box27823_8_gram45_run0Rows.map Grid.ofRows
private theorem box27823_8_gram45_run0_eq : (box27823_8_gram43_right.bind (run row27823Orientation.signs 25 0x90a49053a06260b1a981a2818271826161b021b061a871b5b785a18485b391b381b38493b25353b143b182b150b1b781b031)) = box27823_8_gram45_run0 := by decide +kernel

private theorem box27823_8_gram45_run : box27823_8_gram43_right.bind (run row27823Orientation.signs 25 0x90a49053a06260b1a981a2818271826161b021b061a871b5b785a18485b391b381b38493b25353b143b182b150b1b781b031) = box27823_8_gram45_run0 :=
  box27823_8_gram45_run0_eq

def box27823_8_gram45 : Tree 12 := .close 25 0x90a49053a06260b1a981a2818271826161b021b061a871b5b785a18485b391b381b38493b25353b143b182b150b1b781b031
private theorem box27823_8_gram45_checked : box27823_8_gram45.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram43_right = true :=
  Tree.checkToFrom_close_eq box27823_8_gram45_run (by decide +kernel)

def box27823_8_gram43 : Tree 12 := .split 5 0xa98161b898b391b381b3 1 11 (95859815733545) box27823_8_gram44 box27823_8_gram45
private theorem box27823_8_gram43_checked : box27823_8_gram43.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram42_left = true :=
  Tree.checkToFrom_split_eq box27823_8_gram43_run box27823_8_gram43_left_eq box27823_8_gram43_right_eq box27823_8_gram44_checked box27823_8_gram45_checked

private def box27823_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram42_right.bind (run row27823Orientation.signs 31 0x80a4a094a06260b1a981a2818261403161b021b0849061a8a18482b3819360b1849143918091b261903161b021b08490b21061b898b391b381b380b3b031))).map Grid.toRows)
private def box27823_8_gram46_run0 : Option (Grid 12) := box27823_8_gram46_run0Rows.map Grid.ofRows
private theorem box27823_8_gram46_run0_eq : (box27823_8_gram42_right.bind (run row27823Orientation.signs 31 0x80a4a094a06260b1a981a2818261403161b021b0849061a8a18482b3819360b1849143918091b261903161b021b08490b21061b898b391b381b380b3b031)) = box27823_8_gram46_run0 := by decide +kernel

private theorem box27823_8_gram46_run : box27823_8_gram42_right.bind (run row27823Orientation.signs 31 0x80a4a094a06260b1a981a2818261403161b021b0849061a8a18482b3819360b1849143918091b261903161b021b08490b21061b898b391b381b380b3b031) = box27823_8_gram46_run0 :=
  box27823_8_gram46_run0_eq

def box27823_8_gram46 : Tree 12 := .close 31 0x80a4a094a06260b1a981a2818261403161b021b0849061a8a18482b3819360b1849143918091b261903161b021b08490b21061b898b391b381b380b3b031
private theorem box27823_8_gram46_checked : box27823_8_gram46.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram42_right = true :=
  Tree.checkToFrom_close_eq box27823_8_gram46_run (by decide +kernel)

def box27823_8_gram42 : Tree 12 := .split 5 0x321021b0a1b8b253b031 3 11 (-70284344721114) box27823_8_gram43 box27823_8_gram46
private theorem box27823_8_gram42_checked : box27823_8_gram42.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram38_right = true :=
  Tree.checkToFrom_split_eq box27823_8_gram42_run box27823_8_gram42_left_eq box27823_8_gram42_right_eq box27823_8_gram43_checked box27823_8_gram46_checked

def box27823_8_gram38 : Tree 12 := .split 1 0x8593 1 11 (86860138330227) box27823_8_gram39 box27823_8_gram42
private theorem box27823_8_gram38_checked : box27823_8_gram38.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram30_right = true :=
  Tree.checkToFrom_split_eq box27823_8_gram38_run box27823_8_gram38_left_eq box27823_8_gram38_right_eq box27823_8_gram39_checked box27823_8_gram42_checked

def box27823_8_gram30 : Tree 12 := .split 1 0xb041 3 11 (-79895006785718) box27823_8_gram31 box27823_8_gram38
private theorem box27823_8_gram30_checked : box27823_8_gram30.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box27823_8_gram30_run box27823_8_gram30_left_eq box27823_8_gram30_right_eq box27823_8_gram31_checked box27823_8_gram38_checked

def box27823_8_gram22 : Tree 12 := .split 0 0x0 1 11 (68860783523590) box27823_8_gram23 box27823_8_gram30
private theorem box27823_8_gram22_checked : box27823_8_gram22.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram21_left = true :=
  Tree.checkToFrom_split_eq box27823_8_gram22_run box27823_8_gram22_left_eq box27823_8_gram22_right_eq box27823_8_gram23_checked box27823_8_gram30_checked

private def box27823_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram21_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_8_gram47_run0 : Option (Grid 12) := box27823_8_gram47_run0Rows.map Grid.ofRows
private theorem box27823_8_gram47_run0_eq : (box27823_8_gram21_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_8_gram47_run0 := by decide +kernel

private theorem box27823_8_gram47_run : box27823_8_gram21_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_8_gram47_run0 :=
  box27823_8_gram47_run0_eq

def box27823_8_gram47 : Tree 12 := .close 1 0x98b3
private theorem box27823_8_gram47_checked : box27823_8_gram47.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box27823_8_gram47_run (by decide +kernel)

def box27823_8_gram21 : Tree 12 := .split 0 0x0 3 11 (-60673682656509) box27823_8_gram22 box27823_8_gram47
private theorem box27823_8_gram21_checked : box27823_8_gram21.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box27823_8_gram21_run box27823_8_gram21_left_eq box27823_8_gram21_right_eq box27823_8_gram22_checked box27823_8_gram47_checked

private def box27823_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram20_right.bind (run row27823Orientation.signs 7 0xa1b861b871b584b1ba81b781b041))).map Grid.toRows)
private def box27823_8_gram48_run0 : Option (Grid 12) := box27823_8_gram48_run0Rows.map Grid.ofRows
private theorem box27823_8_gram48_run0_eq : (box27823_8_gram20_right.bind (run row27823Orientation.signs 7 0xa1b861b871b584b1ba81b781b041)) = box27823_8_gram48_run0 := by decide +kernel

private theorem box27823_8_gram48_run : box27823_8_gram20_right.bind (run row27823Orientation.signs 7 0xa1b861b871b584b1ba81b781b041) = box27823_8_gram48_run0 :=
  box27823_8_gram48_run0_eq

private def box27823_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram48_run0 0 0 3 11 (-60673682656509) false).map Grid.toRows)
private def box27823_8_gram48_left : Option (Grid 12) := box27823_8_gram48_leftRows.map Grid.ofRows
private theorem box27823_8_gram48_left_eq : splitChild? row27823Orientation.signs box27823_8_gram48_run0 0 0 3 11 (-60673682656509) false = box27823_8_gram48_left := by decide +kernel

private def box27823_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram48_run0 0 0 3 11 (-60673682656509) true).map Grid.toRows)
private def box27823_8_gram48_right : Option (Grid 12) := box27823_8_gram48_rightRows.map Grid.ofRows
private theorem box27823_8_gram48_right_eq : splitChild? row27823Orientation.signs box27823_8_gram48_run0 0 0 3 11 (-60673682656509) true = box27823_8_gram48_right := by decide +kernel

private def box27823_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram48_left.bind (run row27823Orientation.signs 7 0xa394a981a041a18491b3849343b1))).map Grid.toRows)
private def box27823_8_gram49_run0 : Option (Grid 12) := box27823_8_gram49_run0Rows.map Grid.ofRows
private theorem box27823_8_gram49_run0_eq : (box27823_8_gram48_left.bind (run row27823Orientation.signs 7 0xa394a981a041a18491b3849343b1)) = box27823_8_gram49_run0 := by decide +kernel

private theorem box27823_8_gram49_run : box27823_8_gram48_left.bind (run row27823Orientation.signs 7 0xa394a981a041a18491b3849343b1) = box27823_8_gram49_run0 :=
  box27823_8_gram49_run0_eq

private def box27823_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram49_run0 0 0 1 11 (135690330136229) false).map Grid.toRows)
private def box27823_8_gram49_left : Option (Grid 12) := box27823_8_gram49_leftRows.map Grid.ofRows
private theorem box27823_8_gram49_left_eq : splitChild? row27823Orientation.signs box27823_8_gram49_run0 0 0 1 11 (135690330136229) false = box27823_8_gram49_left := by decide +kernel

private def box27823_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram49_run0 0 0 1 11 (135690330136229) true).map Grid.toRows)
private def box27823_8_gram49_right : Option (Grid 12) := box27823_8_gram49_rightRows.map Grid.ofRows
private theorem box27823_8_gram49_right_eq : splitChild? row27823Orientation.signs box27823_8_gram49_run0 0 0 1 11 (135690330136229) true = box27823_8_gram49_right := by decide +kernel

private def box27823_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram49_left.bind (run row27823Orientation.signs 6 0x3210215064a850b1b481b031))).map Grid.toRows)
private def box27823_8_gram50_run0 : Option (Grid 12) := box27823_8_gram50_run0Rows.map Grid.ofRows
private theorem box27823_8_gram50_run0_eq : (box27823_8_gram49_left.bind (run row27823Orientation.signs 6 0x3210215064a850b1b481b031)) = box27823_8_gram50_run0 := by decide +kernel

private theorem box27823_8_gram50_run : box27823_8_gram49_left.bind (run row27823Orientation.signs 6 0x3210215064a850b1b481b031) = box27823_8_gram50_run0 :=
  box27823_8_gram50_run0_eq

private def box27823_8_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram50_run0 0 0 3 11 (-79895006785718) false).map Grid.toRows)
private def box27823_8_gram50_left : Option (Grid 12) := box27823_8_gram50_leftRows.map Grid.ofRows
private theorem box27823_8_gram50_left_eq : splitChild? row27823Orientation.signs box27823_8_gram50_run0 0 0 3 11 (-79895006785718) false = box27823_8_gram50_left := by decide +kernel

private def box27823_8_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram50_run0 0 0 3 11 (-79895006785718) true).map Grid.toRows)
private def box27823_8_gram50_right : Option (Grid 12) := box27823_8_gram50_rightRows.map Grid.ofRows
private theorem box27823_8_gram50_right_eq : splitChild? row27823Orientation.signs box27823_8_gram50_run0 0 0 3 11 (-79895006785718) true = box27823_8_gram50_right := by decide +kernel

private def box27823_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram50_left.bind (run row27823Orientation.signs 32 0xa062a28121b082a0a8408230321021a780b460b4b0a480a4a094a062a981a2b060b4a094a18484939083a253a0628091a981a28140313250215064a8a3b460b4a18498b391b380b3b4938493b25343b150b1b031))).map Grid.toRows)
private def box27823_8_gram51_run0 : Option (Grid 12) := box27823_8_gram51_run0Rows.map Grid.ofRows
private theorem box27823_8_gram51_run0_eq : (box27823_8_gram50_left.bind (run row27823Orientation.signs 32 0xa062a28121b082a0a8408230321021a780b460b4b0a480a4a094a062a981a2b060b4a094a18484939083a253a0628091a981a28140313250215064a8a3b460b4a18498b391b380b3b4938493b25343b150b1b031)) = box27823_8_gram51_run0 := by decide +kernel

private def box27823_8_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram51_run0.bind (run row27823Orientation.signs 10 0xa062a28121b082a0a8408230321021a780b460b4))).map Grid.toRows)
private def box27823_8_gram51_run32 : Option (Grid 12) := box27823_8_gram51_run32Rows.map Grid.ofRows
private theorem box27823_8_gram51_run32_eq : (box27823_8_gram51_run0.bind (run row27823Orientation.signs 10 0xa062a28121b082a0a8408230321021a780b460b4)) = box27823_8_gram51_run32 := by decide +kernel

private theorem box27823_8_gram51_run : box27823_8_gram50_left.bind (run row27823Orientation.signs 42 0xa062a28121b082a0a8408230321021a780b460b4b0a480a4a094a062a981a2b060b4a094a18484939083a253a0628091a981a28140313250215064a8a3b460b4a18498b391b380b3b4938493b25343b150b1b031) = box27823_8_gram51_run32 :=
  run_from_eq row27823Orientation.signs 32 10 0xa062a28121b082a0a8408230321021a780b460b4b0a480a4a094a062a981a2b060b4a094a18484939083a253a0628091a981a28140313250215064a8a3b460b4a18498b391b380b3b4938493b25343b150b1b031 box27823_8_gram51_run0_eq (box27823_8_gram51_run32_eq)

def box27823_8_gram51 : Tree 12 := .close 42 0xa062a28121b082a0a8408230321021a780b460b4b0a480a4a094a062a981a2b060b4a094a18484939083a253a0628091a981a28140313250215064a8a3b460b4a18498b391b380b3b4938493b25343b150b1b031
private theorem box27823_8_gram51_checked : box27823_8_gram51.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram50_left = true :=
  Tree.checkToFrom_close_eq box27823_8_gram51_run (by decide +kernel)

private def box27823_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram50_right.bind (run row27823Orientation.signs 2 0x63b8a3b4))).map Grid.toRows)
private def box27823_8_gram52_run0 : Option (Grid 12) := box27823_8_gram52_run0Rows.map Grid.ofRows
private theorem box27823_8_gram52_run0_eq : (box27823_8_gram50_right.bind (run row27823Orientation.signs 2 0x63b8a3b4)) = box27823_8_gram52_run0 := by decide +kernel

private theorem box27823_8_gram52_run : box27823_8_gram50_right.bind (run row27823Orientation.signs 2 0x63b8a3b4) = box27823_8_gram52_run0 :=
  box27823_8_gram52_run0_eq

private def box27823_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram52_run0 0 0 1 11 (120274911636546) false).map Grid.toRows)
private def box27823_8_gram52_left : Option (Grid 12) := box27823_8_gram52_leftRows.map Grid.ofRows
private theorem box27823_8_gram52_left_eq : splitChild? row27823Orientation.signs box27823_8_gram52_run0 0 0 1 11 (120274911636546) false = box27823_8_gram52_left := by decide +kernel

private def box27823_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram52_run0 0 0 1 11 (120274911636546) true).map Grid.toRows)
private def box27823_8_gram52_right : Option (Grid 12) := box27823_8_gram52_rightRows.map Grid.ofRows
private theorem box27823_8_gram52_right_eq : splitChild? row27823Orientation.signs box27823_8_gram52_run0 0 0 1 11 (120274911636546) true = box27823_8_gram52_right := by decide +kernel

private def box27823_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram52_left.bind (run row27823Orientation.signs 10 0xa3b4b48140313250a1848493a3b143b150b1b031))).map Grid.toRows)
private def box27823_8_gram53_run0 : Option (Grid 12) := box27823_8_gram53_run0Rows.map Grid.ofRows
private theorem box27823_8_gram53_run0_eq : (box27823_8_gram52_left.bind (run row27823Orientation.signs 10 0xa3b4b48140313250a1848493a3b143b150b1b031)) = box27823_8_gram53_run0 := by decide +kernel

private theorem box27823_8_gram53_run : box27823_8_gram52_left.bind (run row27823Orientation.signs 10 0xa3b4b48140313250a1848493a3b143b150b1b031) = box27823_8_gram53_run0 :=
  box27823_8_gram53_run0_eq

private def box27823_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram53_run0 0 0 3 11 (-70284344721114) false).map Grid.toRows)
private def box27823_8_gram53_left : Option (Grid 12) := box27823_8_gram53_leftRows.map Grid.ofRows
private theorem box27823_8_gram53_left_eq : splitChild? row27823Orientation.signs box27823_8_gram53_run0 0 0 3 11 (-70284344721114) false = box27823_8_gram53_left := by decide +kernel

private def box27823_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27823Orientation.signs box27823_8_gram53_run0 0 0 3 11 (-70284344721114) true).map Grid.toRows)
private def box27823_8_gram53_right : Option (Grid 12) := box27823_8_gram53_rightRows.map Grid.ofRows
private theorem box27823_8_gram53_right_eq : splitChild? row27823Orientation.signs box27823_8_gram53_run0 0 0 3 11 (-70284344721114) true = box27823_8_gram53_right := by decide +kernel

private def box27823_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram53_left.bind (run row27823Orientation.signs 30 0xb420b21042b621b661b5b2a3a37265324231b2104210321021a7a2b321b0321073b864a821a7a3b4a184a2b3b4938493b253a3b163b153b143b1b031))).map Grid.toRows)
private def box27823_8_gram54_run0 : Option (Grid 12) := box27823_8_gram54_run0Rows.map Grid.ofRows
private theorem box27823_8_gram54_run0_eq : (box27823_8_gram53_left.bind (run row27823Orientation.signs 30 0xb420b21042b621b661b5b2a3a37265324231b2104210321021a7a2b321b0321073b864a821a7a3b4a184a2b3b4938493b253a3b163b153b143b1b031)) = box27823_8_gram54_run0 := by decide +kernel

private theorem box27823_8_gram54_run : box27823_8_gram53_left.bind (run row27823Orientation.signs 30 0xb420b21042b621b661b5b2a3a37265324231b2104210321021a7a2b321b0321073b864a821a7a3b4a184a2b3b4938493b253a3b163b153b143b1b031) = box27823_8_gram54_run0 :=
  box27823_8_gram54_run0_eq

def box27823_8_gram54 : Tree 12 := .close 30 0xb420b21042b621b661b5b2a3a37265324231b2104210321021a7a2b321b0321073b864a821a7a3b4a184a2b3b4938493b253a3b163b153b143b1b031
private theorem box27823_8_gram54_checked : box27823_8_gram54.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram53_left = true :=
  Tree.checkToFrom_close_eq box27823_8_gram54_run (by decide +kernel)

private def box27823_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram53_right.bind (run row27823Orientation.signs 32 0xa082803282b182a1a2812190a180a8408230b2109210321021a792b6a094a18481b38493819390839253a06260b143918091a9819681a28161b021b0b21021a798b3a2b382b391b380b3b25353b160b1b031))).map Grid.toRows)
private def box27823_8_gram55_run0 : Option (Grid 12) := box27823_8_gram55_run0Rows.map Grid.ofRows
private theorem box27823_8_gram55_run0_eq : (box27823_8_gram53_right.bind (run row27823Orientation.signs 32 0xa082803282b182a1a2812190a180a8408230b2109210321021a792b6a094a18481b38493819390839253a06260b143918091a9819681a28161b021b0b21021a798b3a2b382b391b380b3b25353b160b1b031)) = box27823_8_gram55_run0 := by decide +kernel

private def box27823_8_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram55_run0.bind (run row27823Orientation.signs 9 0xa082803282b182a1a2812190a180a8408230))).map Grid.toRows)
private def box27823_8_gram55_run32 : Option (Grid 12) := box27823_8_gram55_run32Rows.map Grid.ofRows
private theorem box27823_8_gram55_run32_eq : (box27823_8_gram55_run0.bind (run row27823Orientation.signs 9 0xa082803282b182a1a2812190a180a8408230)) = box27823_8_gram55_run32 := by decide +kernel

private theorem box27823_8_gram55_run : box27823_8_gram53_right.bind (run row27823Orientation.signs 41 0xa082803282b182a1a2812190a180a8408230b2109210321021a792b6a094a18481b38493819390839253a06260b143918091a9819681a28161b021b0b21021a798b3a2b382b391b380b3b25353b160b1b031) = box27823_8_gram55_run32 :=
  run_from_eq row27823Orientation.signs 32 9 0xa082803282b182a1a2812190a180a8408230b2109210321021a792b6a094a18481b38493819390839253a06260b143918091a9819681a28161b021b0b21021a798b3a2b382b391b380b3b25353b160b1b031 box27823_8_gram55_run0_eq (box27823_8_gram55_run32_eq)

def box27823_8_gram55 : Tree 12 := .close 41 0xa082803282b182a1a2812190a180a8408230b2109210321021a792b6a094a18481b38493819390839253a06260b143918091a9819681a28161b021b0b21021a798b3a2b382b391b380b3b25353b160b1b031
private theorem box27823_8_gram55_checked : box27823_8_gram55.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram53_right = true :=
  Tree.checkToFrom_close_eq box27823_8_gram55_run (by decide +kernel)

def box27823_8_gram53 : Tree 12 := .split 10 0xa3b4b48140313250a1848493a3b143b150b1b031 3 11 (-70284344721114) box27823_8_gram54 box27823_8_gram55
private theorem box27823_8_gram53_checked : box27823_8_gram53.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram52_left = true :=
  Tree.checkToFrom_split_eq box27823_8_gram53_run box27823_8_gram53_left_eq box27823_8_gram53_right_eq box27823_8_gram54_checked box27823_8_gram55_checked

private def box27823_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram52_right.bind (run row27823Orientation.signs 29 0x80b4b0a480a4a094a06260b18091ba81a981b481a281403182302130321061b821a771b581b4a18491b380b38493a25384b1a3b143b1b781b041))).map Grid.toRows)
private def box27823_8_gram56_run0 : Option (Grid 12) := box27823_8_gram56_run0Rows.map Grid.ofRows
private theorem box27823_8_gram56_run0_eq : (box27823_8_gram52_right.bind (run row27823Orientation.signs 29 0x80b4b0a480a4a094a06260b18091ba81a981b481a281403182302130321061b821a771b581b4a18491b380b38493a25384b1a3b143b1b781b041)) = box27823_8_gram56_run0 := by decide +kernel

private theorem box27823_8_gram56_run : box27823_8_gram52_right.bind (run row27823Orientation.signs 29 0x80b4b0a480a4a094a06260b18091ba81a981b481a281403182302130321061b821a771b581b4a18491b380b38493a25384b1a3b143b1b781b041) = box27823_8_gram56_run0 :=
  box27823_8_gram56_run0_eq

def box27823_8_gram56 : Tree 12 := .close 29 0x80b4b0a480a4a094a06260b18091ba81a981b481a281403182302130321061b821a771b581b4a18491b380b38493a25384b1a3b143b1b781b041
private theorem box27823_8_gram56_checked : box27823_8_gram56.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram52_right = true :=
  Tree.checkToFrom_close_eq box27823_8_gram56_run (by decide +kernel)

def box27823_8_gram52 : Tree 12 := .split 2 0x63b8a3b4 1 11 (120274911636546) box27823_8_gram53 box27823_8_gram56
private theorem box27823_8_gram52_checked : box27823_8_gram52.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram50_right = true :=
  Tree.checkToFrom_split_eq box27823_8_gram52_run box27823_8_gram52_left_eq box27823_8_gram52_right_eq box27823_8_gram53_checked box27823_8_gram56_checked

def box27823_8_gram50 : Tree 12 := .split 6 0x3210215064a850b1b481b031 3 11 (-79895006785718) box27823_8_gram51 box27823_8_gram52
private theorem box27823_8_gram50_checked : box27823_8_gram50.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram49_left = true :=
  Tree.checkToFrom_split_eq box27823_8_gram50_run box27823_8_gram50_left_eq box27823_8_gram50_right_eq box27823_8_gram51_checked box27823_8_gram52_checked

private def box27823_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram49_right.bind (run row27823Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box27823_8_gram57_run0 : Option (Grid 12) := box27823_8_gram57_run0Rows.map Grid.ofRows
private theorem box27823_8_gram57_run0_eq : (box27823_8_gram49_right.bind (run row27823Orientation.signs 1 0x43b1)) = box27823_8_gram57_run0 := by decide +kernel

private theorem box27823_8_gram57_run : box27823_8_gram49_right.bind (run row27823Orientation.signs 1 0x43b1) = box27823_8_gram57_run0 :=
  box27823_8_gram57_run0_eq

def box27823_8_gram57 : Tree 12 := .close 1 0x43b1
private theorem box27823_8_gram57_checked : box27823_8_gram57.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram49_right = true :=
  Tree.checkToFrom_close_eq box27823_8_gram57_run (by decide +kernel)

def box27823_8_gram49 : Tree 12 := .split 7 0xa394a981a041a18491b3849343b1 1 11 (135690330136229) box27823_8_gram50 box27823_8_gram57
private theorem box27823_8_gram49_checked : box27823_8_gram49.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram48_left = true :=
  Tree.checkToFrom_split_eq box27823_8_gram49_run box27823_8_gram49_left_eq box27823_8_gram49_right_eq box27823_8_gram50_checked box27823_8_gram57_checked

private def box27823_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27823_8_gram48_right.bind (run row27823Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27823_8_gram58_run0 : Option (Grid 12) := box27823_8_gram58_run0Rows.map Grid.ofRows
private theorem box27823_8_gram58_run0_eq : (box27823_8_gram48_right.bind (run row27823Orientation.signs 1 0x98b3)) = box27823_8_gram58_run0 := by decide +kernel

private theorem box27823_8_gram58_run : box27823_8_gram48_right.bind (run row27823Orientation.signs 1 0x98b3) = box27823_8_gram58_run0 :=
  box27823_8_gram58_run0_eq

def box27823_8_gram58 : Tree 12 := .close 1 0x98b3
private theorem box27823_8_gram58_checked : box27823_8_gram58.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram48_right = true :=
  Tree.checkToFrom_close_eq box27823_8_gram58_run (by decide +kernel)

def box27823_8_gram48 : Tree 12 := .split 7 0xa1b861b871b584b1ba81b781b041 3 11 (-60673682656509) box27823_8_gram49 box27823_8_gram58
private theorem box27823_8_gram48_checked : box27823_8_gram48.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box27823_8_gram48_run box27823_8_gram48_left_eq box27823_8_gram48_right_eq box27823_8_gram49_checked box27823_8_gram58_checked

def box27823_8_gram20 : Tree 12 := .split 1 0x98b3 1 11 (104859493136864) box27823_8_gram21 box27823_8_gram48
theorem box27823_8_gram20_checked : box27823_8_gram20.checkToFrom row27823Orientation.signs (fun _ => false) box27823_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box27823_8_gram20_run box27823_8_gram20_left_eq box27823_8_gram20_right_eq box27823_8_gram21_checked box27823_8_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
