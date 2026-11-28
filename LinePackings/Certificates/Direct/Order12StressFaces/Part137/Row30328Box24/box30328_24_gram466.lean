module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box24.Bounds

/-! # Gram checks for row 30328 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_24_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram444_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_24_gram466_run0 : Option (Grid 12) := box30328_24_gram466_run0Rows.map Grid.ofRows
private theorem box30328_24_gram466_run0_eq : (box30328_24_gram444_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_24_gram466_run0 := by decide +kernel

private theorem box30328_24_gram466_run : box30328_24_gram444_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_24_gram466_run0 :=
  box30328_24_gram466_run0_eq

private def box30328_24_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram466_run0 0 0 5 7 (-146494155052863) false).map Grid.toRows)
private def box30328_24_gram466_left : Option (Grid 12) := box30328_24_gram466_leftRows.map Grid.ofRows
private theorem box30328_24_gram466_left_eq : splitChild? row30328Orientation.signs box30328_24_gram466_run0 0 0 5 7 (-146494155052863) false = box30328_24_gram466_left := by decide +kernel

private def box30328_24_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram466_run0 0 0 5 7 (-146494155052863) true).map Grid.toRows)
private def box30328_24_gram466_right : Option (Grid 12) := box30328_24_gram466_rightRows.map Grid.ofRows
private theorem box30328_24_gram466_right_eq : splitChild? row30328Orientation.signs box30328_24_gram466_run0 0 0 5 7 (-146494155052863) true = box30328_24_gram466_right := by decide +kernel

private def box30328_24_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram466_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_24_gram467_run0 : Option (Grid 12) := box30328_24_gram467_run0Rows.map Grid.ofRows
private theorem box30328_24_gram467_run0_eq : (box30328_24_gram466_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_24_gram467_run0 := by decide +kernel

private theorem box30328_24_gram467_run : box30328_24_gram466_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_24_gram467_run0 :=
  box30328_24_gram467_run0_eq

def box30328_24_gram467 : Tree 12 := .close 1 0x7150
private theorem box30328_24_gram467_checked : box30328_24_gram467.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram466_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram467_run (by decide +kernel)

private def box30328_24_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram466_right.bind (run row30328Orientation.signs 10 0x637272a0327072b5b2a0b3a7b0a7a0b5b0a5ba75))).map Grid.toRows)
private def box30328_24_gram468_run0 : Option (Grid 12) := box30328_24_gram468_run0Rows.map Grid.ofRows
private theorem box30328_24_gram468_run0_eq : (box30328_24_gram466_right.bind (run row30328Orientation.signs 10 0x637272a0327072b5b2a0b3a7b0a7a0b5b0a5ba75)) = box30328_24_gram468_run0 := by decide +kernel

private theorem box30328_24_gram468_run : box30328_24_gram466_right.bind (run row30328Orientation.signs 10 0x637272a0327072b5b2a0b3a7b0a7a0b5b0a5ba75) = box30328_24_gram468_run0 :=
  box30328_24_gram468_run0_eq

private def box30328_24_gram468_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram468_run0 0 0 0 5 (197042227569503) false).map Grid.toRows)
private def box30328_24_gram468_left : Option (Grid 12) := box30328_24_gram468_leftRows.map Grid.ofRows
private theorem box30328_24_gram468_left_eq : splitChild? row30328Orientation.signs box30328_24_gram468_run0 0 0 0 5 (197042227569503) false = box30328_24_gram468_left := by decide +kernel

private def box30328_24_gram468_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram468_run0 0 0 0 5 (197042227569503) true).map Grid.toRows)
private def box30328_24_gram468_right : Option (Grid 12) := box30328_24_gram468_rightRows.map Grid.ofRows
private theorem box30328_24_gram468_right_eq : splitChild? row30328Orientation.signs box30328_24_gram468_run0 0 0 0 5 (197042227569503) true = box30328_24_gram468_right := by decide +kernel

private def box30328_24_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram468_left.bind (run row30328Orientation.signs 25 0xa2b5a0b5b0a563a26072b052b2a0a2b572b5a0b58073b05287b0b2a0a2b5a0b5b0a5b052b2a0a8b7a2b5a0b5b0a5b05287b0))).map Grid.toRows)
private def box30328_24_gram469_run0 : Option (Grid 12) := box30328_24_gram469_run0Rows.map Grid.ofRows
private theorem box30328_24_gram469_run0_eq : (box30328_24_gram468_left.bind (run row30328Orientation.signs 25 0xa2b5a0b5b0a563a26072b052b2a0a2b572b5a0b58073b05287b0b2a0a2b5a0b5b0a5b052b2a0a8b7a2b5a0b5b0a5b05287b0)) = box30328_24_gram469_run0 := by decide +kernel

private theorem box30328_24_gram469_run : box30328_24_gram468_left.bind (run row30328Orientation.signs 25 0xa2b5a0b5b0a563a26072b052b2a0a2b572b5a0b58073b05287b0b2a0a2b5a0b5b0a5b052b2a0a8b7a2b5a0b5b0a5b05287b0) = box30328_24_gram469_run0 :=
  box30328_24_gram469_run0_eq

private def box30328_24_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram469_run0 0 0 0 7 (106133392324145) false).map Grid.toRows)
private def box30328_24_gram469_left : Option (Grid 12) := box30328_24_gram469_leftRows.map Grid.ofRows
private theorem box30328_24_gram469_left_eq : splitChild? row30328Orientation.signs box30328_24_gram469_run0 0 0 0 7 (106133392324145) false = box30328_24_gram469_left := by decide +kernel

private def box30328_24_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram469_run0 0 0 0 7 (106133392324145) true).map Grid.toRows)
private def box30328_24_gram469_right : Option (Grid 12) := box30328_24_gram469_rightRows.map Grid.ofRows
private theorem box30328_24_gram469_right_eq : splitChild? row30328Orientation.signs box30328_24_gram469_run0 0 0 0 7 (106133392324145) true = box30328_24_gram469_right := by decide +kernel

private def box30328_24_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram469_left.bind (run row30328Orientation.signs 32 0x52808270876087307630852063b8b3876087827672858073805287b082a08670873082b68073805287b082a08670873082b686738073805287b063b882b6b376805282a08670637082b6a853607272a08670a3705370))).map Grid.toRows)
private def box30328_24_gram470_run0 : Option (Grid 12) := box30328_24_gram470_run0Rows.map Grid.ofRows
private theorem box30328_24_gram470_run0_eq : (box30328_24_gram469_left.bind (run row30328Orientation.signs 32 0x52808270876087307630852063b8b3876087827672858073805287b082a08670873082b68073805287b082a08670873082b686738073805287b063b882b6b376805282a08670637082b6a853607272a08670a3705370)) = box30328_24_gram470_run0 := by decide +kernel

private def box30328_24_gram470_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram470_run0.bind (run row30328Orientation.signs 11 0x52808270876087307630852063b8b387608782767285))).map Grid.toRows)
private def box30328_24_gram470_run32 : Option (Grid 12) := box30328_24_gram470_run32Rows.map Grid.ofRows
private theorem box30328_24_gram470_run32_eq : (box30328_24_gram470_run0.bind (run row30328Orientation.signs 11 0x52808270876087307630852063b8b387608782767285)) = box30328_24_gram470_run32 := by decide +kernel

private theorem box30328_24_gram470_run : box30328_24_gram469_left.bind (run row30328Orientation.signs 43 0x52808270876087307630852063b8b3876087827672858073805287b082a08670873082b68073805287b082a08670873082b686738073805287b063b882b6b376805282a08670637082b6a853607272a08670a3705370) = box30328_24_gram470_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x52808270876087307630852063b8b3876087827672858073805287b082a08670873082b68073805287b082a08670873082b686738073805287b063b882b6b376805282a08670637082b6a853607272a08670a3705370 box30328_24_gram470_run0_eq (box30328_24_gram470_run32_eq)

def box30328_24_gram470 : Tree 12 := .close 43 0x52808270876087307630852063b8b3876087827672858073805287b082a08670873082b68073805287b082a08670873082b686738073805287b063b882b6b376805282a08670637082b6a853607272a08670a3705370
private theorem box30328_24_gram470_checked : box30328_24_gram470.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram469_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram470_run (by decide +kernel)

private def box30328_24_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram469_right.bind (run row30328Orientation.signs 27 0x876376828762873286a082a032a06370a860873063b882b680b6b3a5b0758673a0738073a8538753a672a37263726072537032707250))).map Grid.toRows)
private def box30328_24_gram471_run0 : Option (Grid 12) := box30328_24_gram471_run0Rows.map Grid.ofRows
private theorem box30328_24_gram471_run0_eq : (box30328_24_gram469_right.bind (run row30328Orientation.signs 27 0x876376828762873286a082a032a06370a860873063b882b680b6b3a5b0758673a0738073a8538753a672a37263726072537032707250)) = box30328_24_gram471_run0 := by decide +kernel

private theorem box30328_24_gram471_run : box30328_24_gram469_right.bind (run row30328Orientation.signs 27 0x876376828762873286a082a032a06370a860873063b882b680b6b3a5b0758673a0738073a8538753a672a37263726072537032707250) = box30328_24_gram471_run0 :=
  box30328_24_gram471_run0_eq

def box30328_24_gram471 : Tree 12 := .close 27 0x876376828762873286a082a032a06370a860873063b882b680b6b3a5b0758673a0738073a8538753a672a37263726072537032707250
private theorem box30328_24_gram471_checked : box30328_24_gram471.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram469_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram471_run (by decide +kernel)

def box30328_24_gram469 : Tree 12 := .split 25 0xa2b5a0b5b0a563a26072b052b2a0a2b572b5a0b58073b05287b0b2a0a2b5a0b5b0a5b052b2a0a8b7a2b5a0b5b0a5b05287b0 0 7 (106133392324145) box30328_24_gram470 box30328_24_gram471
private theorem box30328_24_gram469_checked : box30328_24_gram469.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram468_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram469_run box30328_24_gram469_left_eq box30328_24_gram469_right_eq box30328_24_gram470_checked box30328_24_gram471_checked

private def box30328_24_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram468_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_24_gram472_run0 : Option (Grid 12) := box30328_24_gram472_run0Rows.map Grid.ofRows
private theorem box30328_24_gram472_run0_eq : (box30328_24_gram468_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_24_gram472_run0 := by decide +kernel

private theorem box30328_24_gram472_run : box30328_24_gram468_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_24_gram472_run0 :=
  box30328_24_gram472_run0_eq

def box30328_24_gram472 : Tree 12 := .close 1 0x7150
private theorem box30328_24_gram472_checked : box30328_24_gram472.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram468_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram472_run (by decide +kernel)

def box30328_24_gram468 : Tree 12 := .split 10 0x637272a0327072b5b2a0b3a7b0a7a0b5b0a5ba75 0 5 (197042227569503) box30328_24_gram469 box30328_24_gram472
private theorem box30328_24_gram468_checked : box30328_24_gram468.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram466_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram468_run box30328_24_gram468_left_eq box30328_24_gram468_right_eq box30328_24_gram469_checked box30328_24_gram472_checked

def box30328_24_gram466 : Tree 12 := .split 1 0xa073 5 7 (-146494155052863) box30328_24_gram467 box30328_24_gram468
theorem box30328_24_gram466_checked : box30328_24_gram466.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram444_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram466_run box30328_24_gram466_left_eq box30328_24_gram466_right_eq box30328_24_gram467_checked box30328_24_gram468_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
