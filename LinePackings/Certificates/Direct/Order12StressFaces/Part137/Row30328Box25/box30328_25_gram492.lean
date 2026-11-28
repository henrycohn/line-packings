module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_25_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram470_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_25_gram492_run0 : Option (Grid 12) := box30328_25_gram492_run0Rows.map Grid.ofRows
private theorem box30328_25_gram492_run0_eq : (box30328_25_gram470_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_25_gram492_run0 := by decide +kernel

private theorem box30328_25_gram492_run : box30328_25_gram470_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_25_gram492_run0 :=
  box30328_25_gram492_run0_eq

private def box30328_25_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram492_run0 0 0 5 7 (-147067109458813) false).map Grid.toRows)
private def box30328_25_gram492_left : Option (Grid 12) := box30328_25_gram492_leftRows.map Grid.ofRows
private theorem box30328_25_gram492_left_eq : splitChild? row30328Orientation.signs box30328_25_gram492_run0 0 0 5 7 (-147067109458813) false = box30328_25_gram492_left := by decide +kernel

private def box30328_25_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram492_run0 0 0 5 7 (-147067109458813) true).map Grid.toRows)
private def box30328_25_gram492_right : Option (Grid 12) := box30328_25_gram492_rightRows.map Grid.ofRows
private theorem box30328_25_gram492_right_eq : splitChild? row30328Orientation.signs box30328_25_gram492_run0 0 0 5 7 (-147067109458813) true = box30328_25_gram492_right := by decide +kernel

private def box30328_25_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram492_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram493_run0 : Option (Grid 12) := box30328_25_gram493_run0Rows.map Grid.ofRows
private theorem box30328_25_gram493_run0_eq : (box30328_25_gram492_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram493_run0 := by decide +kernel

private theorem box30328_25_gram493_run : box30328_25_gram492_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram493_run0 :=
  box30328_25_gram493_run0_eq

def box30328_25_gram493 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram493_checked : box30328_25_gram493.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram492_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram493_run (by decide +kernel)

private def box30328_25_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram492_right.bind (run row30328Orientation.signs 9 0x63723270b3a772b5b2a0a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_25_gram494_run0 : Option (Grid 12) := box30328_25_gram494_run0Rows.map Grid.ofRows
private theorem box30328_25_gram494_run0_eq : (box30328_25_gram492_right.bind (run row30328Orientation.signs 9 0x63723270b3a772b5b2a0a0b5b0a5ba75b075)) = box30328_25_gram494_run0 := by decide +kernel

private theorem box30328_25_gram494_run : box30328_25_gram492_right.bind (run row30328Orientation.signs 9 0x63723270b3a772b5b2a0a0b5b0a5ba75b075) = box30328_25_gram494_run0 :=
  box30328_25_gram494_run0_eq

private def box30328_25_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram494_run0 0 0 0 5 (197249577080042) false).map Grid.toRows)
private def box30328_25_gram494_left : Option (Grid 12) := box30328_25_gram494_leftRows.map Grid.ofRows
private theorem box30328_25_gram494_left_eq : splitChild? row30328Orientation.signs box30328_25_gram494_run0 0 0 0 5 (197249577080042) false = box30328_25_gram494_left := by decide +kernel

private def box30328_25_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram494_run0 0 0 0 5 (197249577080042) true).map Grid.toRows)
private def box30328_25_gram494_right : Option (Grid 12) := box30328_25_gram494_rightRows.map Grid.ofRows
private theorem box30328_25_gram494_right_eq : splitChild? row30328Orientation.signs box30328_25_gram494_run0 0 0 0 5 (197249577080042) true = box30328_25_gram494_right := by decide +kernel

private def box30328_25_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram494_left.bind (run row30328Orientation.signs 19 0x63a26072a2b572b5b2a0a8b7a2b5a0b58073b05287b0b2a0a2b5b0a5b052b2a0a0b5b0a5b052))).map Grid.toRows)
private def box30328_25_gram495_run0 : Option (Grid 12) := box30328_25_gram495_run0Rows.map Grid.ofRows
private theorem box30328_25_gram495_run0_eq : (box30328_25_gram494_left.bind (run row30328Orientation.signs 19 0x63a26072a2b572b5b2a0a8b7a2b5a0b58073b05287b0b2a0a2b5b0a5b052b2a0a0b5b0a5b052)) = box30328_25_gram495_run0 := by decide +kernel

private theorem box30328_25_gram495_run : box30328_25_gram494_left.bind (run row30328Orientation.signs 19 0x63a26072a2b572b5b2a0a8b7a2b5a0b58073b05287b0b2a0a2b5b0a5b052b2a0a0b5b0a5b052) = box30328_25_gram495_run0 :=
  box30328_25_gram495_run0_eq

private def box30328_25_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram495_run0 0 0 0 7 (106521794291261) false).map Grid.toRows)
private def box30328_25_gram495_left : Option (Grid 12) := box30328_25_gram495_leftRows.map Grid.ofRows
private theorem box30328_25_gram495_left_eq : splitChild? row30328Orientation.signs box30328_25_gram495_run0 0 0 0 7 (106521794291261) false = box30328_25_gram495_left := by decide +kernel

private def box30328_25_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram495_run0 0 0 0 7 (106521794291261) true).map Grid.toRows)
private def box30328_25_gram495_right : Option (Grid 12) := box30328_25_gram495_rightRows.map Grid.ofRows
private theorem box30328_25_gram495_right_eq : splitChild? row30328Orientation.signs box30328_25_gram495_run0 0 0 0 7 (106521794291261) true = box30328_25_gram495_right := by decide +kernel

private def box30328_25_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram495_left.bind (run row30328Orientation.signs 32 0x8720827672858073805287b082a08670873082b68073805287b082a08670873082b686738073805287b0873063b882b6b376805282a08670637063b882b6b376a853607272a08670a37063705370))).map Grid.toRows)
private def box30328_25_gram496_run0 : Option (Grid 12) := box30328_25_gram496_run0Rows.map Grid.ofRows
private theorem box30328_25_gram496_run0_eq : (box30328_25_gram495_left.bind (run row30328Orientation.signs 32 0x8720827672858073805287b082a08670873082b68073805287b082a08670873082b686738073805287b0873063b882b6b376805282a08670637063b882b6b376a853607272a08670a37063705370)) = box30328_25_gram496_run0 := by decide +kernel

private def box30328_25_gram496_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram496_run0.bind (run row30328Orientation.signs 7 0x8720827672858073805287b082a0))).map Grid.toRows)
private def box30328_25_gram496_run32 : Option (Grid 12) := box30328_25_gram496_run32Rows.map Grid.ofRows
private theorem box30328_25_gram496_run32_eq : (box30328_25_gram496_run0.bind (run row30328Orientation.signs 7 0x8720827672858073805287b082a0)) = box30328_25_gram496_run32 := by decide +kernel

private theorem box30328_25_gram496_run : box30328_25_gram495_left.bind (run row30328Orientation.signs 39 0x8720827672858073805287b082a08670873082b68073805287b082a08670873082b686738073805287b0873063b882b6b376805282a08670637063b882b6b376a853607272a08670a37063705370) = box30328_25_gram496_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x8720827672858073805287b082a08670873082b68073805287b082a08670873082b686738073805287b0873063b882b6b376805282a08670637063b882b6b376a853607272a08670a37063705370 box30328_25_gram496_run0_eq (box30328_25_gram496_run32_eq)

def box30328_25_gram496 : Tree 12 := .close 39 0x8720827672858073805287b082a08670873082b68073805287b082a08670873082b686738073805287b0873063b882b6b376805282a08670637063b882b6b376a853607272a08670a37063705370
private theorem box30328_25_gram496_checked : box30328_25_gram496.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram495_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram496_run (by decide +kernel)

private def box30328_25_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram495_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram497_run0 : Option (Grid 12) := box30328_25_gram497_run0Rows.map Grid.ofRows
private theorem box30328_25_gram497_run0_eq : (box30328_25_gram495_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram497_run0 := by decide +kernel

private theorem box30328_25_gram497_run : box30328_25_gram495_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram497_run0 :=
  box30328_25_gram497_run0_eq

def box30328_25_gram497 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram497_checked : box30328_25_gram497.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram495_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram497_run (by decide +kernel)

def box30328_25_gram495 : Tree 12 := .split 19 0x63a26072a2b572b5b2a0a8b7a2b5a0b58073b05287b0b2a0a2b5b0a5b052b2a0a0b5b0a5b052 0 7 (106521794291261) box30328_25_gram496 box30328_25_gram497
private theorem box30328_25_gram495_checked : box30328_25_gram495.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram494_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram495_run box30328_25_gram495_left_eq box30328_25_gram495_right_eq box30328_25_gram496_checked box30328_25_gram497_checked

private def box30328_25_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram494_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram498_run0 : Option (Grid 12) := box30328_25_gram498_run0Rows.map Grid.ofRows
private theorem box30328_25_gram498_run0_eq : (box30328_25_gram494_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram498_run0 := by decide +kernel

private theorem box30328_25_gram498_run : box30328_25_gram494_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram498_run0 :=
  box30328_25_gram498_run0_eq

def box30328_25_gram498 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram498_checked : box30328_25_gram498.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram494_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram498_run (by decide +kernel)

def box30328_25_gram494 : Tree 12 := .split 9 0x63723270b3a772b5b2a0a0b5b0a5ba75b075 0 5 (197249577080042) box30328_25_gram495 box30328_25_gram498
private theorem box30328_25_gram494_checked : box30328_25_gram494.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram492_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram494_run box30328_25_gram494_left_eq box30328_25_gram494_right_eq box30328_25_gram495_checked box30328_25_gram498_checked

def box30328_25_gram492 : Tree 12 := .split 1 0xa073 5 7 (-147067109458813) box30328_25_gram493 box30328_25_gram494
theorem box30328_25_gram492_checked : box30328_25_gram492.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram470_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram492_run box30328_25_gram492_left_eq box30328_25_gram492_right_eq box30328_25_gram493_checked box30328_25_gram494_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
