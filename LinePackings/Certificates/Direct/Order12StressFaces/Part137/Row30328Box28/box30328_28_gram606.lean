module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

/-! # Gram checks for row 30328 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_28_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram580_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_28_gram606_run0 : Option (Grid 12) := box30328_28_gram606_run0Rows.map Grid.ofRows
private theorem box30328_28_gram606_run0_eq : (box30328_28_gram580_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_28_gram606_run0 := by decide +kernel

private theorem box30328_28_gram606_run : box30328_28_gram580_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_28_gram606_run0 :=
  box30328_28_gram606_run0_eq

private def box30328_28_gram606_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram606_run0 0 0 5 7 (-148820689048518) false).map Grid.toRows)
private def box30328_28_gram606_left : Option (Grid 12) := box30328_28_gram606_leftRows.map Grid.ofRows
private theorem box30328_28_gram606_left_eq : splitChild? row30328Orientation.signs box30328_28_gram606_run0 0 0 5 7 (-148820689048518) false = box30328_28_gram606_left := by decide +kernel

private def box30328_28_gram606_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram606_run0 0 0 5 7 (-148820689048518) true).map Grid.toRows)
private def box30328_28_gram606_right : Option (Grid 12) := box30328_28_gram606_rightRows.map Grid.ofRows
private theorem box30328_28_gram606_right_eq : splitChild? row30328Orientation.signs box30328_28_gram606_run0 0 0 5 7 (-148820689048518) true = box30328_28_gram606_right := by decide +kernel

private def box30328_28_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram606_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram607_run0 : Option (Grid 12) := box30328_28_gram607_run0Rows.map Grid.ofRows
private theorem box30328_28_gram607_run0_eq : (box30328_28_gram606_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram607_run0 := by decide +kernel

private theorem box30328_28_gram607_run : box30328_28_gram606_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram607_run0 :=
  box30328_28_gram607_run0_eq

def box30328_28_gram607 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram607_checked : box30328_28_gram607.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram606_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram607_run (by decide +kernel)

private def box30328_28_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram606_right.bind (run row30328Orientation.signs 18 0x807387b0b2a0a2b572b5b0a5b2a0a2b5a0b5b2a0b0a7a0b5b0a7a0b5b0a5ba75b075a075))).map Grid.toRows)
private def box30328_28_gram608_run0 : Option (Grid 12) := box30328_28_gram608_run0Rows.map Grid.ofRows
private theorem box30328_28_gram608_run0_eq : (box30328_28_gram606_right.bind (run row30328Orientation.signs 18 0x807387b0b2a0a2b572b5b0a5b2a0a2b5a0b5b2a0b0a7a0b5b0a7a0b5b0a5ba75b075a075)) = box30328_28_gram608_run0 := by decide +kernel

private theorem box30328_28_gram608_run : box30328_28_gram606_right.bind (run row30328Orientation.signs 18 0x807387b0b2a0a2b572b5b0a5b2a0a2b5a0b5b2a0b0a7a0b5b0a7a0b5b0a5ba75b075a075) = box30328_28_gram608_run0 :=
  box30328_28_gram608_run0_eq

private def box30328_28_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram608_run0 0 0 0 5 (197871807443393) false).map Grid.toRows)
private def box30328_28_gram608_left : Option (Grid 12) := box30328_28_gram608_leftRows.map Grid.ofRows
private theorem box30328_28_gram608_left_eq : splitChild? row30328Orientation.signs box30328_28_gram608_run0 0 0 0 5 (197871807443393) false = box30328_28_gram608_left := by decide +kernel

private def box30328_28_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram608_run0 0 0 0 5 (197871807443393) true).map Grid.toRows)
private def box30328_28_gram608_right : Option (Grid 12) := box30328_28_gram608_rightRows.map Grid.ofRows
private theorem box30328_28_gram608_right_eq : splitChild? row30328Orientation.signs box30328_28_gram608_run0 0 0 0 5 (197871807443393) true = box30328_28_gram608_right := by decide +kernel

private def box30328_28_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram608_left.bind (run row30328Orientation.signs 32 0x82b68073805287b082a08670873082b68073805287b082a08670873082b68073805287b082a08670873082b6a2b58073805287b0b2a082a0867082b6a2b5a0b5b0a58073b052805287b0b2a082a0867082b6a2b5a0b58073b052805287b0b2a082a0867082b68073a853b052805287b082a0867082b6a2b58073805287b0b2a082a0867082b6a2b58073b052805287b0b2a082a0867082b6a2b5a0b5b0a58073b052805287b0b2a082a08670a370a8b782b6a2b5a0b5b0a58073a853b05287b0b2a08670a370a0b5b0a56072b05253707250))).map Grid.toRows)
private def box30328_28_gram609_run0 : Option (Grid 12) := box30328_28_gram609_run0Rows.map Grid.ofRows
private theorem box30328_28_gram609_run0_eq : (box30328_28_gram608_left.bind (run row30328Orientation.signs 32 0x82b68073805287b082a08670873082b68073805287b082a08670873082b68073805287b082a08670873082b6a2b58073805287b0b2a082a0867082b6a2b5a0b5b0a58073b052805287b0b2a082a0867082b6a2b5a0b58073b052805287b0b2a082a0867082b68073a853b052805287b082a0867082b6a2b58073805287b0b2a082a0867082b6a2b58073b052805287b0b2a082a0867082b6a2b5a0b5b0a58073b052805287b0b2a082a08670a370a8b782b6a2b5a0b5b0a58073a853b05287b0b2a08670a370a0b5b0a56072b05253707250)) = box30328_28_gram609_run0 := by decide +kernel

private def box30328_28_gram609_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram609_run0.bind (run row30328Orientation.signs 32 0x82b68073805287b082a08670873082b68073805287b082a08670873082b68073805287b082a08670873082b6a2b58073805287b0b2a082a0867082b6a2b5a0b5b0a58073b052805287b0b2a082a0867082b6a2b5a0b58073b052805287b0b2a082a0867082b68073a853b052805287b082a0867082b6a2b58073805287b0b2a082a0867082b6a2b58073b052805287b0b2a0))).map Grid.toRows)
private def box30328_28_gram609_run32 : Option (Grid 12) := box30328_28_gram609_run32Rows.map Grid.ofRows
private theorem box30328_28_gram609_run32_eq : (box30328_28_gram609_run0.bind (run row30328Orientation.signs 32 0x82b68073805287b082a08670873082b68073805287b082a08670873082b68073805287b082a08670873082b6a2b58073805287b0b2a082a0867082b6a2b5a0b5b0a58073b052805287b0b2a082a0867082b6a2b5a0b58073b052805287b0b2a082a0867082b68073a853b052805287b082a0867082b6a2b58073805287b0b2a082a0867082b6a2b58073b052805287b0b2a0)) = box30328_28_gram609_run32 := by decide +kernel

private def box30328_28_gram609_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram609_run32.bind (run row30328Orientation.signs 32 0x82b68073805287b082a08670873082b68073805287b082a08670873082b68073805287b082a08670873082b6a2b58073805287b0b2a082a0867082b6a2b5a0b5b0a58073b052805287b0b2a082a0867082b6))).map Grid.toRows)
private def box30328_28_gram609_run64 : Option (Grid 12) := box30328_28_gram609_run64Rows.map Grid.ofRows
private theorem box30328_28_gram609_run64_eq : (box30328_28_gram609_run32.bind (run row30328Orientation.signs 32 0x82b68073805287b082a08670873082b68073805287b082a08670873082b68073805287b082a08670873082b6a2b58073805287b0b2a082a0867082b6a2b5a0b5b0a58073b052805287b0b2a082a0867082b6)) = box30328_28_gram609_run64 := by decide +kernel

private def box30328_28_gram609_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram609_run64.bind (run row30328Orientation.signs 9 0x82b68073805287b082a08670873082b68073))).map Grid.toRows)
private def box30328_28_gram609_run96 : Option (Grid 12) := box30328_28_gram609_run96Rows.map Grid.ofRows
private theorem box30328_28_gram609_run96_eq : (box30328_28_gram609_run64.bind (run row30328Orientation.signs 9 0x82b68073805287b082a08670873082b68073)) = box30328_28_gram609_run96 := by decide +kernel

private theorem box30328_28_gram609_run : box30328_28_gram608_left.bind (run row30328Orientation.signs 105 0x82b68073805287b082a08670873082b68073805287b082a08670873082b68073805287b082a08670873082b6a2b58073805287b0b2a082a0867082b6a2b5a0b5b0a58073b052805287b0b2a082a0867082b6a2b5a0b58073b052805287b0b2a082a0867082b68073a853b052805287b082a0867082b6a2b58073805287b0b2a082a0867082b6a2b58073b052805287b0b2a082a0867082b6a2b5a0b5b0a58073b052805287b0b2a082a08670a370a8b782b6a2b5a0b5b0a58073a853b05287b0b2a08670a370a0b5b0a56072b05253707250) = box30328_28_gram609_run96 :=
  run_from_eq row30328Orientation.signs 32 73 0x82b68073805287b082a08670873082b68073805287b082a08670873082b68073805287b082a08670873082b6a2b58073805287b0b2a082a0867082b6a2b5a0b5b0a58073b052805287b0b2a082a0867082b6a2b5a0b58073b052805287b0b2a082a0867082b68073a853b052805287b082a0867082b6a2b58073805287b0b2a082a0867082b6a2b58073b052805287b0b2a082a0867082b6a2b5a0b5b0a58073b052805287b0b2a082a08670a370a8b782b6a2b5a0b5b0a58073a853b05287b0b2a08670a370a0b5b0a56072b05253707250 box30328_28_gram609_run0_eq (run_from_eq row30328Orientation.signs 32 41 0x82b68073805287b082a08670873082b68073805287b082a08670873082b68073805287b082a08670873082b6a2b58073805287b0b2a082a0867082b6a2b5a0b5b0a58073b052805287b0b2a082a0867082b6a2b5a0b58073b052805287b0b2a082a0867082b68073a853b052805287b082a0867082b6a2b58073805287b0b2a082a0867082b6a2b58073b052805287b0b2a0 box30328_28_gram609_run32_eq (run_from_eq row30328Orientation.signs 32 9 0x82b68073805287b082a08670873082b68073805287b082a08670873082b68073805287b082a08670873082b6a2b58073805287b0b2a082a0867082b6a2b5a0b5b0a58073b052805287b0b2a082a0867082b6 box30328_28_gram609_run64_eq (box30328_28_gram609_run96_eq)))

private def box30328_28_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram609_run96 0 0 0 7 (107688636678228) false).map Grid.toRows)
private def box30328_28_gram609_left : Option (Grid 12) := box30328_28_gram609_leftRows.map Grid.ofRows
private theorem box30328_28_gram609_left_eq : splitChild? row30328Orientation.signs box30328_28_gram609_run96 0 0 0 7 (107688636678228) false = box30328_28_gram609_left := by decide +kernel

private def box30328_28_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram609_run96 0 0 0 7 (107688636678228) true).map Grid.toRows)
private def box30328_28_gram609_right : Option (Grid 12) := box30328_28_gram609_rightRows.map Grid.ofRows
private theorem box30328_28_gram609_right_eq : splitChild? row30328Orientation.signs box30328_28_gram609_run96 0 0 0 7 (107688636678228) true = box30328_28_gram609_right := by decide +kernel

private def box30328_28_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram609_left.bind (run row30328Orientation.signs 20 0x8720827672858073805287b082a08670873082b68073a8536072805287b082a072a0867053708730))).map Grid.toRows)
private def box30328_28_gram610_run0 : Option (Grid 12) := box30328_28_gram610_run0Rows.map Grid.ofRows
private theorem box30328_28_gram610_run0_eq : (box30328_28_gram609_left.bind (run row30328Orientation.signs 20 0x8720827672858073805287b082a08670873082b68073a8536072805287b082a072a0867053708730)) = box30328_28_gram610_run0 := by decide +kernel

private theorem box30328_28_gram610_run : box30328_28_gram609_left.bind (run row30328Orientation.signs 20 0x8720827672858073805287b082a08670873082b68073a8536072805287b082a072a0867053708730) = box30328_28_gram610_run0 :=
  box30328_28_gram610_run0_eq

def box30328_28_gram610 : Tree 12 := .close 20 0x8720827672858073805287b082a08670873082b68073a8536072805287b082a072a0867053708730
private theorem box30328_28_gram610_checked : box30328_28_gram610.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram609_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram610_run (by decide +kernel)

private def box30328_28_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram609_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram611_run0 : Option (Grid 12) := box30328_28_gram611_run0Rows.map Grid.ofRows
private theorem box30328_28_gram611_run0_eq : (box30328_28_gram609_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram611_run0 := by decide +kernel

private theorem box30328_28_gram611_run : box30328_28_gram609_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram611_run0 :=
  box30328_28_gram611_run0_eq

def box30328_28_gram611 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram611_checked : box30328_28_gram611.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram609_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram611_run (by decide +kernel)

def box30328_28_gram609 : Tree 12 := .split 105 0x82b68073805287b082a08670873082b68073805287b082a08670873082b68073805287b082a08670873082b6a2b58073805287b0b2a082a0867082b6a2b5a0b5b0a58073b052805287b0b2a082a0867082b6a2b5a0b58073b052805287b0b2a082a0867082b68073a853b052805287b082a0867082b6a2b58073805287b0b2a082a0867082b6a2b58073b052805287b0b2a082a0867082b6a2b5a0b5b0a58073b052805287b0b2a082a08670a370a8b782b6a2b5a0b5b0a58073a853b05287b0b2a08670a370a0b5b0a56072b05253707250 0 7 (107688636678228) box30328_28_gram610 box30328_28_gram611
private theorem box30328_28_gram609_checked : box30328_28_gram609.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram608_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram609_run box30328_28_gram609_left_eq box30328_28_gram609_right_eq box30328_28_gram610_checked box30328_28_gram611_checked

private def box30328_28_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram608_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram612_run0 : Option (Grid 12) := box30328_28_gram612_run0Rows.map Grid.ofRows
private theorem box30328_28_gram612_run0_eq : (box30328_28_gram608_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram612_run0 := by decide +kernel

private theorem box30328_28_gram612_run : box30328_28_gram608_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram612_run0 :=
  box30328_28_gram612_run0_eq

def box30328_28_gram612 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram612_checked : box30328_28_gram612.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram608_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram612_run (by decide +kernel)

def box30328_28_gram608 : Tree 12 := .split 18 0x807387b0b2a0a2b572b5b0a5b2a0a2b5a0b5b2a0b0a7a0b5b0a7a0b5b0a5ba75b075a075 0 5 (197871807443393) box30328_28_gram609 box30328_28_gram612
private theorem box30328_28_gram608_checked : box30328_28_gram608.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram606_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram608_run box30328_28_gram608_left_eq box30328_28_gram608_right_eq box30328_28_gram609_checked box30328_28_gram612_checked

def box30328_28_gram606 : Tree 12 := .split 1 0xa073 5 7 (-148820689048518) box30328_28_gram607 box30328_28_gram608
theorem box30328_28_gram606_checked : box30328_28_gram606.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram580_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram606_run box30328_28_gram606_left_eq box30328_28_gram606_right_eq box30328_28_gram607_checked box30328_28_gram608_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
