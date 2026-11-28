module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box30.Bounds

/-! # Gram checks for row 30328 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_30_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram676_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_30_gram702_run0 : Option (Grid 12) := box30328_30_gram702_run0Rows.map Grid.ofRows
private theorem box30328_30_gram702_run0_eq : (box30328_30_gram676_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_30_gram702_run0 := by decide +kernel

private theorem box30328_30_gram702_run : box30328_30_gram676_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_30_gram702_run0 :=
  box30328_30_gram702_run0_eq

private def box30328_30_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram702_run0 0 0 5 7 (-150019060492472) false).map Grid.toRows)
private def box30328_30_gram702_left : Option (Grid 12) := box30328_30_gram702_leftRows.map Grid.ofRows
private theorem box30328_30_gram702_left_eq : splitChild? row30328Orientation.signs box30328_30_gram702_run0 0 0 5 7 (-150019060492472) false = box30328_30_gram702_left := by decide +kernel

private def box30328_30_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram702_run0 0 0 5 7 (-150019060492472) true).map Grid.toRows)
private def box30328_30_gram702_right : Option (Grid 12) := box30328_30_gram702_rightRows.map Grid.ofRows
private theorem box30328_30_gram702_right_eq : splitChild? row30328Orientation.signs box30328_30_gram702_run0 0 0 5 7 (-150019060492472) true = box30328_30_gram702_right := by decide +kernel

private def box30328_30_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram702_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram703_run0 : Option (Grid 12) := box30328_30_gram703_run0Rows.map Grid.ofRows
private theorem box30328_30_gram703_run0_eq : (box30328_30_gram702_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram703_run0 := by decide +kernel

private theorem box30328_30_gram703_run : box30328_30_gram702_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram703_run0 :=
  box30328_30_gram703_run0_eq

def box30328_30_gram703 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram703_checked : box30328_30_gram703.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram702_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram703_run (by decide +kernel)

private def box30328_30_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram702_right.bind (run row30328Orientation.signs 31 0x82a082b6a2b586a0b2a0a8b7a0b58073a853a672607287b0b0a7a2b572b5a0b5b0a5b2a0a370b0a7a2b5a0b5b0a5b2a0b0a7a0b5b0a5ba75b075a0755370))).map Grid.toRows)
private def box30328_30_gram704_run0 : Option (Grid 12) := box30328_30_gram704_run0Rows.map Grid.ofRows
private theorem box30328_30_gram704_run0_eq : (box30328_30_gram702_right.bind (run row30328Orientation.signs 31 0x82a082b6a2b586a0b2a0a8b7a0b58073a853a672607287b0b0a7a2b572b5a0b5b0a5b2a0a370b0a7a2b5a0b5b0a5b2a0b0a7a0b5b0a5ba75b075a0755370)) = box30328_30_gram704_run0 := by decide +kernel

private theorem box30328_30_gram704_run : box30328_30_gram702_right.bind (run row30328Orientation.signs 31 0x82a082b6a2b586a0b2a0a8b7a0b58073a853a672607287b0b0a7a2b572b5a0b5b0a5b2a0a370b0a7a2b5a0b5b0a5b2a0b0a7a0b5b0a5ba75b075a0755370) = box30328_30_gram704_run0 :=
  box30328_30_gram704_run0_eq

private def box30328_30_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram704_run0 0 0 0 5 (198286779212073) false).map Grid.toRows)
private def box30328_30_gram704_left : Option (Grid 12) := box30328_30_gram704_leftRows.map Grid.ofRows
private theorem box30328_30_gram704_left_eq : splitChild? row30328Orientation.signs box30328_30_gram704_run0 0 0 0 5 (198286779212073) false = box30328_30_gram704_left := by decide +kernel

private def box30328_30_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram704_run0 0 0 0 5 (198286779212073) true).map Grid.toRows)
private def box30328_30_gram704_right : Option (Grid 12) := box30328_30_gram704_rightRows.map Grid.ofRows
private theorem box30328_30_gram704_right_eq : splitChild? row30328Orientation.signs box30328_30_gram704_run0 0 0 0 5 (198286779212073) true = box30328_30_gram704_right := by decide +kernel

private def box30328_30_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram704_left.bind (run row30328Orientation.signs 32 0x80767685867587657083807365828052605287b082a0a85087308520652060b8a8b7658782b680738672805287b082a0873082b6a2b580738672805287b0b2a082a0873082b6a2b58073805287b0b2a082a08670873082b68073805287b086a082a0a0b5b0a5b075a853a672a37260728052537032707250))).map Grid.toRows)
private def box30328_30_gram705_run0 : Option (Grid 12) := box30328_30_gram705_run0Rows.map Grid.ofRows
private theorem box30328_30_gram705_run0_eq : (box30328_30_gram704_left.bind (run row30328Orientation.signs 32 0x80767685867587657083807365828052605287b082a0a85087308520652060b8a8b7658782b680738672805287b082a0873082b6a2b580738672805287b0b2a082a0873082b6a2b58073805287b0b2a082a08670873082b68073805287b086a082a0a0b5b0a5b075a853a672a37260728052537032707250)) = box30328_30_gram705_run0 := by decide +kernel

private def box30328_30_gram705_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram705_run0.bind (run row30328Orientation.signs 28 0x80767685867587657083807365828052605287b082a0a85087308520652060b8a8b7658782b680738672805287b082a0873082b6a2b58073))).map Grid.toRows)
private def box30328_30_gram705_run32 : Option (Grid 12) := box30328_30_gram705_run32Rows.map Grid.ofRows
private theorem box30328_30_gram705_run32_eq : (box30328_30_gram705_run0.bind (run row30328Orientation.signs 28 0x80767685867587657083807365828052605287b082a0a85087308520652060b8a8b7658782b680738672805287b082a0873082b6a2b58073)) = box30328_30_gram705_run32 := by decide +kernel

private theorem box30328_30_gram705_run : box30328_30_gram704_left.bind (run row30328Orientation.signs 60 0x80767685867587657083807365828052605287b082a0a85087308520652060b8a8b7658782b680738672805287b082a0873082b6a2b580738672805287b0b2a082a0873082b6a2b58073805287b0b2a082a08670873082b68073805287b086a082a0a0b5b0a5b075a853a672a37260728052537032707250) = box30328_30_gram705_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x80767685867587657083807365828052605287b082a0a85087308520652060b8a8b7658782b680738672805287b082a0873082b6a2b580738672805287b0b2a082a0873082b6a2b58073805287b0b2a082a08670873082b68073805287b086a082a0a0b5b0a5b075a853a672a37260728052537032707250 box30328_30_gram705_run0_eq (box30328_30_gram705_run32_eq)

def box30328_30_gram705 : Tree 12 := .close 60 0x80767685867587657083807365828052605287b082a0a85087308520652060b8a8b7658782b680738672805287b082a0873082b6a2b580738672805287b0b2a082a0873082b6a2b58073805287b0b2a082a08670873082b68073805287b086a082a0a0b5b0a5b075a853a672a37260728052537032707250
private theorem box30328_30_gram705_checked : box30328_30_gram705.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram704_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram705_run (by decide +kernel)

private def box30328_30_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram704_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram706_run0 : Option (Grid 12) := box30328_30_gram706_run0Rows.map Grid.ofRows
private theorem box30328_30_gram706_run0_eq : (box30328_30_gram704_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram706_run0 := by decide +kernel

private theorem box30328_30_gram706_run : box30328_30_gram704_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram706_run0 :=
  box30328_30_gram706_run0_eq

def box30328_30_gram706 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram706_checked : box30328_30_gram706.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram704_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram706_run (by decide +kernel)

def box30328_30_gram704 : Tree 12 := .split 31 0x82a082b6a2b586a0b2a0a8b7a0b58073a853a672607287b0b0a7a2b572b5a0b5b0a5b2a0a370b0a7a2b5a0b5b0a5b2a0b0a7a0b5b0a5ba75b075a0755370 0 5 (198286779212073) box30328_30_gram705 box30328_30_gram706
private theorem box30328_30_gram704_checked : box30328_30_gram704.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram702_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram704_run box30328_30_gram704_left_eq box30328_30_gram704_right_eq box30328_30_gram705_checked box30328_30_gram706_checked

def box30328_30_gram702 : Tree 12 := .split 1 0xa073 5 7 (-150019060492472) box30328_30_gram703 box30328_30_gram704
theorem box30328_30_gram702_checked : box30328_30_gram702.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram676_right = true :=
  Tree.checkToFrom_split_eq box30328_30_gram702_run box30328_30_gram702_left_eq box30328_30_gram702_right_eq box30328_30_gram703_checked box30328_30_gram704_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
