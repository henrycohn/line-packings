module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_31_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram673_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_31_gram703_run0 : Option (Grid 12) := box30328_31_gram703_run0Rows.map Grid.ofRows
private theorem box30328_31_gram703_run0_eq : (box30328_31_gram673_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_31_gram703_run0 := by decide +kernel

private theorem box30328_31_gram703_run : box30328_31_gram673_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_31_gram703_run0 :=
  box30328_31_gram703_run0_eq

private def box30328_31_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram703_run0 0 0 5 7 (-150627160340864) false).map Grid.toRows)
private def box30328_31_gram703_left : Option (Grid 12) := box30328_31_gram703_leftRows.map Grid.ofRows
private theorem box30328_31_gram703_left_eq : splitChild? row30328Orientation.signs box30328_31_gram703_run0 0 0 5 7 (-150627160340864) false = box30328_31_gram703_left := by decide +kernel

private def box30328_31_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram703_run0 0 0 5 7 (-150627160340864) true).map Grid.toRows)
private def box30328_31_gram703_right : Option (Grid 12) := box30328_31_gram703_rightRows.map Grid.ofRows
private theorem box30328_31_gram703_right_eq : splitChild? row30328Orientation.signs box30328_31_gram703_run0 0 0 5 7 (-150627160340864) true = box30328_31_gram703_right := by decide +kernel

private def box30328_31_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram703_left.bind (run row30328Orientation.signs 6 0x72b5b2a0a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_31_gram704_run0 : Option (Grid 12) := box30328_31_gram704_run0Rows.map Grid.ofRows
private theorem box30328_31_gram704_run0_eq : (box30328_31_gram703_left.bind (run row30328Orientation.signs 6 0x72b5b2a0a0b5b0a5ba75b075)) = box30328_31_gram704_run0 := by decide +kernel

private theorem box30328_31_gram704_run : box30328_31_gram703_left.bind (run row30328Orientation.signs 6 0x72b5b2a0a0b5b0a5ba75b075) = box30328_31_gram704_run0 :=
  box30328_31_gram704_run0_eq

private def box30328_31_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram704_run0 0 0 0 5 (176085216364166) false).map Grid.toRows)
private def box30328_31_gram704_left : Option (Grid 12) := box30328_31_gram704_leftRows.map Grid.ofRows
private theorem box30328_31_gram704_left_eq : splitChild? row30328Orientation.signs box30328_31_gram704_run0 0 0 0 5 (176085216364166) false = box30328_31_gram704_left := by decide +kernel

private def box30328_31_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram704_run0 0 0 0 5 (176085216364166) true).map Grid.toRows)
private def box30328_31_gram704_right : Option (Grid 12) := box30328_31_gram704_rightRows.map Grid.ofRows
private theorem box30328_31_gram704_right_eq : splitChild? row30328Orientation.signs box30328_31_gram704_run0 0 0 0 5 (176085216364166) true = box30328_31_gram704_right := by decide +kernel

private def box30328_31_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram704_left.bind (run row30328Orientation.signs 9 0xa1b0b2a0a0b5b052b2a06372b05232702150))).map Grid.toRows)
private def box30328_31_gram705_run0 : Option (Grid 12) := box30328_31_gram705_run0Rows.map Grid.ofRows
private theorem box30328_31_gram705_run0_eq : (box30328_31_gram704_left.bind (run row30328Orientation.signs 9 0xa1b0b2a0a0b5b052b2a06372b05232702150)) = box30328_31_gram705_run0 := by decide +kernel

private theorem box30328_31_gram705_run : box30328_31_gram704_left.bind (run row30328Orientation.signs 9 0xa1b0b2a0a0b5b052b2a06372b05232702150) = box30328_31_gram705_run0 :=
  box30328_31_gram705_run0_eq

private def box30328_31_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram705_run0 0 0 0 7 (108857933793623) false).map Grid.toRows)
private def box30328_31_gram705_left : Option (Grid 12) := box30328_31_gram705_leftRows.map Grid.ofRows
private theorem box30328_31_gram705_left_eq : splitChild? row30328Orientation.signs box30328_31_gram705_run0 0 0 0 7 (108857933793623) false = box30328_31_gram705_left := by decide +kernel

private def box30328_31_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram705_run0 0 0 0 7 (108857933793623) true).map Grid.toRows)
private def box30328_31_gram705_right : Option (Grid 12) := box30328_31_gram705_rightRows.map Grid.ofRows
private theorem box30328_31_gram705_right_eq : splitChild? row30328Orientation.signs box30328_31_gram705_run0 0 0 0 7 (108857933793623) true = box30328_31_gram705_right := by decide +kernel

private def box30328_31_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram705_left.bind (run row30328Orientation.signs 3 0x637060727250))).map Grid.toRows)
private def box30328_31_gram706_run0 : Option (Grid 12) := box30328_31_gram706_run0Rows.map Grid.ofRows
private theorem box30328_31_gram706_run0_eq : (box30328_31_gram705_left.bind (run row30328Orientation.signs 3 0x637060727250)) = box30328_31_gram706_run0 := by decide +kernel

private theorem box30328_31_gram706_run : box30328_31_gram705_left.bind (run row30328Orientation.signs 3 0x637060727250) = box30328_31_gram706_run0 :=
  box30328_31_gram706_run0_eq

private def box30328_31_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram706_run0 0 0 5 7 (-160472443225627) false).map Grid.toRows)
private def box30328_31_gram706_left : Option (Grid 12) := box30328_31_gram706_leftRows.map Grid.ofRows
private theorem box30328_31_gram706_left_eq : splitChild? row30328Orientation.signs box30328_31_gram706_run0 0 0 5 7 (-160472443225627) false = box30328_31_gram706_left := by decide +kernel

private def box30328_31_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram706_run0 0 0 5 7 (-160472443225627) true).map Grid.toRows)
private def box30328_31_gram706_right : Option (Grid 12) := box30328_31_gram706_rightRows.map Grid.ofRows
private theorem box30328_31_gram706_right_eq : splitChild? row30328Orientation.signs box30328_31_gram706_run0 0 0 5 7 (-160472443225627) true = box30328_31_gram706_right := by decide +kernel

private def box30328_31_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram706_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram707_run0 : Option (Grid 12) := box30328_31_gram707_run0Rows.map Grid.ofRows
private theorem box30328_31_gram707_run0_eq : (box30328_31_gram706_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram707_run0 := by decide +kernel

private theorem box30328_31_gram707_run : box30328_31_gram706_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram707_run0 :=
  box30328_31_gram707_run0_eq

def box30328_31_gram707 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram707_checked : box30328_31_gram707.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram706_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram707_run (by decide +kernel)

private def box30328_31_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram706_right.bind (run row30328Orientation.signs 32 0x60736052653232a063b8a3b76587b387a2b5a05187b086b0a1b086708730b1a5b0a5807365a2b0528052a05187b0a1b0b2a082a082b6a2b5a0b5b0a58073b0528052a05187b0a1b0b2a08670873082b6a2b5a0b5b1a5b0a58673b0528052a051a1b0b2a063b882b6a2b586a06370b310a0b5b1a5b0a5a8538253a67231726072b052a051a1b0b2a082a0a3703270a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba7586738073a85387535370))).map Grid.toRows)
private def box30328_31_gram708_run0 : Option (Grid 12) := box30328_31_gram708_run0Rows.map Grid.ofRows
private theorem box30328_31_gram708_run0_eq : (box30328_31_gram706_right.bind (run row30328Orientation.signs 32 0x60736052653232a063b8a3b76587b387a2b5a05187b086b0a1b086708730b1a5b0a5807365a2b0528052a05187b0a1b0b2a082a082b6a2b5a0b5b0a58073b0528052a05187b0a1b0b2a08670873082b6a2b5a0b5b1a5b0a58673b0528052a051a1b0b2a063b882b6a2b586a06370b310a0b5b1a5b0a5a8538253a67231726072b052a051a1b0b2a082a0a3703270a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba7586738073a85387535370)) = box30328_31_gram708_run0 := by decide +kernel

private def box30328_31_gram708_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram708_run0.bind (run row30328Orientation.signs 32 0x60736052653232a063b8a3b76587b387a2b5a05187b086b0a1b086708730b1a5b0a5807365a2b0528052a05187b0a1b0b2a082a082b6a2b5a0b5b0a58073b0528052a05187b0a1b0b2a08670873082b6a2b5a0b5b1a5b0a58673b0528052a051a1b0b2a063b882b6a2b586a0))).map Grid.toRows)
private def box30328_31_gram708_run32 : Option (Grid 12) := box30328_31_gram708_run32Rows.map Grid.ofRows
private theorem box30328_31_gram708_run32_eq : (box30328_31_gram708_run0.bind (run row30328Orientation.signs 32 0x60736052653232a063b8a3b76587b387a2b5a05187b086b0a1b086708730b1a5b0a5807365a2b0528052a05187b0a1b0b2a082a082b6a2b5a0b5b0a58073b0528052a05187b0a1b0b2a08670873082b6a2b5a0b5b1a5b0a58673b0528052a051a1b0b2a063b882b6a2b586a0)) = box30328_31_gram708_run32 := by decide +kernel

private def box30328_31_gram708_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram708_run32.bind (run row30328Orientation.signs 22 0x60736052653232a063b8a3b76587b387a2b5a05187b086b0a1b086708730b1a5b0a5807365a2b0528052a051))).map Grid.toRows)
private def box30328_31_gram708_run64 : Option (Grid 12) := box30328_31_gram708_run64Rows.map Grid.ofRows
private theorem box30328_31_gram708_run64_eq : (box30328_31_gram708_run32.bind (run row30328Orientation.signs 22 0x60736052653232a063b8a3b76587b387a2b5a05187b086b0a1b086708730b1a5b0a5807365a2b0528052a051)) = box30328_31_gram708_run64 := by decide +kernel

private theorem box30328_31_gram708_run : box30328_31_gram706_right.bind (run row30328Orientation.signs 86 0x60736052653232a063b8a3b76587b387a2b5a05187b086b0a1b086708730b1a5b0a5807365a2b0528052a05187b0a1b0b2a082a082b6a2b5a0b5b0a58073b0528052a05187b0a1b0b2a08670873082b6a2b5a0b5b1a5b0a58673b0528052a051a1b0b2a063b882b6a2b586a06370b310a0b5b1a5b0a5a8538253a67231726072b052a051a1b0b2a082a0a3703270a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba7586738073a85387535370) = box30328_31_gram708_run64 :=
  run_from_eq row30328Orientation.signs 32 54 0x60736052653232a063b8a3b76587b387a2b5a05187b086b0a1b086708730b1a5b0a5807365a2b0528052a05187b0a1b0b2a082a082b6a2b5a0b5b0a58073b0528052a05187b0a1b0b2a08670873082b6a2b5a0b5b1a5b0a58673b0528052a051a1b0b2a063b882b6a2b586a06370b310a0b5b1a5b0a5a8538253a67231726072b052a051a1b0b2a082a0a3703270a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba7586738073a85387535370 box30328_31_gram708_run0_eq (run_from_eq row30328Orientation.signs 32 22 0x60736052653232a063b8a3b76587b387a2b5a05187b086b0a1b086708730b1a5b0a5807365a2b0528052a05187b0a1b0b2a082a082b6a2b5a0b5b0a58073b0528052a05187b0a1b0b2a08670873082b6a2b5a0b5b1a5b0a58673b0528052a051a1b0b2a063b882b6a2b586a0 box30328_31_gram708_run32_eq (box30328_31_gram708_run64_eq))

def box30328_31_gram708 : Tree 12 := .close 86 0x60736052653232a063b8a3b76587b387a2b5a05187b086b0a1b086708730b1a5b0a5807365a2b0528052a05187b0a1b0b2a082a082b6a2b5a0b5b0a58073b0528052a05187b0a1b0b2a08670873082b6a2b5a0b5b1a5b0a58673b0528052a051a1b0b2a063b882b6a2b586a06370b310a0b5b1a5b0a5a8538253a67231726072b052a051a1b0b2a082a0a3703270a8b7b3a782b6a2b572b5a0b5b1a571a5b0a5ba7586738073a85387535370
private theorem box30328_31_gram708_checked : box30328_31_gram708.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram706_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram708_run (by decide +kernel)

def box30328_31_gram706 : Tree 12 := .split 3 0x637060727250 5 7 (-160472443225627) box30328_31_gram707 box30328_31_gram708
private theorem box30328_31_gram706_checked : box30328_31_gram706.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram705_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram706_run box30328_31_gram706_left_eq box30328_31_gram706_right_eq box30328_31_gram707_checked box30328_31_gram708_checked

private def box30328_31_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram705_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram709_run0 : Option (Grid 12) := box30328_31_gram709_run0Rows.map Grid.ofRows
private theorem box30328_31_gram709_run0_eq : (box30328_31_gram705_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram709_run0 := by decide +kernel

private theorem box30328_31_gram709_run : box30328_31_gram705_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram709_run0 :=
  box30328_31_gram709_run0_eq

def box30328_31_gram709 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram709_checked : box30328_31_gram709.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram705_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram709_run (by decide +kernel)

def box30328_31_gram705 : Tree 12 := .split 9 0xa1b0b2a0a0b5b052b2a06372b05232702150 0 7 (108857933793623) box30328_31_gram706 box30328_31_gram709
private theorem box30328_31_gram705_checked : box30328_31_gram705.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram704_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram705_run box30328_31_gram705_left_eq box30328_31_gram705_right_eq box30328_31_gram706_checked box30328_31_gram709_checked

private def box30328_31_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram704_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram710_run0 : Option (Grid 12) := box30328_31_gram710_run0Rows.map Grid.ofRows
private theorem box30328_31_gram710_run0_eq : (box30328_31_gram704_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram710_run0 := by decide +kernel

private theorem box30328_31_gram710_run : box30328_31_gram704_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram710_run0 :=
  box30328_31_gram710_run0_eq

def box30328_31_gram710 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram710_checked : box30328_31_gram710.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram704_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram710_run (by decide +kernel)

def box30328_31_gram704 : Tree 12 := .split 6 0x72b5b2a0a0b5b0a5ba75b075 0 5 (176085216364166) box30328_31_gram705 box30328_31_gram710
private theorem box30328_31_gram704_checked : box30328_31_gram704.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram703_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram704_run box30328_31_gram704_left_eq box30328_31_gram704_right_eq box30328_31_gram705_checked box30328_31_gram710_checked

private def box30328_31_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram703_right.bind (run row30328Orientation.signs 3 0xb0a7a0b5ba75))).map Grid.toRows)
private def box30328_31_gram711_run0 : Option (Grid 12) := box30328_31_gram711_run0Rows.map Grid.ofRows
private theorem box30328_31_gram711_run0_eq : (box30328_31_gram703_right.bind (run row30328Orientation.signs 3 0xb0a7a0b5ba75)) = box30328_31_gram711_run0 := by decide +kernel

private theorem box30328_31_gram711_run : box30328_31_gram703_right.bind (run row30328Orientation.signs 3 0xb0a7a0b5ba75) = box30328_31_gram711_run0 :=
  box30328_31_gram711_run0_eq

private def box30328_31_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram711_run0 0 0 0 5 (176085216364166) false).map Grid.toRows)
private def box30328_31_gram711_left : Option (Grid 12) := box30328_31_gram711_leftRows.map Grid.ofRows
private theorem box30328_31_gram711_left_eq : splitChild? row30328Orientation.signs box30328_31_gram711_run0 0 0 0 5 (176085216364166) false = box30328_31_gram711_left := by decide +kernel

private def box30328_31_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram711_run0 0 0 0 5 (176085216364166) true).map Grid.toRows)
private def box30328_31_gram711_right : Option (Grid 12) := box30328_31_gram711_rightRows.map Grid.ofRows
private theorem box30328_31_gram711_right_eq : splitChild? row30328Orientation.signs box30328_31_gram711_run0 0 0 0 5 (176085216364166) true = box30328_31_gram711_right := by decide +kernel

private def box30328_31_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram711_left.bind (run row30328Orientation.signs 6 0x72b5b2a0a0b5b0a572a02150))).map Grid.toRows)
private def box30328_31_gram712_run0 : Option (Grid 12) := box30328_31_gram712_run0Rows.map Grid.ofRows
private theorem box30328_31_gram712_run0_eq : (box30328_31_gram711_left.bind (run row30328Orientation.signs 6 0x72b5b2a0a0b5b0a572a02150)) = box30328_31_gram712_run0 := by decide +kernel

private theorem box30328_31_gram712_run : box30328_31_gram711_left.bind (run row30328Orientation.signs 6 0x72b5b2a0a0b5b0a572a02150) = box30328_31_gram712_run0 :=
  box30328_31_gram712_run0_eq

private def box30328_31_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram712_run0 0 0 0 7 (108857933793623) false).map Grid.toRows)
private def box30328_31_gram712_left : Option (Grid 12) := box30328_31_gram712_leftRows.map Grid.ofRows
private theorem box30328_31_gram712_left_eq : splitChild? row30328Orientation.signs box30328_31_gram712_run0 0 0 0 7 (108857933793623) false = box30328_31_gram712_left := by decide +kernel

private def box30328_31_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram712_run0 0 0 0 7 (108857933793623) true).map Grid.toRows)
private def box30328_31_gram712_right : Option (Grid 12) := box30328_31_gram712_rightRows.map Grid.ofRows
private theorem box30328_31_gram712_right_eq : splitChild? row30328Orientation.signs box30328_31_gram712_run0 0 0 0 7 (108857933793623) true = box30328_31_gram712_right := by decide +kernel

private def box30328_31_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram712_left.bind (run row30328Orientation.signs 5 0xa0b56372b05272a03270))).map Grid.toRows)
private def box30328_31_gram713_run0 : Option (Grid 12) := box30328_31_gram713_run0Rows.map Grid.ofRows
private theorem box30328_31_gram713_run0_eq : (box30328_31_gram712_left.bind (run row30328Orientation.signs 5 0xa0b56372b05272a03270)) = box30328_31_gram713_run0 := by decide +kernel

private theorem box30328_31_gram713_run : box30328_31_gram712_left.bind (run row30328Orientation.signs 5 0xa0b56372b05272a03270) = box30328_31_gram713_run0 :=
  box30328_31_gram713_run0_eq

private def box30328_31_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram713_run0 0 0 5 7 (-140781877456101) false).map Grid.toRows)
private def box30328_31_gram713_left : Option (Grid 12) := box30328_31_gram713_leftRows.map Grid.ofRows
private theorem box30328_31_gram713_left_eq : splitChild? row30328Orientation.signs box30328_31_gram713_run0 0 0 5 7 (-140781877456101) false = box30328_31_gram713_left := by decide +kernel

private def box30328_31_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram713_run0 0 0 5 7 (-140781877456101) true).map Grid.toRows)
private def box30328_31_gram713_right : Option (Grid 12) := box30328_31_gram713_rightRows.map Grid.ofRows
private theorem box30328_31_gram713_right_eq : splitChild? row30328Orientation.signs box30328_31_gram713_run0 0 0 5 7 (-140781877456101) true = box30328_31_gram713_right := by decide +kernel

private def box30328_31_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram713_left.bind (run row30328Orientation.signs 32 0x63b831726072b052a051a1b0b2a072a03270b310a2b5a0b5b1a5b0a586733172b052a05187b0a1b0b2a072a063b8a2b5b1a5b0a586738073a1b063703270b310b3a7a0b5b1a563a231726072b052a05187b0a1b071b0b2a072a03270a2b572b5a0b5b1a571a58073b05287b0a1b0b2a0a8b7a2b5a0b5b0a5ba75b052b2a072a0))).map Grid.toRows)
private def box30328_31_gram714_run0 : Option (Grid 12) := box30328_31_gram714_run0Rows.map Grid.ofRows
private theorem box30328_31_gram714_run0_eq : (box30328_31_gram713_left.bind (run row30328Orientation.signs 32 0x63b831726072b052a051a1b0b2a072a03270b310a2b5a0b5b1a5b0a586733172b052a05187b0a1b0b2a072a063b8a2b5b1a5b0a586738073a1b063703270b310b3a7a0b5b1a563a231726072b052a05187b0a1b071b0b2a072a03270a2b572b5a0b5b1a571a58073b05287b0a1b0b2a0a8b7a2b5a0b5b0a5ba75b052b2a072a0)) = box30328_31_gram714_run0 := by decide +kernel

private def box30328_31_gram714_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram714_run0.bind (run row30328Orientation.signs 32 0x63b831726072b052a051a1b0b2a072a03270b310a2b5a0b5b1a5b0a586733172b052a05187b0a1b0b2a072a063b8a2b5b1a5b0a586738073a1b063703270b310))).map Grid.toRows)
private def box30328_31_gram714_run32 : Option (Grid 12) := box30328_31_gram714_run32Rows.map Grid.ofRows
private theorem box30328_31_gram714_run32_eq : (box30328_31_gram714_run0.bind (run row30328Orientation.signs 32 0x63b831726072b052a051a1b0b2a072a03270b310a2b5a0b5b1a5b0a586733172b052a05187b0a1b0b2a072a063b8a2b5b1a5b0a586738073a1b063703270b310)) = box30328_31_gram714_run32 := by decide +kernel

private theorem box30328_31_gram714_run : box30328_31_gram713_left.bind (run row30328Orientation.signs 64 0x63b831726072b052a051a1b0b2a072a03270b310a2b5a0b5b1a5b0a586733172b052a05187b0a1b0b2a072a063b8a2b5b1a5b0a586738073a1b063703270b310b3a7a0b5b1a563a231726072b052a05187b0a1b071b0b2a072a03270a2b572b5a0b5b1a571a58073b05287b0a1b0b2a0a8b7a2b5a0b5b0a5ba75b052b2a072a0) = box30328_31_gram714_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x63b831726072b052a051a1b0b2a072a03270b310a2b5a0b5b1a5b0a586733172b052a05187b0a1b0b2a072a063b8a2b5b1a5b0a586738073a1b063703270b310b3a7a0b5b1a563a231726072b052a05187b0a1b071b0b2a072a03270a2b572b5a0b5b1a571a58073b05287b0a1b0b2a0a8b7a2b5a0b5b0a5ba75b052b2a072a0 box30328_31_gram714_run0_eq (box30328_31_gram714_run32_eq)

private def box30328_31_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram714_run32 0 0 0 5 (170482942816621) false).map Grid.toRows)
private def box30328_31_gram714_left : Option (Grid 12) := box30328_31_gram714_leftRows.map Grid.ofRows
private theorem box30328_31_gram714_left_eq : splitChild? row30328Orientation.signs box30328_31_gram714_run32 0 0 0 5 (170482942816621) false = box30328_31_gram714_left := by decide +kernel

private def box30328_31_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram714_run32 0 0 0 5 (170482942816621) true).map Grid.toRows)
private def box30328_31_gram714_right : Option (Grid 12) := box30328_31_gram714_rightRows.map Grid.ofRows
private theorem box30328_31_gram714_right_eq : splitChild? row30328Orientation.signs box30328_31_gram714_run32 0 0 0 5 (170482942816621) true = box30328_31_gram714_right := by decide +kernel

private def box30328_31_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram714_left.bind (run row30328Orientation.signs 32 0x6052652065878765607387326532873063b882b680b686738073875382536572607282a072a06370b3105310321063b882b6a2b5a0b5b1a5b0a586738073a853b052a05187b0a1b0b2a031707120a0b5b0a53172b052a0512150b3105310))).map Grid.toRows)
private def box30328_31_gram715_run0 : Option (Grid 12) := box30328_31_gram715_run0Rows.map Grid.ofRows
private theorem box30328_31_gram715_run0_eq : (box30328_31_gram714_left.bind (run row30328Orientation.signs 32 0x6052652065878765607387326532873063b882b680b686738073875382536572607282a072a06370b3105310321063b882b6a2b5a0b5b1a5b0a586738073a853b052a05187b0a1b0b2a031707120a0b5b0a53172b052a0512150b3105310)) = box30328_31_gram715_run0 := by decide +kernel

private def box30328_31_gram715_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram715_run0.bind (run row30328Orientation.signs 15 0x6052652065878765607387326532873063b882b680b68673807387538253))).map Grid.toRows)
private def box30328_31_gram715_run32 : Option (Grid 12) := box30328_31_gram715_run32Rows.map Grid.ofRows
private theorem box30328_31_gram715_run32_eq : (box30328_31_gram715_run0.bind (run row30328Orientation.signs 15 0x6052652065878765607387326532873063b882b680b68673807387538253)) = box30328_31_gram715_run32 := by decide +kernel

private theorem box30328_31_gram715_run : box30328_31_gram714_left.bind (run row30328Orientation.signs 47 0x6052652065878765607387326532873063b882b680b686738073875382536572607282a072a06370b3105310321063b882b6a2b5a0b5b1a5b0a586738073a853b052a05187b0a1b0b2a031707120a0b5b0a53172b052a0512150b3105310) = box30328_31_gram715_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x6052652065878765607387326532873063b882b680b686738073875382536572607282a072a06370b3105310321063b882b6a2b5a0b5b1a5b0a586738073a853b052a05187b0a1b0b2a031707120a0b5b0a53172b052a0512150b3105310 box30328_31_gram715_run0_eq (box30328_31_gram715_run32_eq)

def box30328_31_gram715 : Tree 12 := .close 47 0x6052652065878765607387326532873063b882b680b686738073875382536572607282a072a06370b3105310321063b882b6a2b5a0b5b1a5b0a586738073a853b052a05187b0a1b0b2a031707120a0b5b0a53172b052a0512150b3105310
private theorem box30328_31_gram715_checked : box30328_31_gram715.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram714_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram715_run (by decide +kernel)

private def box30328_31_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram714_right.bind (run row30328Orientation.signs 32 0x765353828532653263b882b6b3a58675825365726532b3708730b3105310321063b8b1a5b0a58673807365a2b0528052a05187b0a1b0b2a082a072a063703170b31063b8a8b782b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a0637032707120b310721063b8a8b782b6a2b5a0b5b1a5b0a586738073a8538753a37231726072a1b0b2a072a06370537032702150b310))).map Grid.toRows)
private def box30328_31_gram716_run0 : Option (Grid 12) := box30328_31_gram716_run0Rows.map Grid.ofRows
private theorem box30328_31_gram716_run0_eq : (box30328_31_gram714_right.bind (run row30328Orientation.signs 32 0x765353828532653263b882b6b3a58675825365726532b3708730b3105310321063b8b1a5b0a58673807365a2b0528052a05187b0a1b0b2a082a072a063703170b31063b8a8b782b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a0637032707120b310721063b8a8b782b6a2b5a0b5b1a5b0a586738073a8538753a37231726072a1b0b2a072a06370537032702150b310)) = box30328_31_gram716_run0 := by decide +kernel

private def box30328_31_gram716_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram716_run0.bind (run row30328Orientation.signs 32 0x765353828532653263b882b6b3a58675825365726532b3708730b3105310321063b8b1a5b0a58673807365a2b0528052a05187b0a1b0b2a082a072a063703170b31063b8a8b782b6a2b5a0b5b1a5b0a58673807331726072b0528052))).map Grid.toRows)
private def box30328_31_gram716_run32 : Option (Grid 12) := box30328_31_gram716_run32Rows.map Grid.ofRows
private theorem box30328_31_gram716_run32_eq : (box30328_31_gram716_run0.bind (run row30328Orientation.signs 32 0x765353828532653263b882b6b3a58675825365726532b3708730b3105310321063b8b1a5b0a58673807365a2b0528052a05187b0a1b0b2a082a072a063703170b31063b8a8b782b6a2b5a0b5b1a5b0a58673807331726072b0528052)) = box30328_31_gram716_run32 := by decide +kernel

private def box30328_31_gram716_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram716_run32.bind (run row30328Orientation.signs 14 0x765353828532653263b882b6b3a58675825365726532b3708730b310))).map Grid.toRows)
private def box30328_31_gram716_run64 : Option (Grid 12) := box30328_31_gram716_run64Rows.map Grid.ofRows
private theorem box30328_31_gram716_run64_eq : (box30328_31_gram716_run32.bind (run row30328Orientation.signs 14 0x765353828532653263b882b6b3a58675825365726532b3708730b310)) = box30328_31_gram716_run64 := by decide +kernel

private theorem box30328_31_gram716_run : box30328_31_gram714_right.bind (run row30328Orientation.signs 78 0x765353828532653263b882b6b3a58675825365726532b3708730b3105310321063b8b1a5b0a58673807365a2b0528052a05187b0a1b0b2a082a072a063703170b31063b8a8b782b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a0637032707120b310721063b8a8b782b6a2b5a0b5b1a5b0a586738073a8538753a37231726072a1b0b2a072a06370537032702150b310) = box30328_31_gram716_run64 :=
  run_from_eq row30328Orientation.signs 32 46 0x765353828532653263b882b6b3a58675825365726532b3708730b3105310321063b8b1a5b0a58673807365a2b0528052a05187b0a1b0b2a082a072a063703170b31063b8a8b782b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a0637032707120b310721063b8a8b782b6a2b5a0b5b1a5b0a586738073a8538753a37231726072a1b0b2a072a06370537032702150b310 box30328_31_gram716_run0_eq (run_from_eq row30328Orientation.signs 32 14 0x765353828532653263b882b6b3a58675825365726532b3708730b3105310321063b8b1a5b0a58673807365a2b0528052a05187b0a1b0b2a082a072a063703170b31063b8a8b782b6a2b5a0b5b1a5b0a58673807331726072b0528052 box30328_31_gram716_run32_eq (box30328_31_gram716_run64_eq))

def box30328_31_gram716 : Tree 12 := .close 78 0x765353828532653263b882b6b3a58675825365726532b3708730b3105310321063b8b1a5b0a58673807365a2b0528052a05187b0a1b0b2a082a072a063703170b31063b8a8b782b6a2b5a0b5b1a5b0a58673807331726072b0528052a05187b0a1b0b2a082a0637032707120b310721063b8a8b782b6a2b5a0b5b1a5b0a586738073a8538753a37231726072a1b0b2a072a06370537032702150b310
private theorem box30328_31_gram716_checked : box30328_31_gram716.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram714_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram716_run (by decide +kernel)

def box30328_31_gram714 : Tree 12 := .split 64 0x63b831726072b052a051a1b0b2a072a03270b310a2b5a0b5b1a5b0a586733172b052a05187b0a1b0b2a072a063b8a2b5b1a5b0a586738073a1b063703270b310b3a7a0b5b1a563a231726072b052a05187b0a1b071b0b2a072a03270a2b572b5a0b5b1a571a58073b05287b0a1b0b2a0a8b7a2b5a0b5b0a5ba75b052b2a072a0 0 5 (170482942816621) box30328_31_gram715 box30328_31_gram716
private theorem box30328_31_gram714_checked : box30328_31_gram714.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram713_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram714_run box30328_31_gram714_left_eq box30328_31_gram714_right_eq box30328_31_gram715_checked box30328_31_gram716_checked

private def box30328_31_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram713_right.bind (run row30328Orientation.signs 32 0x875282a0726087307620a8b782b6807360738653805263b882b6876582a38273a8538653a3726532b3105310321063b8867363703170b31063b8a2b5b1a5b275a1758765657231726072b07171b072a0b3103172a072b052b071a0513270a2b5b1a571a58675b275a17572a0a1207120a2b572b5a0b571a5b052a1b0a8b765b765a7b3a7b2a6ba75a672))).map Grid.toRows)
private def box30328_31_gram717_run0 : Option (Grid 12) := box30328_31_gram717_run0Rows.map Grid.ofRows
private theorem box30328_31_gram717_run0_eq : (box30328_31_gram713_right.bind (run row30328Orientation.signs 32 0x875282a0726087307620a8b782b6807360738653805263b882b6876582a38273a8538653a3726532b3105310321063b8867363703170b31063b8a2b5b1a5b275a1758765657231726072b07171b072a0b3103172a072b052b071a0513270a2b5b1a571a58675b275a17572a0a1207120a2b572b5a0b571a5b052a1b0a8b765b765a7b3a7b2a6ba75a672)) = box30328_31_gram717_run0 := by decide +kernel

private def box30328_31_gram717_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram717_run0.bind (run row30328Orientation.signs 32 0x875282a0726087307620a8b782b6807360738653805263b882b6876582a38273a8538653a3726532b3105310321063b8867363703170b31063b8a2b5b1a5b275a1758765657231726072))).map Grid.toRows)
private def box30328_31_gram717_run32 : Option (Grid 12) := box30328_31_gram717_run32Rows.map Grid.ofRows
private theorem box30328_31_gram717_run32_eq : (box30328_31_gram717_run0.bind (run row30328Orientation.signs 32 0x875282a0726087307620a8b782b6807360738653805263b882b6876582a38273a8538653a3726532b3105310321063b8867363703170b31063b8a2b5b1a5b275a1758765657231726072)) = box30328_31_gram717_run32 := by decide +kernel

private def box30328_31_gram717_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram717_run32.bind (run row30328Orientation.signs 5 0x875282a0726087307620))).map Grid.toRows)
private def box30328_31_gram717_run64 : Option (Grid 12) := box30328_31_gram717_run64Rows.map Grid.ofRows
private theorem box30328_31_gram717_run64_eq : (box30328_31_gram717_run32.bind (run row30328Orientation.signs 5 0x875282a0726087307620)) = box30328_31_gram717_run64 := by decide +kernel

private theorem box30328_31_gram717_run : box30328_31_gram713_right.bind (run row30328Orientation.signs 69 0x875282a0726087307620a8b782b6807360738653805263b882b6876582a38273a8538653a3726532b3105310321063b8867363703170b31063b8a2b5b1a5b275a1758765657231726072b07171b072a0b3103172a072b052b071a0513270a2b5b1a571a58675b275a17572a0a1207120a2b572b5a0b571a5b052a1b0a8b765b765a7b3a7b2a6ba75a672) = box30328_31_gram717_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x875282a0726087307620a8b782b6807360738653805263b882b6876582a38273a8538653a3726532b3105310321063b8867363703170b31063b8a2b5b1a5b275a1758765657231726072b07171b072a0b3103172a072b052b071a0513270a2b5b1a571a58675b275a17572a0a1207120a2b572b5a0b571a5b052a1b0a8b765b765a7b3a7b2a6ba75a672 box30328_31_gram717_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x875282a0726087307620a8b782b6807360738653805263b882b6876582a38273a8538653a3726532b3105310321063b8867363703170b31063b8a2b5b1a5b275a1758765657231726072 box30328_31_gram717_run32_eq (box30328_31_gram717_run64_eq))

def box30328_31_gram717 : Tree 12 := .close 69 0x875282a0726087307620a8b782b6807360738653805263b882b6876582a38273a8538653a3726532b3105310321063b8867363703170b31063b8a2b5b1a5b275a1758765657231726072b07171b072a0b3103172a072b052b071a0513270a2b5b1a571a58675b275a17572a0a1207120a2b572b5a0b571a5b052a1b0a8b765b765a7b3a7b2a6ba75a672
private theorem box30328_31_gram717_checked : box30328_31_gram717.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram713_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram717_run (by decide +kernel)

def box30328_31_gram713 : Tree 12 := .split 5 0xa0b56372b05272a03270 5 7 (-140781877456101) box30328_31_gram714 box30328_31_gram717
private theorem box30328_31_gram713_checked : box30328_31_gram713.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram712_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram713_run box30328_31_gram713_left_eq box30328_31_gram713_right_eq box30328_31_gram714_checked box30328_31_gram717_checked

private def box30328_31_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram712_right.bind (run row30328Orientation.signs 32 0xa853a37232a05310a37232a03120a2b5a372b052a1b0b2a072a032a06370a2b5a0b5a3726072b052b2a072a032a0a8b7a2b5a0b58073a672a372b05287b0b2a072a032a0a2b5a0b5b0a58073b05287b0b2a0a370a0b5b0a5a07380736372b052537032707230))).map Grid.toRows)
private def box30328_31_gram718_run0 : Option (Grid 12) := box30328_31_gram718_run0Rows.map Grid.ofRows
private theorem box30328_31_gram718_run0_eq : (box30328_31_gram712_right.bind (run row30328Orientation.signs 32 0xa853a37232a05310a37232a03120a2b5a372b052a1b0b2a072a032a06370a2b5a0b5a3726072b052b2a072a032a0a8b7a2b5a0b58073a672a372b05287b0b2a072a032a0a2b5a0b5b0a58073b05287b0b2a0a370a0b5b0a5a07380736372b052537032707230)) = box30328_31_gram718_run0 := by decide +kernel

private def box30328_31_gram718_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram718_run0.bind (run row30328Orientation.signs 19 0xa853a37232a05310a37232a03120a2b5a372b052a1b0b2a072a032a06370a2b5a0b5a3726072))).map Grid.toRows)
private def box30328_31_gram718_run32 : Option (Grid 12) := box30328_31_gram718_run32Rows.map Grid.ofRows
private theorem box30328_31_gram718_run32_eq : (box30328_31_gram718_run0.bind (run row30328Orientation.signs 19 0xa853a37232a05310a37232a03120a2b5a372b052a1b0b2a072a032a06370a2b5a0b5a3726072)) = box30328_31_gram718_run32 := by decide +kernel

private theorem box30328_31_gram718_run : box30328_31_gram712_right.bind (run row30328Orientation.signs 51 0xa853a37232a05310a37232a03120a2b5a372b052a1b0b2a072a032a06370a2b5a0b5a3726072b052b2a072a032a0a8b7a2b5a0b58073a672a372b05287b0b2a072a032a0a2b5a0b5b0a58073b05287b0b2a0a370a0b5b0a5a07380736372b052537032707230) = box30328_31_gram718_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0xa853a37232a05310a37232a03120a2b5a372b052a1b0b2a072a032a06370a2b5a0b5a3726072b052b2a072a032a0a8b7a2b5a0b58073a672a372b05287b0b2a072a032a0a2b5a0b5b0a58073b05287b0b2a0a370a0b5b0a5a07380736372b052537032707230 box30328_31_gram718_run0_eq (box30328_31_gram718_run32_eq)

private def box30328_31_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram718_run32 0 0 5 7 (-140781877456101) false).map Grid.toRows)
private def box30328_31_gram718_left : Option (Grid 12) := box30328_31_gram718_leftRows.map Grid.ofRows
private theorem box30328_31_gram718_left_eq : splitChild? row30328Orientation.signs box30328_31_gram718_run32 0 0 5 7 (-140781877456101) false = box30328_31_gram718_left := by decide +kernel

private def box30328_31_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram718_run32 0 0 5 7 (-140781877456101) true).map Grid.toRows)
private def box30328_31_gram718_right : Option (Grid 12) := box30328_31_gram718_rightRows.map Grid.ofRows
private theorem box30328_31_gram718_right_eq : splitChild? row30328Orientation.signs box30328_31_gram718_run32 0 0 5 7 (-140781877456101) true = box30328_31_gram718_right := by decide +kernel

private def box30328_31_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram718_left.bind (run row30328Orientation.signs 32 0x652060b8658786758073b0528052605287b08250873082b665a26572805286a082a0a8b782b6a2b58673807387b0a6b0b2a063b8b3a772b5a0b5b0a5ba7586a0b3a0))).map Grid.toRows)
private def box30328_31_gram719_run0 : Option (Grid 12) := box30328_31_gram719_run0Rows.map Grid.ofRows
private theorem box30328_31_gram719_run0_eq : (box30328_31_gram718_left.bind (run row30328Orientation.signs 32 0x652060b8658786758073b0528052605287b08250873082b665a26572805286a082a0a8b782b6a2b58673807387b0a6b0b2a063b8b3a772b5a0b5b0a5ba7586a0b3a0)) = box30328_31_gram719_run0 := by decide +kernel

private def box30328_31_gram719_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram719_run0.bind (run row30328Orientation.signs 1 0x6520))).map Grid.toRows)
private def box30328_31_gram719_run32 : Option (Grid 12) := box30328_31_gram719_run32Rows.map Grid.ofRows
private theorem box30328_31_gram719_run32_eq : (box30328_31_gram719_run0.bind (run row30328Orientation.signs 1 0x6520)) = box30328_31_gram719_run32 := by decide +kernel

private theorem box30328_31_gram719_run : box30328_31_gram718_left.bind (run row30328Orientation.signs 33 0x652060b8658786758073b0528052605287b08250873082b665a26572805286a082a0a8b782b6a2b58673807387b0a6b0b2a063b8b3a772b5a0b5b0a5ba7586a0b3a0) = box30328_31_gram719_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x652060b8658786758073b0528052605287b08250873082b665a26572805286a082a0a8b782b6a2b58673807387b0a6b0b2a063b8b3a772b5a0b5b0a5ba7586a0b3a0 box30328_31_gram719_run0_eq (box30328_31_gram719_run32_eq)

def box30328_31_gram719 : Tree 12 := .close 33 0x652060b8658786758073b0528052605287b08250873082b665a26572805286a082a0a8b782b6a2b58673807387b0a6b0b2a063b8b3a772b5a0b5b0a5ba7586a0b3a0
private theorem box30328_31_gram719_checked : box30328_31_gram719.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram718_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram719_run (by decide +kernel)

private def box30328_31_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram718_right.bind (run row30328Orientation.signs 32 0x532032a8a8b7a3b7b3875386857653768276a2b5768572858675b275876572638653873232a063708730652063b882b6a0b560738653a372b05280526052653282a072a032a06370b310531063b853a782b6a2b5a0b5b1a5b2758673b3a26572a37231726072b05287b0a1b0b2a072a032a07130312063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75b275a37286a0b3a032a0))).map Grid.toRows)
private def box30328_31_gram720_run0 : Option (Grid 12) := box30328_31_gram720_run0Rows.map Grid.ofRows
private theorem box30328_31_gram720_run0_eq : (box30328_31_gram718_right.bind (run row30328Orientation.signs 32 0x532032a8a8b7a3b7b3875386857653768276a2b5768572858675b275876572638653873232a063708730652063b882b6a0b560738653a372b05280526052653282a072a032a06370b310531063b853a782b6a2b5a0b5b1a5b2758673b3a26572a37231726072b05287b0a1b0b2a072a032a07130312063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75b275a37286a0b3a032a0)) = box30328_31_gram720_run0 := by decide +kernel

private def box30328_31_gram720_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram720_run0.bind (run row30328Orientation.signs 32 0x532032a8a8b7a3b7b3875386857653768276a2b5768572858675b275876572638653873232a063708730652063b882b6a0b560738653a372b05280526052653282a072a032a06370b310531063b853a782b6))).map Grid.toRows)
private def box30328_31_gram720_run32 : Option (Grid 12) := box30328_31_gram720_run32Rows.map Grid.ofRows
private theorem box30328_31_gram720_run32_eq : (box30328_31_gram720_run0.bind (run row30328Orientation.signs 32 0x532032a8a8b7a3b7b3875386857653768276a2b5768572858675b275876572638653873232a063708730652063b882b6a0b560738653a372b05280526052653282a072a032a06370b310531063b853a782b6)) = box30328_31_gram720_run32 := by decide +kernel

private def box30328_31_gram720_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram720_run32.bind (run row30328Orientation.signs 9 0x532032a8a8b7a3b7b3875386857653768276))).map Grid.toRows)
private def box30328_31_gram720_run64 : Option (Grid 12) := box30328_31_gram720_run64Rows.map Grid.ofRows
private theorem box30328_31_gram720_run64_eq : (box30328_31_gram720_run32.bind (run row30328Orientation.signs 9 0x532032a8a8b7a3b7b3875386857653768276)) = box30328_31_gram720_run64 := by decide +kernel

private theorem box30328_31_gram720_run : box30328_31_gram718_right.bind (run row30328Orientation.signs 73 0x532032a8a8b7a3b7b3875386857653768276a2b5768572858675b275876572638653873232a063708730652063b882b6a0b560738653a372b05280526052653282a072a032a06370b310531063b853a782b6a2b5a0b5b1a5b2758673b3a26572a37231726072b05287b0a1b0b2a072a032a07130312063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75b275a37286a0b3a032a0) = box30328_31_gram720_run64 :=
  run_from_eq row30328Orientation.signs 32 41 0x532032a8a8b7a3b7b3875386857653768276a2b5768572858675b275876572638653873232a063708730652063b882b6a0b560738653a372b05280526052653282a072a032a06370b310531063b853a782b6a2b5a0b5b1a5b2758673b3a26572a37231726072b05287b0a1b0b2a072a032a07130312063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75b275a37286a0b3a032a0 box30328_31_gram720_run0_eq (run_from_eq row30328Orientation.signs 32 9 0x532032a8a8b7a3b7b3875386857653768276a2b5768572858675b275876572638653873232a063708730652063b882b6a0b560738653a372b05280526052653282a072a032a06370b310531063b853a782b6 box30328_31_gram720_run32_eq (box30328_31_gram720_run64_eq))

def box30328_31_gram720 : Tree 12 := .close 73 0x532032a8a8b7a3b7b3875386857653768276a2b5768572858675b275876572638653873232a063708730652063b882b6a0b560738653a372b05280526052653282a072a032a06370b310531063b853a782b6a2b5a0b5b1a5b2758673b3a26572a37231726072b05287b0a1b0b2a072a032a07130312063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75b275a37286a0b3a032a0
private theorem box30328_31_gram720_checked : box30328_31_gram720.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram718_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram720_run (by decide +kernel)

def box30328_31_gram718 : Tree 12 := .split 51 0xa853a37232a05310a37232a03120a2b5a372b052a1b0b2a072a032a06370a2b5a0b5a3726072b052b2a072a032a0a8b7a2b5a0b58073a672a372b05287b0b2a072a032a0a2b5a0b5b0a58073b05287b0b2a0a370a0b5b0a5a07380736372b052537032707230 5 7 (-140781877456101) box30328_31_gram719 box30328_31_gram720
private theorem box30328_31_gram718_checked : box30328_31_gram718.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram712_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram718_run box30328_31_gram718_left_eq box30328_31_gram718_right_eq box30328_31_gram719_checked box30328_31_gram720_checked

def box30328_31_gram712 : Tree 12 := .split 6 0x72b5b2a0a0b5b0a572a02150 0 7 (108857933793623) box30328_31_gram713 box30328_31_gram718
private theorem box30328_31_gram712_checked : box30328_31_gram712.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram711_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram712_run box30328_31_gram712_left_eq box30328_31_gram712_right_eq box30328_31_gram713_checked box30328_31_gram718_checked

private def box30328_31_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram711_right.bind (run row30328Orientation.signs 15 0x63a26372b052a1b0b2a03270a2b572b5a0b5b052b2a0a0b5b0a572a02150))).map Grid.toRows)
private def box30328_31_gram721_run0 : Option (Grid 12) := box30328_31_gram721_run0Rows.map Grid.ofRows
private theorem box30328_31_gram721_run0_eq : (box30328_31_gram711_right.bind (run row30328Orientation.signs 15 0x63a26372b052a1b0b2a03270a2b572b5a0b5b052b2a0a0b5b0a572a02150)) = box30328_31_gram721_run0 := by decide +kernel

private theorem box30328_31_gram721_run : box30328_31_gram711_right.bind (run row30328Orientation.signs 15 0x63a26372b052a1b0b2a03270a2b572b5a0b5b052b2a0a0b5b0a572a02150) = box30328_31_gram721_run0 :=
  box30328_31_gram721_run0_eq

private def box30328_31_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram721_run0 0 0 0 7 (108857933793623) false).map Grid.toRows)
private def box30328_31_gram721_left : Option (Grid 12) := box30328_31_gram721_leftRows.map Grid.ofRows
private theorem box30328_31_gram721_left_eq : splitChild? row30328Orientation.signs box30328_31_gram721_run0 0 0 0 7 (108857933793623) false = box30328_31_gram721_left := by decide +kernel

private def box30328_31_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram721_run0 0 0 0 7 (108857933793623) true).map Grid.toRows)
private def box30328_31_gram721_right : Option (Grid 12) := box30328_31_gram721_rightRows.map Grid.ofRows
private theorem box30328_31_gram721_right_eq : splitChild? row30328Orientation.signs box30328_31_gram721_run0 0 0 0 7 (108857933793623) true = box30328_31_gram721_right := by decide +kernel

private def box30328_31_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram721_left.bind (run row30328Orientation.signs 9 0x71303120b376867363703270607287b072a0))).map Grid.toRows)
private def box30328_31_gram722_run0 : Option (Grid 12) := box30328_31_gram722_run0Rows.map Grid.ofRows
private theorem box30328_31_gram722_run0_eq : (box30328_31_gram721_left.bind (run row30328Orientation.signs 9 0x71303120b376867363703270607287b072a0)) = box30328_31_gram722_run0 := by decide +kernel

private theorem box30328_31_gram722_run : box30328_31_gram721_left.bind (run row30328Orientation.signs 9 0x71303120b376867363703270607287b072a0) = box30328_31_gram722_run0 :=
  box30328_31_gram722_run0_eq

private def box30328_31_gram722_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram722_run0 0 0 5 7 (-140781877456101) false).map Grid.toRows)
private def box30328_31_gram722_left : Option (Grid 12) := box30328_31_gram722_leftRows.map Grid.ofRows
private theorem box30328_31_gram722_left_eq : splitChild? row30328Orientation.signs box30328_31_gram722_run0 0 0 5 7 (-140781877456101) false = box30328_31_gram722_left := by decide +kernel

private def box30328_31_gram722_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram722_run0 0 0 5 7 (-140781877456101) true).map Grid.toRows)
private def box30328_31_gram722_right : Option (Grid 12) := box30328_31_gram722_rightRows.map Grid.ofRows
private theorem box30328_31_gram722_right_eq : splitChild? row30328Orientation.signs box30328_31_gram722_run0 0 0 5 7 (-140781877456101) true = box30328_31_gram722_right := by decide +kernel

private def box30328_31_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram722_left.bind (run row30328Orientation.signs 32 0x7680867087608730763063b8b387b3a58675807360738052653287b082a087305310321063b882b686738073805287b082a0637031706520b31063b882b6a2b5a0b5b1a58673b3a26572a37231726072b0528052b2a082a06370327063b8a8b7b3a782b6a2b572b5a0b571a5b0a5ba75b275a17586738073a8538753a37260725370327072507150))).map Grid.toRows)
private def box30328_31_gram723_run0 : Option (Grid 12) := box30328_31_gram723_run0Rows.map Grid.ofRows
private theorem box30328_31_gram723_run0_eq : (box30328_31_gram722_left.bind (run row30328Orientation.signs 32 0x7680867087608730763063b8b387b3a58675807360738052653287b082a087305310321063b882b686738073805287b082a0637031706520b31063b882b6a2b5a0b5b1a58673b3a26572a37231726072b0528052b2a082a06370327063b8a8b7b3a782b6a2b572b5a0b571a5b0a5ba75b275a17586738073a8538753a37260725370327072507150)) = box30328_31_gram723_run0 := by decide +kernel

private def box30328_31_gram723_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram723_run0.bind (run row30328Orientation.signs 32 0x7680867087608730763063b8b387b3a58675807360738052653287b082a087305310321063b882b686738073805287b082a0637031706520b31063b882b6a2b5a0b5b1a58673b3a2))).map Grid.toRows)
private def box30328_31_gram723_run32 : Option (Grid 12) := box30328_31_gram723_run32Rows.map Grid.ofRows
private theorem box30328_31_gram723_run32_eq : (box30328_31_gram723_run0.bind (run row30328Orientation.signs 32 0x7680867087608730763063b8b387b3a58675807360738052653287b082a087305310321063b882b686738073805287b082a0637031706520b31063b882b6a2b5a0b5b1a58673b3a2)) = box30328_31_gram723_run32 := by decide +kernel

private def box30328_31_gram723_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram723_run32.bind (run row30328Orientation.signs 4 0x7680867087608730))).map Grid.toRows)
private def box30328_31_gram723_run64 : Option (Grid 12) := box30328_31_gram723_run64Rows.map Grid.ofRows
private theorem box30328_31_gram723_run64_eq : (box30328_31_gram723_run32.bind (run row30328Orientation.signs 4 0x7680867087608730)) = box30328_31_gram723_run64 := by decide +kernel

private theorem box30328_31_gram723_run : box30328_31_gram722_left.bind (run row30328Orientation.signs 68 0x7680867087608730763063b8b387b3a58675807360738052653287b082a087305310321063b882b686738073805287b082a0637031706520b31063b882b6a2b5a0b5b1a58673b3a26572a37231726072b0528052b2a082a06370327063b8a8b7b3a782b6a2b572b5a0b571a5b0a5ba75b275a17586738073a8538753a37260725370327072507150) = box30328_31_gram723_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x7680867087608730763063b8b387b3a58675807360738052653287b082a087305310321063b882b686738073805287b082a0637031706520b31063b882b6a2b5a0b5b1a58673b3a26572a37231726072b0528052b2a082a06370327063b8a8b7b3a782b6a2b572b5a0b571a5b0a5ba75b275a17586738073a8538753a37260725370327072507150 box30328_31_gram723_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x7680867087608730763063b8b387b3a58675807360738052653287b082a087305310321063b882b686738073805287b082a0637031706520b31063b882b6a2b5a0b5b1a58673b3a2 box30328_31_gram723_run32_eq (box30328_31_gram723_run64_eq))

def box30328_31_gram723 : Tree 12 := .close 68 0x7680867087608730763063b8b387b3a58675807360738052653287b082a087305310321063b882b686738073805287b082a0637031706520b31063b882b6a2b5a0b5b1a58673b3a26572a37231726072b0528052b2a082a06370327063b8a8b7b3a782b6a2b572b5a0b571a5b0a5ba75b275a17586738073a8538753a37260725370327072507150
private theorem box30328_31_gram723_checked : box30328_31_gram723.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram722_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram723_run (by decide +kernel)

private def box30328_31_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram722_right.bind (run row30328Orientation.signs 32 0x763063b8b38786758765867360738730652063b8867380736073805287b082a0b31063b882b6a2b5a0b5b1a58673a85365723172b0528052a1b0b2a082a0637032707130b310531063b8a8b782b6a2b5b1a586738073a853b3a2a37231726072b05287b0a1b0b2a072a0327063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75b2755370))).map Grid.toRows)
private def box30328_31_gram724_run0 : Option (Grid 12) := box30328_31_gram724_run0Rows.map Grid.ofRows
private theorem box30328_31_gram724_run0_eq : (box30328_31_gram722_right.bind (run row30328Orientation.signs 32 0x763063b8b38786758765867360738730652063b8867380736073805287b082a0b31063b882b6a2b5a0b5b1a58673a85365723172b0528052a1b0b2a082a0637032707130b310531063b8a8b782b6a2b5b1a586738073a853b3a2a37231726072b05287b0a1b0b2a072a0327063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75b2755370)) = box30328_31_gram724_run0 := by decide +kernel

private def box30328_31_gram724_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram724_run0.bind (run row30328Orientation.signs 32 0x763063b8b38786758765867360738730652063b8867380736073805287b082a0b31063b882b6a2b5a0b5b1a58673a85365723172b0528052a1b0b2a082a063703270))).map Grid.toRows)
private def box30328_31_gram724_run32 : Option (Grid 12) := box30328_31_gram724_run32Rows.map Grid.ofRows
private theorem box30328_31_gram724_run32_eq : (box30328_31_gram724_run0.bind (run row30328Orientation.signs 32 0x763063b8b38786758765867360738730652063b8867380736073805287b082a0b31063b882b6a2b5a0b5b1a58673a85365723172b0528052a1b0b2a082a063703270)) = box30328_31_gram724_run32 := by decide +kernel

private def box30328_31_gram724_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram724_run32.bind (run row30328Orientation.signs 1 0x7630))).map Grid.toRows)
private def box30328_31_gram724_run64 : Option (Grid 12) := box30328_31_gram724_run64Rows.map Grid.ofRows
private theorem box30328_31_gram724_run64_eq : (box30328_31_gram724_run32.bind (run row30328Orientation.signs 1 0x7630)) = box30328_31_gram724_run64 := by decide +kernel

private theorem box30328_31_gram724_run : box30328_31_gram722_right.bind (run row30328Orientation.signs 65 0x763063b8b38786758765867360738730652063b8867380736073805287b082a0b31063b882b6a2b5a0b5b1a58673a85365723172b0528052a1b0b2a082a0637032707130b310531063b8a8b782b6a2b5b1a586738073a853b3a2a37231726072b05287b0a1b0b2a072a0327063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75b2755370) = box30328_31_gram724_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x763063b8b38786758765867360738730652063b8867380736073805287b082a0b31063b882b6a2b5a0b5b1a58673a85365723172b0528052a1b0b2a082a0637032707130b310531063b8a8b782b6a2b5b1a586738073a853b3a2a37231726072b05287b0a1b0b2a072a0327063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75b2755370 box30328_31_gram724_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x763063b8b38786758765867360738730652063b8867380736073805287b082a0b31063b882b6a2b5a0b5b1a58673a85365723172b0528052a1b0b2a082a063703270 box30328_31_gram724_run32_eq (box30328_31_gram724_run64_eq))

def box30328_31_gram724 : Tree 12 := .close 65 0x763063b8b38786758765867360738730652063b8867380736073805287b082a0b31063b882b6a2b5a0b5b1a58673a85365723172b0528052a1b0b2a082a0637032707130b310531063b8a8b782b6a2b5b1a586738073a853b3a2a37231726072b05287b0a1b0b2a072a0327063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75b2755370
private theorem box30328_31_gram724_checked : box30328_31_gram724.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram722_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram724_run (by decide +kernel)

def box30328_31_gram722 : Tree 12 := .split 9 0x71303120b376867363703270607287b072a0 5 7 (-140781877456101) box30328_31_gram723 box30328_31_gram724
private theorem box30328_31_gram722_checked : box30328_31_gram722.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram721_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram722_run box30328_31_gram722_left_eq box30328_31_gram722_right_eq box30328_31_gram723_checked box30328_31_gram724_checked

private def box30328_31_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram721_right.bind (run row30328Orientation.signs 22 0x652060b865878073b05287b087308052b2a082a082b686a0a8b7b0a5a0738073a853a672607287b053707250))).map Grid.toRows)
private def box30328_31_gram725_run0 : Option (Grid 12) := box30328_31_gram725_run0Rows.map Grid.ofRows
private theorem box30328_31_gram725_run0_eq : (box30328_31_gram721_right.bind (run row30328Orientation.signs 22 0x652060b865878073b05287b087308052b2a082a082b686a0a8b7b0a5a0738073a853a672607287b053707250)) = box30328_31_gram725_run0 := by decide +kernel

private theorem box30328_31_gram725_run : box30328_31_gram721_right.bind (run row30328Orientation.signs 22 0x652060b865878073b05287b087308052b2a082a082b686a0a8b7b0a5a0738073a853a672607287b053707250) = box30328_31_gram725_run0 :=
  box30328_31_gram725_run0_eq

def box30328_31_gram725 : Tree 12 := .close 22 0x652060b865878073b05287b087308052b2a082a082b686a0a8b7b0a5a0738073a853a672607287b053707250
private theorem box30328_31_gram725_checked : box30328_31_gram725.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram721_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram725_run (by decide +kernel)

def box30328_31_gram721 : Tree 12 := .split 15 0x63a26372b052a1b0b2a03270a2b572b5a0b5b052b2a0a0b5b0a572a02150 0 7 (108857933793623) box30328_31_gram722 box30328_31_gram725
private theorem box30328_31_gram721_checked : box30328_31_gram721.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram711_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram721_run box30328_31_gram721_left_eq box30328_31_gram721_right_eq box30328_31_gram722_checked box30328_31_gram725_checked

def box30328_31_gram711 : Tree 12 := .split 3 0xb0a7a0b5ba75 0 5 (176085216364166) box30328_31_gram712 box30328_31_gram721
private theorem box30328_31_gram711_checked : box30328_31_gram711.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram703_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram711_run box30328_31_gram711_left_eq box30328_31_gram711_right_eq box30328_31_gram712_checked box30328_31_gram721_checked

def box30328_31_gram703 : Tree 12 := .split 1 0xa073 5 7 (-150627160340864) box30328_31_gram704 box30328_31_gram711
theorem box30328_31_gram703_checked : box30328_31_gram703.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram673_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram703_run box30328_31_gram703_left_eq box30328_31_gram703_right_eq box30328_31_gram704_checked box30328_31_gram711_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
