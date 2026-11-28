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
private def box30328_30_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram653_left.bind (run row30328Orientation.signs 13 0x63723270823072b5807387b0b2a0a0b5b0a5ba75b07532707250))).map Grid.toRows)
private def box30328_30_gram654_run0 : Option (Grid 12) := box30328_30_gram654_run0Rows.map Grid.ofRows
private theorem box30328_30_gram654_run0_eq : (box30328_30_gram653_left.bind (run row30328Orientation.signs 13 0x63723270823072b5807387b0b2a0a0b5b0a5ba75b07532707250)) = box30328_30_gram654_run0 := by decide +kernel

private theorem box30328_30_gram654_run : box30328_30_gram653_left.bind (run row30328Orientation.signs 13 0x63723270823072b5807387b0b2a0a0b5b0a5ba75b07532707250) = box30328_30_gram654_run0 :=
  box30328_30_gram654_run0_eq

private def box30328_30_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram654_run0 0 0 0 7 (108467895340888) false).map Grid.toRows)
private def box30328_30_gram654_left : Option (Grid 12) := box30328_30_gram654_leftRows.map Grid.ofRows
private theorem box30328_30_gram654_left_eq : splitChild? row30328Orientation.signs box30328_30_gram654_run0 0 0 0 7 (108467895340888) false = box30328_30_gram654_left := by decide +kernel

private def box30328_30_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram654_run0 0 0 0 7 (108467895340888) true).map Grid.toRows)
private def box30328_30_gram654_right : Option (Grid 12) := box30328_30_gram654_rightRows.map Grid.ofRows
private theorem box30328_30_gram654_right_eq : splitChild? row30328Orientation.signs box30328_30_gram654_run0 0 0 0 7 (108467895340888) true = box30328_30_gram654_right := by decide +kernel

private theorem box30328_30_gram655_run : box30328_30_gram654_left.bind (run row30328Orientation.signs 0 0x0) = box30328_30_gram654_left :=
  run_from_zero row30328Orientation.signs 0 box30328_30_gram654_left

private def box30328_30_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram654_left 0 0 0 5 (175832058244277) false).map Grid.toRows)
private def box30328_30_gram655_left : Option (Grid 12) := box30328_30_gram655_leftRows.map Grid.ofRows
private theorem box30328_30_gram655_left_eq : splitChild? row30328Orientation.signs box30328_30_gram654_left 0 0 0 5 (175832058244277) false = box30328_30_gram655_left := by decide +kernel

private def box30328_30_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram654_left 0 0 0 5 (175832058244277) true).map Grid.toRows)
private def box30328_30_gram655_right : Option (Grid 12) := box30328_30_gram655_rightRows.map Grid.ofRows
private theorem box30328_30_gram655_right_eq : splitChild? row30328Orientation.signs box30328_30_gram654_left 0 0 0 5 (175832058244277) true = box30328_30_gram655_right := by decide +kernel

private def box30328_30_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram655_left.bind (run row30328Orientation.signs 7 0xb052a1b0b2a0b052725071502150))).map Grid.toRows)
private def box30328_30_gram656_run0 : Option (Grid 12) := box30328_30_gram656_run0Rows.map Grid.ofRows
private theorem box30328_30_gram656_run0_eq : (box30328_30_gram655_left.bind (run row30328Orientation.signs 7 0xb052a1b0b2a0b052725071502150)) = box30328_30_gram656_run0 := by decide +kernel

private theorem box30328_30_gram656_run : box30328_30_gram655_left.bind (run row30328Orientation.signs 7 0xb052a1b0b2a0b052725071502150) = box30328_30_gram656_run0 :=
  box30328_30_gram656_run0_eq

private def box30328_30_gram656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram656_run0 0 0 5 7 (-159934907026389) false).map Grid.toRows)
private def box30328_30_gram656_left : Option (Grid 12) := box30328_30_gram656_leftRows.map Grid.ofRows
private theorem box30328_30_gram656_left_eq : splitChild? row30328Orientation.signs box30328_30_gram656_run0 0 0 5 7 (-159934907026389) false = box30328_30_gram656_left := by decide +kernel

private def box30328_30_gram656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_30_gram656_run0 0 0 5 7 (-159934907026389) true).map Grid.toRows)
private def box30328_30_gram656_right : Option (Grid 12) := box30328_30_gram656_rightRows.map Grid.ofRows
private theorem box30328_30_gram656_right_eq : splitChild? row30328Orientation.signs box30328_30_gram656_run0 0 0 5 7 (-159934907026389) true = box30328_30_gram656_right := by decide +kernel

private def box30328_30_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram656_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram657_run0 : Option (Grid 12) := box30328_30_gram657_run0Rows.map Grid.ofRows
private theorem box30328_30_gram657_run0_eq : (box30328_30_gram656_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram657_run0 := by decide +kernel

private theorem box30328_30_gram657_run : box30328_30_gram656_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram657_run0 :=
  box30328_30_gram657_run0_eq

def box30328_30_gram657 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram657_checked : box30328_30_gram657.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram656_left = true :=
  Tree.checkToFrom_close_eq box30328_30_gram657_run (by decide +kernel)

private def box30328_30_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram656_right.bind (run row30328Orientation.signs 32 0x70636052653232a063b8a3b76587b387867087308073805287b082a082b680738052a05187b0a1b08670873082b6a2b5a0b5b1a586738073b052805287b0b2a063b882b6a2b5b0a586738052a051a1b0b2a0b31063b882b6b1a5b0a5a051a1b086a06370b310b3a7a0b5b1a5b0a5a8538253a672a37231726072b052a051a1b0b2a082a03270a8b765a7a2b572b5a0b5b1a571a5b0a5ba758073a85387535370))).map Grid.toRows)
private def box30328_30_gram658_run0 : Option (Grid 12) := box30328_30_gram658_run0Rows.map Grid.ofRows
private theorem box30328_30_gram658_run0_eq : (box30328_30_gram656_right.bind (run row30328Orientation.signs 32 0x70636052653232a063b8a3b76587b387867087308073805287b082a082b680738052a05187b0a1b08670873082b6a2b5a0b5b1a586738073b052805287b0b2a063b882b6a2b5b0a586738052a051a1b0b2a0b31063b882b6b1a5b0a5a051a1b086a06370b310b3a7a0b5b1a5b0a5a8538253a672a37231726072b052a051a1b0b2a082a03270a8b765a7a2b572b5a0b5b1a571a5b0a5ba758073a85387535370)) = box30328_30_gram658_run0 := by decide +kernel

private def box30328_30_gram658_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram658_run0.bind (run row30328Orientation.signs 32 0x70636052653232a063b8a3b76587b387867087308073805287b082a082b680738052a05187b0a1b08670873082b6a2b5a0b5b1a586738073b052805287b0b2a063b882b6a2b5b0a586738052a051a1b0b2a0b31063b882b6b1a5b0a5a051a1b0))).map Grid.toRows)
private def box30328_30_gram658_run32 : Option (Grid 12) := box30328_30_gram658_run32Rows.map Grid.ofRows
private theorem box30328_30_gram658_run32_eq : (box30328_30_gram658_run0.bind (run row30328Orientation.signs 32 0x70636052653232a063b8a3b76587b387867087308073805287b082a082b680738052a05187b0a1b08670873082b6a2b5a0b5b1a586738073b052805287b0b2a063b882b6a2b5b0a586738052a051a1b0b2a0b31063b882b6b1a5b0a5a051a1b0)) = box30328_30_gram658_run32 := by decide +kernel

private def box30328_30_gram658_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram658_run32.bind (run row30328Orientation.signs 16 0x70636052653232a063b8a3b76587b387867087308073805287b082a082b68073))).map Grid.toRows)
private def box30328_30_gram658_run64 : Option (Grid 12) := box30328_30_gram658_run64Rows.map Grid.ofRows
private theorem box30328_30_gram658_run64_eq : (box30328_30_gram658_run32.bind (run row30328Orientation.signs 16 0x70636052653232a063b8a3b76587b387867087308073805287b082a082b68073)) = box30328_30_gram658_run64 := by decide +kernel

private theorem box30328_30_gram658_run : box30328_30_gram656_right.bind (run row30328Orientation.signs 80 0x70636052653232a063b8a3b76587b387867087308073805287b082a082b680738052a05187b0a1b08670873082b6a2b5a0b5b1a586738073b052805287b0b2a063b882b6a2b5b0a586738052a051a1b0b2a0b31063b882b6b1a5b0a5a051a1b086a06370b310b3a7a0b5b1a5b0a5a8538253a672a37231726072b052a051a1b0b2a082a03270a8b765a7a2b572b5a0b5b1a571a5b0a5ba758073a85387535370) = box30328_30_gram658_run64 :=
  run_from_eq row30328Orientation.signs 32 48 0x70636052653232a063b8a3b76587b387867087308073805287b082a082b680738052a05187b0a1b08670873082b6a2b5a0b5b1a586738073b052805287b0b2a063b882b6a2b5b0a586738052a051a1b0b2a0b31063b882b6b1a5b0a5a051a1b086a06370b310b3a7a0b5b1a5b0a5a8538253a672a37231726072b052a051a1b0b2a082a03270a8b765a7a2b572b5a0b5b1a571a5b0a5ba758073a85387535370 box30328_30_gram658_run0_eq (run_from_eq row30328Orientation.signs 32 16 0x70636052653232a063b8a3b76587b387867087308073805287b082a082b680738052a05187b0a1b08670873082b6a2b5a0b5b1a586738073b052805287b0b2a063b882b6a2b5b0a586738052a051a1b0b2a0b31063b882b6b1a5b0a5a051a1b0 box30328_30_gram658_run32_eq (box30328_30_gram658_run64_eq))

def box30328_30_gram658 : Tree 12 := .close 80 0x70636052653232a063b8a3b76587b387867087308073805287b082a082b680738052a05187b0a1b08670873082b6a2b5a0b5b1a586738073b052805287b0b2a063b882b6a2b5b0a586738052a051a1b0b2a0b31063b882b6b1a5b0a5a051a1b086a06370b310b3a7a0b5b1a5b0a5a8538253a672a37231726072b052a051a1b0b2a082a03270a8b765a7a2b572b5a0b5b1a571a5b0a5ba758073a85387535370
private theorem box30328_30_gram658_checked : box30328_30_gram658.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram656_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram658_run (by decide +kernel)

def box30328_30_gram656 : Tree 12 := .split 7 0xb052a1b0b2a0b052725071502150 5 7 (-159934907026389) box30328_30_gram657 box30328_30_gram658
private theorem box30328_30_gram656_checked : box30328_30_gram656.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram655_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram656_run box30328_30_gram656_left_eq box30328_30_gram656_right_eq box30328_30_gram657_checked box30328_30_gram658_checked

private def box30328_30_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram655_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram659_run0 : Option (Grid 12) := box30328_30_gram659_run0Rows.map Grid.ofRows
private theorem box30328_30_gram659_run0_eq : (box30328_30_gram655_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram659_run0 := by decide +kernel

private theorem box30328_30_gram659_run : box30328_30_gram655_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram659_run0 :=
  box30328_30_gram659_run0_eq

def box30328_30_gram659 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram659_checked : box30328_30_gram659.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram655_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram659_run (by decide +kernel)

def box30328_30_gram655 : Tree 12 := .split 0 0x0 0 5 (175832058244277) box30328_30_gram656 box30328_30_gram659
private theorem box30328_30_gram655_checked : box30328_30_gram655.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram654_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram655_run box30328_30_gram655_left_eq box30328_30_gram655_right_eq box30328_30_gram656_checked box30328_30_gram659_checked

private def box30328_30_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_30_gram654_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_30_gram660_run0 : Option (Grid 12) := box30328_30_gram660_run0Rows.map Grid.ofRows
private theorem box30328_30_gram660_run0_eq : (box30328_30_gram654_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_30_gram660_run0 := by decide +kernel

private theorem box30328_30_gram660_run : box30328_30_gram654_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_30_gram660_run0 :=
  box30328_30_gram660_run0_eq

def box30328_30_gram660 : Tree 12 := .close 1 0x7150
private theorem box30328_30_gram660_checked : box30328_30_gram660.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram654_right = true :=
  Tree.checkToFrom_close_eq box30328_30_gram660_run (by decide +kernel)

def box30328_30_gram654 : Tree 12 := .split 13 0x63723270823072b5807387b0b2a0a0b5b0a5ba75b07532707250 0 7 (108467895340888) box30328_30_gram655 box30328_30_gram660
theorem box30328_30_gram654_checked : box30328_30_gram654.checkToFrom row30328Orientation.signs (fun _ => false) box30328_30_gram653_left = true :=
  Tree.checkToFrom_split_eq box30328_30_gram654_run box30328_30_gram654_left_eq box30328_30_gram654_right_eq box30328_30_gram655_checked box30328_30_gram660_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
