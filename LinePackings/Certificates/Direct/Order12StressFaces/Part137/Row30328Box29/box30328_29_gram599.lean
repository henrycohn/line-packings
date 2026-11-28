module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_29_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram573_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_29_gram599_run0 : Option (Grid 12) := box30328_29_gram599_run0Rows.map Grid.ofRows
private theorem box30328_29_gram599_run0_eq : (box30328_29_gram573_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_29_gram599_run0 := by decide +kernel

private theorem box30328_29_gram599_run : box30328_29_gram573_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_29_gram599_run0 :=
  box30328_29_gram599_run0_eq

private def box30328_29_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram599_run0 0 0 5 7 (-149416916714766) false).map Grid.toRows)
private def box30328_29_gram599_left : Option (Grid 12) := box30328_29_gram599_leftRows.map Grid.ofRows
private theorem box30328_29_gram599_left_eq : splitChild? row30328Orientation.signs box30328_29_gram599_run0 0 0 5 7 (-149416916714766) false = box30328_29_gram599_left := by decide +kernel

private def box30328_29_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram599_run0 0 0 5 7 (-149416916714766) true).map Grid.toRows)
private def box30328_29_gram599_right : Option (Grid 12) := box30328_29_gram599_rightRows.map Grid.ofRows
private theorem box30328_29_gram599_right_eq : splitChild? row30328Orientation.signs box30328_29_gram599_run0 0 0 5 7 (-149416916714766) true = box30328_29_gram599_right := by decide +kernel

private def box30328_29_gram600_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram599_left.bind (run row30328Orientation.signs 14 0x63723270823072b5807387b0b2a0b2a5b0a5ba75b075a07532707250))).map Grid.toRows)
private def box30328_29_gram600_run0 : Option (Grid 12) := box30328_29_gram600_run0Rows.map Grid.ofRows
private theorem box30328_29_gram600_run0_eq : (box30328_29_gram599_left.bind (run row30328Orientation.signs 14 0x63723270823072b5807387b0b2a0b2a5b0a5ba75b075a07532707250)) = box30328_29_gram600_run0 := by decide +kernel

private theorem box30328_29_gram600_run : box30328_29_gram599_left.bind (run row30328Orientation.signs 14 0x63723270823072b5807387b0b2a0b2a5b0a5ba75b075a07532707250) = box30328_29_gram600_run0 :=
  box30328_29_gram600_run0_eq

private def box30328_29_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram600_run0 0 0 0 7 (108078129635756) false).map Grid.toRows)
private def box30328_29_gram600_left : Option (Grid 12) := box30328_29_gram600_leftRows.map Grid.ofRows
private theorem box30328_29_gram600_left_eq : splitChild? row30328Orientation.signs box30328_29_gram600_run0 0 0 0 7 (108078129635756) false = box30328_29_gram600_left := by decide +kernel

private def box30328_29_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram600_run0 0 0 0 7 (108078129635756) true).map Grid.toRows)
private def box30328_29_gram600_right : Option (Grid 12) := box30328_29_gram600_rightRows.map Grid.ofRows
private theorem box30328_29_gram600_right_eq : splitChild? row30328Orientation.signs box30328_29_gram600_run0 0 0 0 7 (108078129635756) true = box30328_29_gram600_right := by decide +kernel

private theorem box30328_29_gram601_run : box30328_29_gram600_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram600_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram600_left

private def box30328_29_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram600_left 0 0 0 5 (175578991040255) false).map Grid.toRows)
private def box30328_29_gram601_left : Option (Grid 12) := box30328_29_gram601_leftRows.map Grid.ofRows
private theorem box30328_29_gram601_left_eq : splitChild? row30328Orientation.signs box30328_29_gram600_left 0 0 0 5 (175578991040255) false = box30328_29_gram601_left := by decide +kernel

private def box30328_29_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram600_left 0 0 0 5 (175578991040255) true).map Grid.toRows)
private def box30328_29_gram601_right : Option (Grid 12) := box30328_29_gram601_rightRows.map Grid.ofRows
private theorem box30328_29_gram601_right_eq : splitChild? row30328Orientation.signs box30328_29_gram600_left 0 0 0 5 (175578991040255) true = box30328_29_gram601_right := by decide +kernel

private def box30328_29_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram601_left.bind (run row30328Orientation.signs 11 0xb052a051a1b0b2a0a0b5b052b2a0a0b5725071502150))).map Grid.toRows)
private def box30328_29_gram602_run0 : Option (Grid 12) := box30328_29_gram602_run0Rows.map Grid.ofRows
private theorem box30328_29_gram602_run0_eq : (box30328_29_gram601_left.bind (run row30328Orientation.signs 11 0xb052a051a1b0b2a0a0b5b052b2a0a0b5725071502150)) = box30328_29_gram602_run0 := by decide +kernel

private theorem box30328_29_gram602_run : box30328_29_gram601_left.bind (run row30328Orientation.signs 11 0xb052a051a1b0b2a0a0b5b052b2a0a0b5725071502150) = box30328_29_gram602_run0 :=
  box30328_29_gram602_run0_eq

private def box30328_29_gram602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram602_run0 0 0 5 7 (-159402334219390) false).map Grid.toRows)
private def box30328_29_gram602_left : Option (Grid 12) := box30328_29_gram602_leftRows.map Grid.ofRows
private theorem box30328_29_gram602_left_eq : splitChild? row30328Orientation.signs box30328_29_gram602_run0 0 0 5 7 (-159402334219390) false = box30328_29_gram602_left := by decide +kernel

private def box30328_29_gram602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram602_run0 0 0 5 7 (-159402334219390) true).map Grid.toRows)
private def box30328_29_gram602_right : Option (Grid 12) := box30328_29_gram602_rightRows.map Grid.ofRows
private theorem box30328_29_gram602_right_eq : splitChild? row30328Orientation.signs box30328_29_gram602_run0 0 0 5 7 (-159402334219390) true = box30328_29_gram602_right := by decide +kernel

private def box30328_29_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram602_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram603_run0 : Option (Grid 12) := box30328_29_gram603_run0Rows.map Grid.ofRows
private theorem box30328_29_gram603_run0_eq : (box30328_29_gram602_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram603_run0 := by decide +kernel

private theorem box30328_29_gram603_run : box30328_29_gram602_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram603_run0 :=
  box30328_29_gram603_run0_eq

def box30328_29_gram603 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram603_checked : box30328_29_gram603.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram602_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram603_run (by decide +kernel)

private def box30328_29_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram602_right.bind (run row30328Orientation.signs 32 0x652065876073605287b0873063b86587b387807365a2805287b082a08670873082b6a2b58073805287b0b2a082a08670873082b6a2b5a0b5867380736072b0528052a05187b0a1b063b882b6b1a5b0a5867382538052a051a1b0b2a072a063703270b31063b882b6a2b5a0b5b1a5b0a5867331726072b052a051a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a563a231726072b052a051a1b086a0b2a072a0b310a2b5a0b5b1a5b0a5a8538253a67231726072b052a051a1b0b2a082a0a3703270a8b7b3a7a2b572b5a0b5b1a571a5b0a5ba758073a85387535370))).map Grid.toRows)
private def box30328_29_gram604_run0 : Option (Grid 12) := box30328_29_gram604_run0Rows.map Grid.ofRows
private theorem box30328_29_gram604_run0_eq : (box30328_29_gram602_right.bind (run row30328Orientation.signs 32 0x652065876073605287b0873063b86587b387807365a2805287b082a08670873082b6a2b58073805287b0b2a082a08670873082b6a2b5a0b5867380736072b0528052a05187b0a1b063b882b6b1a5b0a5867382538052a051a1b0b2a072a063703270b31063b882b6a2b5a0b5b1a5b0a5867331726072b052a051a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a563a231726072b052a051a1b086a0b2a072a0b310a2b5a0b5b1a5b0a5a8538253a67231726072b052a051a1b0b2a082a0a3703270a8b7b3a7a2b572b5a0b5b1a571a5b0a5ba758073a85387535370)) = box30328_29_gram604_run0 := by decide +kernel

private def box30328_29_gram604_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram604_run0.bind (run row30328Orientation.signs 32 0x652065876073605287b0873063b86587b387807365a2805287b082a08670873082b6a2b58073805287b0b2a082a08670873082b6a2b5a0b5867380736072b0528052a05187b0a1b063b882b6b1a5b0a5867382538052a051a1b0b2a072a063703270b31063b882b6a2b5a0b5b1a5b0a5867331726072b052a051a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a563a231726072b052a051a1b086a0))).map Grid.toRows)
private def box30328_29_gram604_run32 : Option (Grid 12) := box30328_29_gram604_run32Rows.map Grid.ofRows
private theorem box30328_29_gram604_run32_eq : (box30328_29_gram604_run0.bind (run row30328Orientation.signs 32 0x652065876073605287b0873063b86587b387807365a2805287b082a08670873082b6a2b58073805287b0b2a082a08670873082b6a2b5a0b5867380736072b0528052a05187b0a1b063b882b6b1a5b0a5867382538052a051a1b0b2a072a063703270b31063b882b6a2b5a0b5b1a5b0a5867331726072b052a051a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a563a231726072b052a051a1b086a0)) = box30328_29_gram604_run32 := by decide +kernel

private def box30328_29_gram604_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram604_run32.bind (run row30328Orientation.signs 32 0x652065876073605287b0873063b86587b387807365a2805287b082a08670873082b6a2b58073805287b0b2a082a08670873082b6a2b5a0b5867380736072b0528052a05187b0a1b063b882b6b1a5b0a5867382538052a051a1b0b2a072a0))).map Grid.toRows)
private def box30328_29_gram604_run64 : Option (Grid 12) := box30328_29_gram604_run64Rows.map Grid.ofRows
private theorem box30328_29_gram604_run64_eq : (box30328_29_gram604_run32.bind (run row30328Orientation.signs 32 0x652065876073605287b0873063b86587b387807365a2805287b082a08670873082b6a2b58073805287b0b2a082a08670873082b6a2b5a0b5867380736072b0528052a05187b0a1b063b882b6b1a5b0a5867382538052a051a1b0b2a072a0)) = box30328_29_gram604_run64 := by decide +kernel

private def box30328_29_gram604_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram604_run64.bind (run row30328Orientation.signs 15 0x652065876073605287b0873063b86587b387807365a2805287b082a08670))).map Grid.toRows)
private def box30328_29_gram604_run96 : Option (Grid 12) := box30328_29_gram604_run96Rows.map Grid.ofRows
private theorem box30328_29_gram604_run96_eq : (box30328_29_gram604_run64.bind (run row30328Orientation.signs 15 0x652065876073605287b0873063b86587b387807365a2805287b082a08670)) = box30328_29_gram604_run96 := by decide +kernel

private theorem box30328_29_gram604_run : box30328_29_gram602_right.bind (run row30328Orientation.signs 111 0x652065876073605287b0873063b86587b387807365a2805287b082a08670873082b6a2b58073805287b0b2a082a08670873082b6a2b5a0b5867380736072b0528052a05187b0a1b063b882b6b1a5b0a5867382538052a051a1b0b2a072a063703270b31063b882b6a2b5a0b5b1a5b0a5867331726072b052a051a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a563a231726072b052a051a1b086a0b2a072a0b310a2b5a0b5b1a5b0a5a8538253a67231726072b052a051a1b0b2a082a0a3703270a8b7b3a7a2b572b5a0b5b1a571a5b0a5ba758073a85387535370) = box30328_29_gram604_run96 :=
  run_from_eq row30328Orientation.signs 32 79 0x652065876073605287b0873063b86587b387807365a2805287b082a08670873082b6a2b58073805287b0b2a082a08670873082b6a2b5a0b5867380736072b0528052a05187b0a1b063b882b6b1a5b0a5867382538052a051a1b0b2a072a063703270b31063b882b6a2b5a0b5b1a5b0a5867331726072b052a051a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a563a231726072b052a051a1b086a0b2a072a0b310a2b5a0b5b1a5b0a5a8538253a67231726072b052a051a1b0b2a082a0a3703270a8b7b3a7a2b572b5a0b5b1a571a5b0a5ba758073a85387535370 box30328_29_gram604_run0_eq (run_from_eq row30328Orientation.signs 32 47 0x652065876073605287b0873063b86587b387807365a2805287b082a08670873082b6a2b58073805287b0b2a082a08670873082b6a2b5a0b5867380736072b0528052a05187b0a1b063b882b6b1a5b0a5867382538052a051a1b0b2a072a063703270b31063b882b6a2b5a0b5b1a5b0a5867331726072b052a051a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a563a231726072b052a051a1b086a0 box30328_29_gram604_run32_eq (run_from_eq row30328Orientation.signs 32 15 0x652065876073605287b0873063b86587b387807365a2805287b082a08670873082b6a2b58073805287b0b2a082a08670873082b6a2b5a0b5867380736072b0528052a05187b0a1b063b882b6b1a5b0a5867382538052a051a1b0b2a072a0 box30328_29_gram604_run64_eq (box30328_29_gram604_run96_eq)))

def box30328_29_gram604 : Tree 12 := .close 111 0x652065876073605287b0873063b86587b387807365a2805287b082a08670873082b6a2b58073805287b0b2a082a08670873082b6a2b5a0b5867380736072b0528052a05187b0a1b063b882b6b1a5b0a5867382538052a051a1b0b2a072a063703270b31063b882b6a2b5a0b5b1a5b0a5867331726072b052a051a1b0b2a072a063703270b31063b8a2b5a0b5b1a5b0a563a231726072b052a051a1b086a0b2a072a0b310a2b5a0b5b1a5b0a5a8538253a67231726072b052a051a1b0b2a082a0a3703270a8b7b3a7a2b572b5a0b5b1a571a5b0a5ba758073a85387535370
private theorem box30328_29_gram604_checked : box30328_29_gram604.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram602_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram604_run (by decide +kernel)

def box30328_29_gram602 : Tree 12 := .split 11 0xb052a051a1b0b2a0a0b5b052b2a0a0b5725071502150 5 7 (-159402334219390) box30328_29_gram603 box30328_29_gram604
private theorem box30328_29_gram602_checked : box30328_29_gram602.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram601_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram602_run box30328_29_gram602_left_eq box30328_29_gram602_right_eq box30328_29_gram603_checked box30328_29_gram604_checked

private def box30328_29_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram601_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram605_run0 : Option (Grid 12) := box30328_29_gram605_run0Rows.map Grid.ofRows
private theorem box30328_29_gram605_run0_eq : (box30328_29_gram601_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram605_run0 := by decide +kernel

private theorem box30328_29_gram605_run : box30328_29_gram601_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram605_run0 :=
  box30328_29_gram605_run0_eq

def box30328_29_gram605 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram605_checked : box30328_29_gram605.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram601_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram605_run (by decide +kernel)

def box30328_29_gram601 : Tree 12 := .split 0 0x0 0 5 (175578991040255) box30328_29_gram602 box30328_29_gram605
private theorem box30328_29_gram601_checked : box30328_29_gram601.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram600_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram601_run box30328_29_gram601_left_eq box30328_29_gram601_right_eq box30328_29_gram602_checked box30328_29_gram605_checked

private def box30328_29_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram600_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram606_run0 : Option (Grid 12) := box30328_29_gram606_run0Rows.map Grid.ofRows
private theorem box30328_29_gram606_run0_eq : (box30328_29_gram600_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram606_run0 := by decide +kernel

private theorem box30328_29_gram606_run : box30328_29_gram600_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram606_run0 :=
  box30328_29_gram606_run0_eq

def box30328_29_gram606 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram606_checked : box30328_29_gram606.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram600_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram606_run (by decide +kernel)

def box30328_29_gram600 : Tree 12 := .split 14 0x63723270823072b5807387b0b2a0b2a5b0a5ba75b075a07532707250 0 7 (108078129635756) box30328_29_gram601 box30328_29_gram606
private theorem box30328_29_gram600_checked : box30328_29_gram600.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram599_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram600_run box30328_29_gram600_left_eq box30328_29_gram600_right_eq box30328_29_gram601_checked box30328_29_gram606_checked

private def box30328_29_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram599_right.bind (run row30328Orientation.signs 12 0x72a072b5a0b5b052b2a0a0b5b0a565a7b0a7a0b5b2a5ba75))).map Grid.toRows)
private def box30328_29_gram607_run0 : Option (Grid 12) := box30328_29_gram607_run0Rows.map Grid.ofRows
private theorem box30328_29_gram607_run0_eq : (box30328_29_gram599_right.bind (run row30328Orientation.signs 12 0x72a072b5a0b5b052b2a0a0b5b0a565a7b0a7a0b5b2a5ba75)) = box30328_29_gram607_run0 := by decide +kernel

private theorem box30328_29_gram607_run : box30328_29_gram599_right.bind (run row30328Orientation.signs 12 0x72a072b5a0b5b052b2a0a0b5b0a565a7b0a7a0b5b2a5ba75) = box30328_29_gram607_run0 :=
  box30328_29_gram607_run0_eq

private def box30328_29_gram607_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram607_run0 0 0 0 7 (108078129635756) false).map Grid.toRows)
private def box30328_29_gram607_left : Option (Grid 12) := box30328_29_gram607_leftRows.map Grid.ofRows
private theorem box30328_29_gram607_left_eq : splitChild? row30328Orientation.signs box30328_29_gram607_run0 0 0 0 7 (108078129635756) false = box30328_29_gram607_left := by decide +kernel

private def box30328_29_gram607_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram607_run0 0 0 0 7 (108078129635756) true).map Grid.toRows)
private def box30328_29_gram607_right : Option (Grid 12) := box30328_29_gram607_rightRows.map Grid.ofRows
private theorem box30328_29_gram607_right_eq : splitChild? row30328Orientation.signs box30328_29_gram607_run0 0 0 0 7 (108078129635756) true = box30328_29_gram607_right := by decide +kernel

private def box30328_29_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram607_left.bind (run row30328Orientation.signs 6 0xb052b2a6a672637272a03270))).map Grid.toRows)
private def box30328_29_gram608_run0 : Option (Grid 12) := box30328_29_gram608_run0Rows.map Grid.ofRows
private theorem box30328_29_gram608_run0_eq : (box30328_29_gram607_left.bind (run row30328Orientation.signs 6 0xb052b2a6a672637272a03270)) = box30328_29_gram608_run0 := by decide +kernel

private theorem box30328_29_gram608_run : box30328_29_gram607_left.bind (run row30328Orientation.signs 6 0xb052b2a6a672637272a03270) = box30328_29_gram608_run0 :=
  box30328_29_gram608_run0_eq

private def box30328_29_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram608_run0 0 0 0 5 (175578991040255) false).map Grid.toRows)
private def box30328_29_gram608_left : Option (Grid 12) := box30328_29_gram608_leftRows.map Grid.ofRows
private theorem box30328_29_gram608_left_eq : splitChild? row30328Orientation.signs box30328_29_gram608_run0 0 0 0 5 (175578991040255) false = box30328_29_gram608_left := by decide +kernel

private def box30328_29_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram608_run0 0 0 0 5 (175578991040255) true).map Grid.toRows)
private def box30328_29_gram608_right : Option (Grid 12) := box30328_29_gram608_rightRows.map Grid.ofRows
private theorem box30328_29_gram608_right_eq : splitChild? row30328Orientation.signs box30328_29_gram608_run0 0 0 0 5 (175578991040255) true = box30328_29_gram608_right := by decide +kernel

private def box30328_29_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram608_left.bind (run row30328Orientation.signs 10 0x72b5a0b5b0a5b052b2a0b052b2a0a0b5b0522150))).map Grid.toRows)
private def box30328_29_gram609_run0 : Option (Grid 12) := box30328_29_gram609_run0Rows.map Grid.ofRows
private theorem box30328_29_gram609_run0_eq : (box30328_29_gram608_left.bind (run row30328Orientation.signs 10 0x72b5a0b5b0a5b052b2a0b052b2a0a0b5b0522150)) = box30328_29_gram609_run0 := by decide +kernel

private theorem box30328_29_gram609_run : box30328_29_gram608_left.bind (run row30328Orientation.signs 10 0x72b5a0b5b0a5b052b2a0b052b2a0a0b5b0522150) = box30328_29_gram609_run0 :=
  box30328_29_gram609_run0_eq

private def box30328_29_gram609_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram609_run0 0 0 5 7 (-139431499210143) false).map Grid.toRows)
private def box30328_29_gram609_left : Option (Grid 12) := box30328_29_gram609_leftRows.map Grid.ofRows
private theorem box30328_29_gram609_left_eq : splitChild? row30328Orientation.signs box30328_29_gram609_run0 0 0 5 7 (-139431499210143) false = box30328_29_gram609_left := by decide +kernel

private def box30328_29_gram609_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram609_run0 0 0 5 7 (-139431499210143) true).map Grid.toRows)
private def box30328_29_gram609_right : Option (Grid 12) := box30328_29_gram609_rightRows.map Grid.ofRows
private theorem box30328_29_gram609_right_eq : splitChild? row30328Orientation.signs box30328_29_gram609_run0 0 0 5 7 (-139431499210143) true = box30328_29_gram609_right := by decide +kernel

private def box30328_29_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram609_left.bind (run row30328Orientation.signs 32 0x8073805282b68765865382536572653263b8867382738753b3105310321063b8867387b063703170b310b1a5b0a5807331726072b052a05187b0a1b071b0b2a072a03270a2b5a0b5b1a5b0a5b052a051a1b0b2a072a0b3a7a2b572b5a0b5b1a571a5b052a1b0b2a0a0b5b0a5ba75b052b2a0))).map Grid.toRows)
private def box30328_29_gram610_run0 : Option (Grid 12) := box30328_29_gram610_run0Rows.map Grid.ofRows
private theorem box30328_29_gram610_run0_eq : (box30328_29_gram609_left.bind (run row30328Orientation.signs 32 0x8073805282b68765865382536572653263b8867382738753b3105310321063b8867387b063703170b310b1a5b0a5807331726072b052a05187b0a1b071b0b2a072a03270a2b5a0b5b1a5b0a5b052a051a1b0b2a072a0b3a7a2b572b5a0b5b1a571a5b052a1b0b2a0a0b5b0a5ba75b052b2a0)) = box30328_29_gram610_run0 := by decide +kernel

private def box30328_29_gram610_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram610_run0.bind (run row30328Orientation.signs 25 0x8073805282b68765865382536572653263b8867382738753b3105310321063b8867387b063703170b310b1a5b0a580733172))).map Grid.toRows)
private def box30328_29_gram610_run32 : Option (Grid 12) := box30328_29_gram610_run32Rows.map Grid.ofRows
private theorem box30328_29_gram610_run32_eq : (box30328_29_gram610_run0.bind (run row30328Orientation.signs 25 0x8073805282b68765865382536572653263b8867382738753b3105310321063b8867387b063703170b310b1a5b0a580733172)) = box30328_29_gram610_run32 := by decide +kernel

private theorem box30328_29_gram610_run : box30328_29_gram609_left.bind (run row30328Orientation.signs 57 0x8073805282b68765865382536572653263b8867382738753b3105310321063b8867387b063703170b310b1a5b0a5807331726072b052a05187b0a1b071b0b2a072a03270a2b5a0b5b1a5b0a5b052a051a1b0b2a072a0b3a7a2b572b5a0b5b1a571a5b052a1b0b2a0a0b5b0a5ba75b052b2a0) = box30328_29_gram610_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x8073805282b68765865382536572653263b8867382738753b3105310321063b8867387b063703170b310b1a5b0a5807331726072b052a05187b0a1b071b0b2a072a03270a2b5a0b5b1a5b0a5b052a051a1b0b2a072a0b3a7a2b572b5a0b5b1a571a5b052a1b0b2a0a0b5b0a5ba75b052b2a0 box30328_29_gram610_run0_eq (box30328_29_gram610_run32_eq)

def box30328_29_gram610 : Tree 12 := .close 57 0x8073805282b68765865382536572653263b8867382738753b3105310321063b8867387b063703170b310b1a5b0a5807331726072b052a05187b0a1b071b0b2a072a03270a2b5a0b5b1a5b0a5b052a051a1b0b2a072a0b3a7a2b572b5a0b5b1a571a5b052a1b0b2a0a0b5b0a5ba75b052b2a0
private theorem box30328_29_gram610_checked : box30328_29_gram610.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram609_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram610_run (by decide +kernel)

private def box30328_29_gram611_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram609_right.bind (run row30328Orientation.signs 32 0x8765876386538732653282a063708730763063b8a8b782b680b6607386536072653272a06370b3105310321063b8a2b5b1a58675b275a1756572a0726072b052b071a05171b03170b3107210b1a571a5b0a5b275a1753172b052a051a1b072a0327071207210a2b572b5a0b5b1a571a5b2758073b052a1b072a0b3a7b2a687b5a2b5a0b5b1a5b0a5ba75a672b052a1b0b2a0))).map Grid.toRows)
private def box30328_29_gram611_run0 : Option (Grid 12) := box30328_29_gram611_run0Rows.map Grid.ofRows
private theorem box30328_29_gram611_run0_eq : (box30328_29_gram609_right.bind (run row30328Orientation.signs 32 0x8765876386538732653282a063708730763063b8a8b782b680b6607386536072653272a06370b3105310321063b8a2b5b1a58675b275a1756572a0726072b052b071a05171b03170b3107210b1a571a5b0a5b275a1753172b052a051a1b072a0327071207210a2b572b5a0b5b1a571a5b2758073b052a1b072a0b3a7b2a687b5a2b5a0b5b1a5b0a5ba75a672b052a1b0b2a0)) = box30328_29_gram611_run0 := by decide +kernel

private def box30328_29_gram611_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram611_run0.bind (run row30328Orientation.signs 32 0x8765876386538732653282a063708730763063b8a8b782b680b6607386536072653272a06370b3105310321063b8a2b5b1a58675b275a1756572a0726072b052b071a05171b03170b3107210b1a571a5b0a5))).map Grid.toRows)
private def box30328_29_gram611_run32 : Option (Grid 12) := box30328_29_gram611_run32Rows.map Grid.ofRows
private theorem box30328_29_gram611_run32_eq : (box30328_29_gram611_run0.bind (run row30328Orientation.signs 32 0x8765876386538732653282a063708730763063b8a8b782b680b6607386536072653272a06370b3105310321063b8a2b5b1a58675b275a1756572a0726072b052b071a05171b03170b3107210b1a571a5b0a5)) = box30328_29_gram611_run32 := by decide +kernel

private def box30328_29_gram611_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram611_run32.bind (run row30328Orientation.signs 9 0x8765876386538732653282a0637087307630))).map Grid.toRows)
private def box30328_29_gram611_run64 : Option (Grid 12) := box30328_29_gram611_run64Rows.map Grid.ofRows
private theorem box30328_29_gram611_run64_eq : (box30328_29_gram611_run32.bind (run row30328Orientation.signs 9 0x8765876386538732653282a0637087307630)) = box30328_29_gram611_run64 := by decide +kernel

private theorem box30328_29_gram611_run : box30328_29_gram609_right.bind (run row30328Orientation.signs 73 0x8765876386538732653282a063708730763063b8a8b782b680b6607386536072653272a06370b3105310321063b8a2b5b1a58675b275a1756572a0726072b052b071a05171b03170b3107210b1a571a5b0a5b275a1753172b052a051a1b072a0327071207210a2b572b5a0b5b1a571a5b2758073b052a1b072a0b3a7b2a687b5a2b5a0b5b1a5b0a5ba75a672b052a1b0b2a0) = box30328_29_gram611_run64 :=
  run_from_eq row30328Orientation.signs 32 41 0x8765876386538732653282a063708730763063b8a8b782b680b6607386536072653272a06370b3105310321063b8a2b5b1a58675b275a1756572a0726072b052b071a05171b03170b3107210b1a571a5b0a5b275a1753172b052a051a1b072a0327071207210a2b572b5a0b5b1a571a5b2758073b052a1b072a0b3a7b2a687b5a2b5a0b5b1a5b0a5ba75a672b052a1b0b2a0 box30328_29_gram611_run0_eq (run_from_eq row30328Orientation.signs 32 9 0x8765876386538732653282a063708730763063b8a8b782b680b6607386536072653272a06370b3105310321063b8a2b5b1a58675b275a1756572a0726072b052b071a05171b03170b3107210b1a571a5b0a5 box30328_29_gram611_run32_eq (box30328_29_gram611_run64_eq))

def box30328_29_gram611 : Tree 12 := .close 73 0x8765876386538732653282a063708730763063b8a8b782b680b6607386536072653272a06370b3105310321063b8a2b5b1a58675b275a1756572a0726072b052b071a05171b03170b3107210b1a571a5b0a5b275a1753172b052a051a1b072a0327071207210a2b572b5a0b5b1a571a5b2758073b052a1b072a0b3a7b2a687b5a2b5a0b5b1a5b0a5ba75a672b052a1b0b2a0
private theorem box30328_29_gram611_checked : box30328_29_gram611.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram609_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram611_run (by decide +kernel)

def box30328_29_gram609 : Tree 12 := .split 10 0x72b5a0b5b0a5b052b2a0b052b2a0a0b5b0522150 5 7 (-139431499210143) box30328_29_gram610 box30328_29_gram611
private theorem box30328_29_gram609_checked : box30328_29_gram609.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram608_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram609_run box30328_29_gram609_left_eq box30328_29_gram609_right_eq box30328_29_gram610_checked box30328_29_gram611_checked

private def box30328_29_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram608_right.bind (run row30328Orientation.signs 27 0x637063a2607272a071303120a2b5a0b5b052a1b0b2a03270a2b5a0b5b0a5b052b2a0a2b5a0b5b052b2a0a2b572b5b2a0a0b5b0a52150))).map Grid.toRows)
private def box30328_29_gram612_run0 : Option (Grid 12) := box30328_29_gram612_run0Rows.map Grid.ofRows
private theorem box30328_29_gram612_run0_eq : (box30328_29_gram608_right.bind (run row30328Orientation.signs 27 0x637063a2607272a071303120a2b5a0b5b052a1b0b2a03270a2b5a0b5b0a5b052b2a0a2b5a0b5b052b2a0a2b572b5b2a0a0b5b0a52150)) = box30328_29_gram612_run0 := by decide +kernel

private theorem box30328_29_gram612_run : box30328_29_gram608_right.bind (run row30328Orientation.signs 27 0x637063a2607272a071303120a2b5a0b5b052a1b0b2a03270a2b5a0b5b0a5b052b2a0a2b5a0b5b052b2a0a2b572b5b2a0a0b5b0a52150) = box30328_29_gram612_run0 :=
  box30328_29_gram612_run0_eq

private def box30328_29_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram612_run0 0 0 5 7 (-139431499210143) false).map Grid.toRows)
private def box30328_29_gram612_left : Option (Grid 12) := box30328_29_gram612_leftRows.map Grid.ofRows
private theorem box30328_29_gram612_left_eq : splitChild? row30328Orientation.signs box30328_29_gram612_run0 0 0 5 7 (-139431499210143) false = box30328_29_gram612_left := by decide +kernel

private def box30328_29_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram612_run0 0 0 5 7 (-139431499210143) true).map Grid.toRows)
private def box30328_29_gram612_right : Option (Grid 12) := box30328_29_gram612_rightRows.map Grid.ofRows
private theorem box30328_29_gram612_right_eq : splitChild? row30328Orientation.signs box30328_29_gram612_run0 0 0 5 7 (-139431499210143) true = box30328_29_gram612_right := by decide +kernel

private def box30328_29_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram612_left.bind (run row30328Orientation.signs 32 0x70868076768586758765807360736052653287b0873063b86587b3a5867380738753805282a08730b3105310321063b882b686738073805287b082a063703170b31063b882b6a2b5a0b5b1a586738073b3a2a37231726072b052805287b0a1b0b2a082a06370327063b8a8b7b3a782b6a2b572b5a0b571a5b0a5ba7586738073a8538753a37260725370327072507150))).map Grid.toRows)
private def box30328_29_gram613_run0 : Option (Grid 12) := box30328_29_gram613_run0Rows.map Grid.ofRows
private theorem box30328_29_gram613_run0_eq : (box30328_29_gram612_left.bind (run row30328Orientation.signs 32 0x70868076768586758765807360736052653287b0873063b86587b3a5867380738753805282a08730b3105310321063b882b686738073805287b082a063703170b31063b882b6a2b5a0b5b1a586738073b3a2a37231726072b052805287b0a1b0b2a082a06370327063b8a8b7b3a782b6a2b572b5a0b571a5b0a5ba7586738073a8538753a37260725370327072507150)) = box30328_29_gram613_run0 := by decide +kernel

private def box30328_29_gram613_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram613_run0.bind (run row30328Orientation.signs 32 0x70868076768586758765807360736052653287b0873063b86587b3a5867380738753805282a08730b3105310321063b882b686738073805287b082a063703170b31063b882b6a2b5a0b5b1a586738073))).map Grid.toRows)
private def box30328_29_gram613_run32 : Option (Grid 12) := box30328_29_gram613_run32Rows.map Grid.ofRows
private theorem box30328_29_gram613_run32_eq : (box30328_29_gram613_run0.bind (run row30328Orientation.signs 32 0x70868076768586758765807360736052653287b0873063b86587b3a5867380738753805282a08730b3105310321063b882b686738073805287b082a063703170b31063b882b6a2b5a0b5b1a586738073)) = box30328_29_gram613_run32 := by decide +kernel

private def box30328_29_gram613_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram613_run32.bind (run row30328Orientation.signs 8 0x70868076768586758765807360736052))).map Grid.toRows)
private def box30328_29_gram613_run64 : Option (Grid 12) := box30328_29_gram613_run64Rows.map Grid.ofRows
private theorem box30328_29_gram613_run64_eq : (box30328_29_gram613_run32.bind (run row30328Orientation.signs 8 0x70868076768586758765807360736052)) = box30328_29_gram613_run64 := by decide +kernel

private theorem box30328_29_gram613_run : box30328_29_gram612_left.bind (run row30328Orientation.signs 72 0x70868076768586758765807360736052653287b0873063b86587b3a5867380738753805282a08730b3105310321063b882b686738073805287b082a063703170b31063b882b6a2b5a0b5b1a586738073b3a2a37231726072b052805287b0a1b0b2a082a06370327063b8a8b7b3a782b6a2b572b5a0b571a5b0a5ba7586738073a8538753a37260725370327072507150) = box30328_29_gram613_run64 :=
  run_from_eq row30328Orientation.signs 32 40 0x70868076768586758765807360736052653287b0873063b86587b3a5867380738753805282a08730b3105310321063b882b686738073805287b082a063703170b31063b882b6a2b5a0b5b1a586738073b3a2a37231726072b052805287b0a1b0b2a082a06370327063b8a8b7b3a782b6a2b572b5a0b571a5b0a5ba7586738073a8538753a37260725370327072507150 box30328_29_gram613_run0_eq (run_from_eq row30328Orientation.signs 32 8 0x70868076768586758765807360736052653287b0873063b86587b3a5867380738753805282a08730b3105310321063b882b686738073805287b082a063703170b31063b882b6a2b5a0b5b1a586738073 box30328_29_gram613_run32_eq (box30328_29_gram613_run64_eq))

def box30328_29_gram613 : Tree 12 := .close 72 0x70868076768586758765807360736052653287b0873063b86587b3a5867380738753805282a08730b3105310321063b882b686738073805287b082a063703170b31063b882b6a2b5a0b5b1a586738073b3a2a37231726072b052805287b0a1b0b2a082a06370327063b8a8b7b3a782b6a2b572b5a0b571a5b0a5ba7586738073a8538753a37260725370327072507150
private theorem box30328_29_gram613_checked : box30328_29_gram613.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram612_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram613_run (by decide +kernel)

private def box30328_29_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram612_right.bind (run row30328Orientation.signs 32 0x765353828572873282a0327072607630652063b8a8b782b6a2b58765807360738753865365726532b3105310321063b88673637031707130b31063b8a0b5b1a58673b3a2a37231726072b05287b0a1b0b2a072a03270b3a7a2b572b5a0b5b1a571a5b0a5ba75b275))).map Grid.toRows)
private def box30328_29_gram614_run0 : Option (Grid 12) := box30328_29_gram614_run0Rows.map Grid.ofRows
private theorem box30328_29_gram614_run0_eq : (box30328_29_gram612_right.bind (run row30328Orientation.signs 32 0x765353828572873282a0327072607630652063b8a8b782b6a2b58765807360738753865365726532b3105310321063b88673637031707130b31063b8a0b5b1a58673b3a2a37231726072b05287b0a1b0b2a072a03270b3a7a2b572b5a0b5b1a571a5b0a5ba75b275)) = box30328_29_gram614_run0 := by decide +kernel

private def box30328_29_gram614_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram614_run0.bind (run row30328Orientation.signs 20 0x765353828572873282a0327072607630652063b8a8b782b6a2b58765807360738753865365726532))).map Grid.toRows)
private def box30328_29_gram614_run32 : Option (Grid 12) := box30328_29_gram614_run32Rows.map Grid.ofRows
private theorem box30328_29_gram614_run32_eq : (box30328_29_gram614_run0.bind (run row30328Orientation.signs 20 0x765353828572873282a0327072607630652063b8a8b782b6a2b58765807360738753865365726532)) = box30328_29_gram614_run32 := by decide +kernel

private theorem box30328_29_gram614_run : box30328_29_gram612_right.bind (run row30328Orientation.signs 52 0x765353828572873282a0327072607630652063b8a8b782b6a2b58765807360738753865365726532b3105310321063b88673637031707130b31063b8a0b5b1a58673b3a2a37231726072b05287b0a1b0b2a072a03270b3a7a2b572b5a0b5b1a571a5b0a5ba75b275) = box30328_29_gram614_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x765353828572873282a0327072607630652063b8a8b782b6a2b58765807360738753865365726532b3105310321063b88673637031707130b31063b8a0b5b1a58673b3a2a37231726072b05287b0a1b0b2a072a03270b3a7a2b572b5a0b5b1a571a5b0a5ba75b275 box30328_29_gram614_run0_eq (box30328_29_gram614_run32_eq)

def box30328_29_gram614 : Tree 12 := .close 52 0x765353828572873282a0327072607630652063b8a8b782b6a2b58765807360738753865365726532b3105310321063b88673637031707130b31063b8a0b5b1a58673b3a2a37231726072b05287b0a1b0b2a072a03270b3a7a2b572b5a0b5b1a571a5b0a5ba75b275
private theorem box30328_29_gram614_checked : box30328_29_gram614.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram612_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram614_run (by decide +kernel)

def box30328_29_gram612 : Tree 12 := .split 27 0x637063a2607272a071303120a2b5a0b5b052a1b0b2a03270a2b5a0b5b0a5b052b2a0a2b5a0b5b052b2a0a2b572b5b2a0a0b5b0a52150 5 7 (-139431499210143) box30328_29_gram613 box30328_29_gram614
private theorem box30328_29_gram612_checked : box30328_29_gram612.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram608_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram612_run box30328_29_gram612_left_eq box30328_29_gram612_right_eq box30328_29_gram613_checked box30328_29_gram614_checked

def box30328_29_gram608 : Tree 12 := .split 6 0xb052b2a6a672637272a03270 0 5 (175578991040255) box30328_29_gram609 box30328_29_gram612
private theorem box30328_29_gram608_checked : box30328_29_gram608.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram607_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram608_run box30328_29_gram608_left_eq box30328_29_gram608_right_eq box30328_29_gram609_checked box30328_29_gram612_checked

private def box30328_29_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram607_right.bind (run row30328Orientation.signs 20 0x6370a2b572b563a26072b052b2a072a0a8b7a2b5a0b5b05287b0b2a0b0a7b0a5a073637232707230))).map Grid.toRows)
private def box30328_29_gram615_run0 : Option (Grid 12) := box30328_29_gram615_run0Rows.map Grid.ofRows
private theorem box30328_29_gram615_run0_eq : (box30328_29_gram607_right.bind (run row30328Orientation.signs 20 0x6370a2b572b563a26072b052b2a072a0a8b7a2b5a0b5b05287b0b2a0b0a7b0a5a073637232707230)) = box30328_29_gram615_run0 := by decide +kernel

private theorem box30328_29_gram615_run : box30328_29_gram607_right.bind (run row30328Orientation.signs 20 0x6370a2b572b563a26072b052b2a072a0a8b7a2b5a0b5b05287b0b2a0b0a7b0a5a073637232707230) = box30328_29_gram615_run0 :=
  box30328_29_gram615_run0_eq

private def box30328_29_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram615_run0 0 0 0 5 (175578991040255) false).map Grid.toRows)
private def box30328_29_gram615_left : Option (Grid 12) := box30328_29_gram615_leftRows.map Grid.ofRows
private theorem box30328_29_gram615_left_eq : splitChild? row30328Orientation.signs box30328_29_gram615_run0 0 0 0 5 (175578991040255) false = box30328_29_gram615_left := by decide +kernel

private def box30328_29_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram615_run0 0 0 0 5 (175578991040255) true).map Grid.toRows)
private def box30328_29_gram615_right : Option (Grid 12) := box30328_29_gram615_rightRows.map Grid.ofRows
private theorem box30328_29_gram615_right_eq : splitChild? row30328Orientation.signs box30328_29_gram615_run0 0 0 0 5 (175578991040255) true = box30328_29_gram615_right := by decide +kernel

private def box30328_29_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram615_left.bind (run row30328Orientation.signs 32 0xa2b5a0b58073a853a672a3726072b05287b0a1b0b2a072a032a063705310a2b5a0b5b1a5b0a58073a37231726072b05287b0a1b0b2a072a032a0a2b5a0b5b1a571a5b0a58073a372b052a1b0b2a032a0a37272a032a071303120a0b5a372b05253702150))).map Grid.toRows)
private def box30328_29_gram616_run0 : Option (Grid 12) := box30328_29_gram616_run0Rows.map Grid.ofRows
private theorem box30328_29_gram616_run0_eq : (box30328_29_gram615_left.bind (run row30328Orientation.signs 32 0xa2b5a0b58073a853a672a3726072b05287b0a1b0b2a072a032a063705310a2b5a0b5b1a5b0a58073a37231726072b05287b0a1b0b2a072a032a0a2b5a0b5b1a571a5b0a58073a372b052a1b0b2a032a0a37272a032a071303120a0b5a372b05253702150)) = box30328_29_gram616_run0 := by decide +kernel

private def box30328_29_gram616_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram616_run0.bind (run row30328Orientation.signs 18 0xa2b5a0b58073a853a672a3726072b05287b0a1b0b2a072a032a063705310a2b5a0b5b1a5))).map Grid.toRows)
private def box30328_29_gram616_run32 : Option (Grid 12) := box30328_29_gram616_run32Rows.map Grid.ofRows
private theorem box30328_29_gram616_run32_eq : (box30328_29_gram616_run0.bind (run row30328Orientation.signs 18 0xa2b5a0b58073a853a672a3726072b05287b0a1b0b2a072a032a063705310a2b5a0b5b1a5)) = box30328_29_gram616_run32 := by decide +kernel

private theorem box30328_29_gram616_run : box30328_29_gram615_left.bind (run row30328Orientation.signs 50 0xa2b5a0b58073a853a672a3726072b05287b0a1b0b2a072a032a063705310a2b5a0b5b1a5b0a58073a37231726072b05287b0a1b0b2a072a032a0a2b5a0b5b1a571a5b0a58073a372b052a1b0b2a032a0a37272a032a071303120a0b5a372b05253702150) = box30328_29_gram616_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0xa2b5a0b58073a853a672a3726072b05287b0a1b0b2a072a032a063705310a2b5a0b5b1a5b0a58073a37231726072b05287b0a1b0b2a072a032a0a2b5a0b5b1a571a5b0a58073a372b052a1b0b2a032a0a37272a032a071303120a0b5a372b05253702150 box30328_29_gram616_run0_eq (box30328_29_gram616_run32_eq)

private def box30328_29_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram616_run32 0 0 5 7 (-139431499210143) false).map Grid.toRows)
private def box30328_29_gram616_left : Option (Grid 12) := box30328_29_gram616_leftRows.map Grid.ofRows
private theorem box30328_29_gram616_left_eq : splitChild? row30328Orientation.signs box30328_29_gram616_run32 0 0 5 7 (-139431499210143) false = box30328_29_gram616_left := by decide +kernel

private def box30328_29_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram616_run32 0 0 5 7 (-139431499210143) true).map Grid.toRows)
private def box30328_29_gram616_right : Option (Grid 12) := box30328_29_gram616_rightRows.map Grid.ofRows
private theorem box30328_29_gram616_right_eq : splitChild? row30328Orientation.signs box30328_29_gram616_run32 0 0 5 7 (-139431499210143) true = box30328_29_gram616_right := by decide +kernel

private def box30328_29_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram616_left.bind (run row30328Orientation.signs 32 0x7680867087608730763063b88675876580736073805260528732653287b082a032a08730b310531063b882b6a2b5a0b5b1a586738073a8536572a372b052805287b0a1b0b2a082a072a032a063703170b310531063b8a8b782b6a2b5a0b5b1a586738073a853a37231726072b05287b0a1b0b3a0b2a072a032a063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75b27580738753a37286a0b3a032a053707150))).map Grid.toRows)
private def box30328_29_gram617_run0 : Option (Grid 12) := box30328_29_gram617_run0Rows.map Grid.ofRows
private theorem box30328_29_gram617_run0_eq : (box30328_29_gram616_left.bind (run row30328Orientation.signs 32 0x7680867087608730763063b88675876580736073805260528732653287b082a032a08730b310531063b882b6a2b5a0b5b1a586738073a8536572a372b052805287b0a1b0b2a082a072a032a063703170b310531063b8a8b782b6a2b5a0b5b1a586738073a853a37231726072b05287b0a1b0b3a0b2a072a032a063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75b27580738753a37286a0b3a032a053707150)) = box30328_29_gram617_run0 := by decide +kernel

private def box30328_29_gram617_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram617_run0.bind (run row30328Orientation.signs 32 0x7680867087608730763063b88675876580736073805260528732653287b082a032a08730b310531063b882b6a2b5a0b5b1a586738073a8536572a372b052805287b0a1b0b2a082a072a032a063703170b310531063b8a8b782b6a2b5a0b5))).map Grid.toRows)
private def box30328_29_gram617_run32 : Option (Grid 12) := box30328_29_gram617_run32Rows.map Grid.ofRows
private theorem box30328_29_gram617_run32_eq : (box30328_29_gram617_run0.bind (run row30328Orientation.signs 32 0x7680867087608730763063b88675876580736073805260528732653287b082a032a08730b310531063b882b6a2b5a0b5b1a586738073a8536572a372b052805287b0a1b0b2a082a072a032a063703170b310531063b8a8b782b6a2b5a0b5)) = box30328_29_gram617_run32 := by decide +kernel

private def box30328_29_gram617_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram617_run32.bind (run row30328Orientation.signs 15 0x7680867087608730763063b88675876580736073805260528732653287b0))).map Grid.toRows)
private def box30328_29_gram617_run64 : Option (Grid 12) := box30328_29_gram617_run64Rows.map Grid.ofRows
private theorem box30328_29_gram617_run64_eq : (box30328_29_gram617_run32.bind (run row30328Orientation.signs 15 0x7680867087608730763063b88675876580736073805260528732653287b0)) = box30328_29_gram617_run64 := by decide +kernel

private theorem box30328_29_gram617_run : box30328_29_gram616_left.bind (run row30328Orientation.signs 79 0x7680867087608730763063b88675876580736073805260528732653287b082a032a08730b310531063b882b6a2b5a0b5b1a586738073a8536572a372b052805287b0a1b0b2a082a072a032a063703170b310531063b8a8b782b6a2b5a0b5b1a586738073a853a37231726072b05287b0a1b0b3a0b2a072a032a063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75b27580738753a37286a0b3a032a053707150) = box30328_29_gram617_run64 :=
  run_from_eq row30328Orientation.signs 32 47 0x7680867087608730763063b88675876580736073805260528732653287b082a032a08730b310531063b882b6a2b5a0b5b1a586738073a8536572a372b052805287b0a1b0b2a082a072a032a063703170b310531063b8a8b782b6a2b5a0b5b1a586738073a853a37231726072b05287b0a1b0b3a0b2a072a032a063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75b27580738753a37286a0b3a032a053707150 box30328_29_gram617_run0_eq (run_from_eq row30328Orientation.signs 32 15 0x7680867087608730763063b88675876580736073805260528732653287b082a032a08730b310531063b882b6a2b5a0b5b1a586738073a8536572a372b052805287b0a1b0b2a082a072a032a063703170b310531063b8a8b782b6a2b5a0b5 box30328_29_gram617_run32_eq (box30328_29_gram617_run64_eq))

def box30328_29_gram617 : Tree 12 := .close 79 0x7680867087608730763063b88675876580736073805260528732653287b082a032a08730b310531063b882b6a2b5a0b5b1a586738073a8536572a372b052805287b0a1b0b2a082a072a032a063703170b310531063b8a8b782b6a2b5a0b5b1a586738073a853a37231726072b05287b0a1b0b3a0b2a072a032a063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75b27580738753a37286a0b3a032a053707150
private theorem box30328_29_gram617_checked : box30328_29_gram617.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram616_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram617_run (by decide +kernel)

private def box30328_29_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram616_right.bind (run row30328Orientation.signs 32 0x7685867587658763653232a0637087307630531063b8a3b7607386538052653282a032a063703170b310531063b853a782b6a2b5a0b5b1a5b2758673807360736572a37231726072b05287b0a1b072a032a07130b31063b8b3a7a2b572b5a0b5b1a571a5b0a5ba758675b27565723172b3a032a07130))).map Grid.toRows)
private def box30328_29_gram618_run0 : Option (Grid 12) := box30328_29_gram618_run0Rows.map Grid.ofRows
private theorem box30328_29_gram618_run0_eq : (box30328_29_gram616_right.bind (run row30328Orientation.signs 32 0x7685867587658763653232a0637087307630531063b8a3b7607386538052653282a032a063703170b310531063b853a782b6a2b5a0b5b1a5b2758673807360736572a37231726072b05287b0a1b072a032a07130b31063b8b3a7a2b572b5a0b5b1a571a5b0a5ba758675b27565723172b3a032a07130)) = box30328_29_gram618_run0 := by decide +kernel

private def box30328_29_gram618_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram618_run0.bind (run row30328Orientation.signs 27 0x7685867587658763653232a0637087307630531063b8a3b7607386538052653282a032a063703170b310531063b853a782b6a2b5a0b5))).map Grid.toRows)
private def box30328_29_gram618_run32 : Option (Grid 12) := box30328_29_gram618_run32Rows.map Grid.ofRows
private theorem box30328_29_gram618_run32_eq : (box30328_29_gram618_run0.bind (run row30328Orientation.signs 27 0x7685867587658763653232a0637087307630531063b8a3b7607386538052653282a032a063703170b310531063b853a782b6a2b5a0b5)) = box30328_29_gram618_run32 := by decide +kernel

private theorem box30328_29_gram618_run : box30328_29_gram616_right.bind (run row30328Orientation.signs 59 0x7685867587658763653232a0637087307630531063b8a3b7607386538052653282a032a063703170b310531063b853a782b6a2b5a0b5b1a5b2758673807360736572a37231726072b05287b0a1b072a032a07130b31063b8b3a7a2b572b5a0b5b1a571a5b0a5ba758675b27565723172b3a032a07130) = box30328_29_gram618_run32 :=
  run_from_eq row30328Orientation.signs 32 27 0x7685867587658763653232a0637087307630531063b8a3b7607386538052653282a032a063703170b310531063b853a782b6a2b5a0b5b1a5b2758673807360736572a37231726072b05287b0a1b072a032a07130b31063b8b3a7a2b572b5a0b5b1a571a5b0a5ba758675b27565723172b3a032a07130 box30328_29_gram618_run0_eq (box30328_29_gram618_run32_eq)

def box30328_29_gram618 : Tree 12 := .close 59 0x7685867587658763653232a0637087307630531063b8a3b7607386538052653282a032a063703170b310531063b853a782b6a2b5a0b5b1a5b2758673807360736572a37231726072b05287b0a1b072a032a07130b31063b8b3a7a2b572b5a0b5b1a571a5b0a5ba758675b27565723172b3a032a07130
private theorem box30328_29_gram618_checked : box30328_29_gram618.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram616_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram618_run (by decide +kernel)

def box30328_29_gram616 : Tree 12 := .split 50 0xa2b5a0b58073a853a672a3726072b05287b0a1b0b2a072a032a063705310a2b5a0b5b1a5b0a58073a37231726072b05287b0a1b0b2a072a032a0a2b5a0b5b1a571a5b0a58073a372b052a1b0b2a032a0a37272a032a071303120a0b5a372b05253702150 5 7 (-139431499210143) box30328_29_gram617 box30328_29_gram618
private theorem box30328_29_gram616_checked : box30328_29_gram616.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram615_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram616_run box30328_29_gram616_left_eq box30328_29_gram616_right_eq box30328_29_gram617_checked box30328_29_gram618_checked

private def box30328_29_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram615_right.bind (run row30328Orientation.signs 32 0x8073805287b082a0a85082b6a2b5a0b5b0a580738672b0528052873287b0b2a082a072a032a0873082b6a2b5a0b58073a372b052805287b086a0b2a082a072a032a0a370a8b782b6a2b5a0b5b0a586738073a853a672a3726072b05287b0b2a072a0a0b5b0a55370))).map Grid.toRows)
private def box30328_29_gram619_run0 : Option (Grid 12) := box30328_29_gram619_run0Rows.map Grid.ofRows
private theorem box30328_29_gram619_run0_eq : (box30328_29_gram615_right.bind (run row30328Orientation.signs 32 0x8073805287b082a0a85082b6a2b5a0b5b0a580738672b0528052873287b0b2a082a072a032a0873082b6a2b5a0b58073a372b052805287b086a0b2a082a072a032a0a370a8b782b6a2b5a0b5b0a586738073a853a672a3726072b05287b0b2a072a0a0b5b0a55370)) = box30328_29_gram619_run0 := by decide +kernel

private def box30328_29_gram619_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram619_run0.bind (run row30328Orientation.signs 20 0x8073805287b082a0a85082b6a2b5a0b5b0a580738672b0528052873287b0b2a082a072a032a08730))).map Grid.toRows)
private def box30328_29_gram619_run32 : Option (Grid 12) := box30328_29_gram619_run32Rows.map Grid.ofRows
private theorem box30328_29_gram619_run32_eq : (box30328_29_gram619_run0.bind (run row30328Orientation.signs 20 0x8073805287b082a0a85082b6a2b5a0b5b0a580738672b0528052873287b0b2a082a072a032a08730)) = box30328_29_gram619_run32 := by decide +kernel

private theorem box30328_29_gram619_run : box30328_29_gram615_right.bind (run row30328Orientation.signs 52 0x8073805287b082a0a85082b6a2b5a0b5b0a580738672b0528052873287b0b2a082a072a032a0873082b6a2b5a0b58073a372b052805287b086a0b2a082a072a032a0a370a8b782b6a2b5a0b5b0a586738073a853a672a3726072b05287b0b2a072a0a0b5b0a55370) = box30328_29_gram619_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x8073805287b082a0a85082b6a2b5a0b5b0a580738672b0528052873287b0b2a082a072a032a0873082b6a2b5a0b58073a372b052805287b086a0b2a082a072a032a0a370a8b782b6a2b5a0b5b0a586738073a853a672a3726072b05287b0b2a072a0a0b5b0a55370 box30328_29_gram619_run0_eq (box30328_29_gram619_run32_eq)

def box30328_29_gram619 : Tree 12 := .close 52 0x8073805287b082a0a85082b6a2b5a0b5b0a580738672b0528052873287b0b2a082a072a032a0873082b6a2b5a0b58073a372b052805287b086a0b2a082a072a032a0a370a8b782b6a2b5a0b5b0a586738073a853a672a3726072b05287b0b2a072a0a0b5b0a55370
private theorem box30328_29_gram619_checked : box30328_29_gram619.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram615_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram619_run (by decide +kernel)

def box30328_29_gram615 : Tree 12 := .split 20 0x6370a2b572b563a26072b052b2a072a0a8b7a2b5a0b5b05287b0b2a0b0a7b0a5a073637232707230 0 5 (175578991040255) box30328_29_gram616 box30328_29_gram619
private theorem box30328_29_gram615_checked : box30328_29_gram615.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram607_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram615_run box30328_29_gram615_left_eq box30328_29_gram615_right_eq box30328_29_gram616_checked box30328_29_gram619_checked

def box30328_29_gram607 : Tree 12 := .split 12 0x72a072b5a0b5b052b2a0a0b5b0a565a7b0a7a0b5b2a5ba75 0 7 (108078129635756) box30328_29_gram608 box30328_29_gram615
private theorem box30328_29_gram607_checked : box30328_29_gram607.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram599_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram607_run box30328_29_gram607_left_eq box30328_29_gram607_right_eq box30328_29_gram608_checked box30328_29_gram615_checked

def box30328_29_gram599 : Tree 12 := .split 1 0xa073 5 7 (-149416916714766) box30328_29_gram600 box30328_29_gram607
theorem box30328_29_gram599_checked : box30328_29_gram599.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram573_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram599_run box30328_29_gram599_left_eq box30328_29_gram599_right_eq box30328_29_gram600_checked box30328_29_gram607_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
