module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

/-! # Gram checks for row 30328 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_23_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram432_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_23_gram452_run0 : Option (Grid 12) := box30328_23_gram452_run0Rows.map Grid.ofRows
private theorem box30328_23_gram452_run0_eq : (box30328_23_gram432_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_23_gram452_run0 := by decide +kernel

private theorem box30328_23_gram452_run : box30328_23_gram432_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_23_gram452_run0 :=
  box30328_23_gram452_run0_eq

private def box30328_23_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram452_run0 0 0 5 7 (-145926923221783) false).map Grid.toRows)
private def box30328_23_gram452_left : Option (Grid 12) := box30328_23_gram452_leftRows.map Grid.ofRows
private theorem box30328_23_gram452_left_eq : splitChild? row30328Orientation.signs box30328_23_gram452_run0 0 0 5 7 (-145926923221783) false = box30328_23_gram452_left := by decide +kernel

private def box30328_23_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram452_run0 0 0 5 7 (-145926923221783) true).map Grid.toRows)
private def box30328_23_gram452_right : Option (Grid 12) := box30328_23_gram452_rightRows.map Grid.ofRows
private theorem box30328_23_gram452_right_eq : splitChild? row30328Orientation.signs box30328_23_gram452_run0 0 0 5 7 (-145926923221783) true = box30328_23_gram452_right := by decide +kernel

private def box30328_23_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram452_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_23_gram453_run0 : Option (Grid 12) := box30328_23_gram453_run0Rows.map Grid.ofRows
private theorem box30328_23_gram453_run0_eq : (box30328_23_gram452_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_23_gram453_run0 := by decide +kernel

private theorem box30328_23_gram453_run : box30328_23_gram452_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_23_gram453_run0 :=
  box30328_23_gram453_run0_eq

def box30328_23_gram453 : Tree 12 := .close 1 0x7150
private theorem box30328_23_gram453_checked : box30328_23_gram453.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram452_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram453_run (by decide +kernel)

private def box30328_23_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram452_right.bind (run row30328Orientation.signs 9 0x63723270b3a772b5b2a0a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_23_gram454_run0 : Option (Grid 12) := box30328_23_gram454_run0Rows.map Grid.ofRows
private theorem box30328_23_gram454_run0_eq : (box30328_23_gram452_right.bind (run row30328Orientation.signs 9 0x63723270b3a772b5b2a0a0b5b0a5ba75b075)) = box30328_23_gram454_run0 := by decide +kernel

private theorem box30328_23_gram454_run : box30328_23_gram452_right.bind (run row30328Orientation.signs 9 0x63723270b3a772b5b2a0a0b5b0a5ba75b075) = box30328_23_gram454_run0 :=
  box30328_23_gram454_run0_eq

private def box30328_23_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram454_run0 0 0 0 5 (196834908364254) false).map Grid.toRows)
private def box30328_23_gram454_left : Option (Grid 12) := box30328_23_gram454_leftRows.map Grid.ofRows
private theorem box30328_23_gram454_left_eq : splitChild? row30328Orientation.signs box30328_23_gram454_run0 0 0 0 5 (196834908364254) false = box30328_23_gram454_left := by decide +kernel

private def box30328_23_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram454_run0 0 0 0 5 (196834908364254) true).map Grid.toRows)
private def box30328_23_gram454_right : Option (Grid 12) := box30328_23_gram454_rightRows.map Grid.ofRows
private theorem box30328_23_gram454_right_eq : splitChild? row30328Orientation.signs box30328_23_gram454_run0 0 0 0 5 (196834908364254) true = box30328_23_gram454_right := by decide +kernel

private def box30328_23_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram454_left.bind (run row30328Orientation.signs 16 0xb2a0a8b7a2b571a5b0a580736072b05287b0a1b0b2a072a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_23_gram455_run0 : Option (Grid 12) := box30328_23_gram455_run0Rows.map Grid.ofRows
private theorem box30328_23_gram455_run0_eq : (box30328_23_gram454_left.bind (run row30328Orientation.signs 16 0xb2a0a8b7a2b571a5b0a580736072b05287b0a1b0b2a072a0a0b5b0a5b0522150)) = box30328_23_gram455_run0 := by decide +kernel

private theorem box30328_23_gram455_run : box30328_23_gram454_left.bind (run row30328Orientation.signs 16 0xb2a0a8b7a2b571a5b0a580736072b05287b0a1b0b2a072a0a0b5b0a5b0522150) = box30328_23_gram455_run0 :=
  box30328_23_gram455_run0_eq

private def box30328_23_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram455_run0 0 0 0 7 (105745263104631) false).map Grid.toRows)
private def box30328_23_gram455_left : Option (Grid 12) := box30328_23_gram455_leftRows.map Grid.ofRows
private theorem box30328_23_gram455_left_eq : splitChild? row30328Orientation.signs box30328_23_gram455_run0 0 0 0 7 (105745263104631) false = box30328_23_gram455_left := by decide +kernel

private def box30328_23_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram455_run0 0 0 0 7 (105745263104631) true).map Grid.toRows)
private def box30328_23_gram455_right : Option (Grid 12) := box30328_23_gram455_rightRows.map Grid.ofRows
private theorem box30328_23_gram455_right_eq : splitChild? row30328Orientation.signs box30328_23_gram455_run0 0 0 0 7 (105745263104631) true = box30328_23_gram455_right := by decide +kernel

private def box30328_23_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram455_left.bind (run row30328Orientation.signs 32 0x65206587876560736532873063b8b3a5867380738753a372805282a08730b3105310321063b882b6b1a586738073a853a172805287b031707130531063b882b6b3763172805282a08670637032707130652063b882b6b376a85365723172607272a08670a3706370537032707250))).map Grid.toRows)
private def box30328_23_gram456_run0 : Option (Grid 12) := box30328_23_gram456_run0Rows.map Grid.ofRows
private theorem box30328_23_gram456_run0_eq : (box30328_23_gram455_left.bind (run row30328Orientation.signs 32 0x65206587876560736532873063b8b3a5867380738753a372805282a08730b3105310321063b882b6b1a586738073a853a172805287b031707130531063b882b6b3763172805282a08670637032707130652063b882b6b376a85365723172607272a08670a3706370537032707250)) = box30328_23_gram456_run0 := by decide +kernel

private def box30328_23_gram456_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram456_run0.bind (run row30328Orientation.signs 23 0x65206587876560736532873063b8b3a5867380738753a372805282a08730b3105310321063b882b6b1a586738073))).map Grid.toRows)
private def box30328_23_gram456_run32 : Option (Grid 12) := box30328_23_gram456_run32Rows.map Grid.ofRows
private theorem box30328_23_gram456_run32_eq : (box30328_23_gram456_run0.bind (run row30328Orientation.signs 23 0x65206587876560736532873063b8b3a5867380738753a372805282a08730b3105310321063b882b6b1a586738073)) = box30328_23_gram456_run32 := by decide +kernel

private theorem box30328_23_gram456_run : box30328_23_gram455_left.bind (run row30328Orientation.signs 55 0x65206587876560736532873063b8b3a5867380738753a372805282a08730b3105310321063b882b6b1a586738073a853a172805287b031707130531063b882b6b3763172805282a08670637032707130652063b882b6b376a85365723172607272a08670a3706370537032707250) = box30328_23_gram456_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x65206587876560736532873063b8b3a5867380738753a372805282a08730b3105310321063b882b6b1a586738073a853a172805287b031707130531063b882b6b3763172805282a08670637032707130652063b882b6b376a85365723172607272a08670a3706370537032707250 box30328_23_gram456_run0_eq (box30328_23_gram456_run32_eq)

def box30328_23_gram456 : Tree 12 := .close 55 0x65206587876560736532873063b8b3a5867380738753a372805282a08730b3105310321063b882b6b1a586738073a853a172805287b031707130531063b882b6b3763172805282a08670637032707130652063b882b6b376a85365723172607272a08670a3706370537032707250
private theorem box30328_23_gram456_checked : box30328_23_gram456.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram455_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram456_run (by decide +kernel)

private def box30328_23_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram455_right.bind (run row30328Orientation.signs 32 0xa860a850a820852082b6a2b586738073a67287628052b2a082a08670637063b8a8b782b6a2b5a0b5b3a5b0a5b275b075a0738073a8536072b35287b08670a370537032707250))).map Grid.toRows)
private def box30328_23_gram457_run0 : Option (Grid 12) := box30328_23_gram457_run0Rows.map Grid.ofRows
private theorem box30328_23_gram457_run0_eq : (box30328_23_gram455_right.bind (run row30328Orientation.signs 32 0xa860a850a820852082b6a2b586738073a67287628052b2a082a08670637063b8a8b782b6a2b5a0b5b3a5b0a5b275b075a0738073a8536072b35287b08670a370537032707250)) = box30328_23_gram457_run0 := by decide +kernel

private def box30328_23_gram457_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram457_run0.bind (run row30328Orientation.signs 3 0xa860a850a820))).map Grid.toRows)
private def box30328_23_gram457_run32 : Option (Grid 12) := box30328_23_gram457_run32Rows.map Grid.ofRows
private theorem box30328_23_gram457_run32_eq : (box30328_23_gram457_run0.bind (run row30328Orientation.signs 3 0xa860a850a820)) = box30328_23_gram457_run32 := by decide +kernel

private theorem box30328_23_gram457_run : box30328_23_gram455_right.bind (run row30328Orientation.signs 35 0xa860a850a820852082b6a2b586738073a67287628052b2a082a08670637063b8a8b782b6a2b5a0b5b3a5b0a5b275b075a0738073a8536072b35287b08670a370537032707250) = box30328_23_gram457_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0xa860a850a820852082b6a2b586738073a67287628052b2a082a08670637063b8a8b782b6a2b5a0b5b3a5b0a5b275b075a0738073a8536072b35287b08670a370537032707250 box30328_23_gram457_run0_eq (box30328_23_gram457_run32_eq)

def box30328_23_gram457 : Tree 12 := .close 35 0xa860a850a820852082b6a2b586738073a67287628052b2a082a08670637063b8a8b782b6a2b5a0b5b3a5b0a5b275b075a0738073a8536072b35287b08670a370537032707250
private theorem box30328_23_gram457_checked : box30328_23_gram457.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram455_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram457_run (by decide +kernel)

def box30328_23_gram455 : Tree 12 := .split 16 0xb2a0a8b7a2b571a5b0a580736072b05287b0a1b0b2a072a0a0b5b0a5b0522150 0 7 (105745263104631) box30328_23_gram456 box30328_23_gram457
private theorem box30328_23_gram455_checked : box30328_23_gram455.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram454_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram455_run box30328_23_gram455_left_eq box30328_23_gram455_right_eq box30328_23_gram456_checked box30328_23_gram457_checked

private def box30328_23_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram454_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_23_gram458_run0 : Option (Grid 12) := box30328_23_gram458_run0Rows.map Grid.ofRows
private theorem box30328_23_gram458_run0_eq : (box30328_23_gram454_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_23_gram458_run0 := by decide +kernel

private theorem box30328_23_gram458_run : box30328_23_gram454_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_23_gram458_run0 :=
  box30328_23_gram458_run0_eq

def box30328_23_gram458 : Tree 12 := .close 1 0x7150
private theorem box30328_23_gram458_checked : box30328_23_gram458.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram454_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram458_run (by decide +kernel)

def box30328_23_gram454 : Tree 12 := .split 9 0x63723270b3a772b5b2a0a0b5b0a5ba75b075 0 5 (196834908364254) box30328_23_gram455 box30328_23_gram458
private theorem box30328_23_gram454_checked : box30328_23_gram454.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram452_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram454_run box30328_23_gram454_left_eq box30328_23_gram454_right_eq box30328_23_gram455_checked box30328_23_gram458_checked

def box30328_23_gram452 : Tree 12 := .split 1 0xa073 5 7 (-145926923221783) box30328_23_gram453 box30328_23_gram454
theorem box30328_23_gram452_checked : box30328_23_gram452.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram432_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram452_run box30328_23_gram452_left_eq box30328_23_gram452_right_eq box30328_23_gram453_checked box30328_23_gram454_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
