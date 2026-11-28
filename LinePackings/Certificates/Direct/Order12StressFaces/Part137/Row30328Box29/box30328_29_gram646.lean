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
private def box30328_29_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram620_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_29_gram646_run0 : Option (Grid 12) := box30328_29_gram646_run0Rows.map Grid.ofRows
private theorem box30328_29_gram646_run0_eq : (box30328_29_gram620_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_29_gram646_run0 := by decide +kernel

private theorem box30328_29_gram646_run : box30328_29_gram620_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_29_gram646_run0 :=
  box30328_29_gram646_run0_eq

private def box30328_29_gram646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram646_run0 0 0 5 7 (-149416916714766) false).map Grid.toRows)
private def box30328_29_gram646_left : Option (Grid 12) := box30328_29_gram646_leftRows.map Grid.ofRows
private theorem box30328_29_gram646_left_eq : splitChild? row30328Orientation.signs box30328_29_gram646_run0 0 0 5 7 (-149416916714766) false = box30328_29_gram646_left := by decide +kernel

private def box30328_29_gram646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram646_run0 0 0 5 7 (-149416916714766) true).map Grid.toRows)
private def box30328_29_gram646_right : Option (Grid 12) := box30328_29_gram646_rightRows.map Grid.ofRows
private theorem box30328_29_gram646_right_eq : splitChild? row30328Orientation.signs box30328_29_gram646_run0 0 0 5 7 (-149416916714766) true = box30328_29_gram646_right := by decide +kernel

private def box30328_29_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram646_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram647_run0 : Option (Grid 12) := box30328_29_gram647_run0Rows.map Grid.ofRows
private theorem box30328_29_gram647_run0_eq : (box30328_29_gram646_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram647_run0 := by decide +kernel

private theorem box30328_29_gram647_run : box30328_29_gram646_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram647_run0 :=
  box30328_29_gram647_run0_eq

def box30328_29_gram647 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram647_checked : box30328_29_gram647.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram646_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram647_run (by decide +kernel)

private def box30328_29_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram646_right.bind (run row30328Orientation.signs 30 0x82b686a0a853a672607272b5b2a082a0a370a8b7b0a782b6a2b5a0b5807387b0b2a0b0a7a2b5a0b5b0a5b2a0b0a7a0b5b0a5ba75b075a075a8535370))).map Grid.toRows)
private def box30328_29_gram648_run0 : Option (Grid 12) := box30328_29_gram648_run0Rows.map Grid.ofRows
private theorem box30328_29_gram648_run0_eq : (box30328_29_gram646_right.bind (run row30328Orientation.signs 30 0x82b686a0a853a672607272b5b2a082a0a370a8b7b0a782b6a2b5a0b5807387b0b2a0b0a7a2b5a0b5b0a5b2a0b0a7a0b5b0a5ba75b075a075a8535370)) = box30328_29_gram648_run0 := by decide +kernel

private theorem box30328_29_gram648_run : box30328_29_gram646_right.bind (run row30328Orientation.signs 30 0x82b686a0a853a672607272b5b2a082a0a370a8b7b0a782b6a2b5a0b5807387b0b2a0b0a7a2b5a0b5b0a5b2a0b0a7a0b5b0a5ba75b075a075a8535370) = box30328_29_gram648_run0 :=
  box30328_29_gram648_run0_eq

private def box30328_29_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram648_run0 0 0 0 5 (198079278175089) false).map Grid.toRows)
private def box30328_29_gram648_left : Option (Grid 12) := box30328_29_gram648_leftRows.map Grid.ofRows
private theorem box30328_29_gram648_left_eq : splitChild? row30328Orientation.signs box30328_29_gram648_run0 0 0 0 5 (198079278175089) false = box30328_29_gram648_left := by decide +kernel

private def box30328_29_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram648_run0 0 0 0 5 (198079278175089) true).map Grid.toRows)
private def box30328_29_gram648_right : Option (Grid 12) := box30328_29_gram648_rightRows.map Grid.ofRows
private theorem box30328_29_gram648_right_eq : splitChild? row30328Orientation.signs box30328_29_gram648_run0 0 0 0 5 (198079278175089) true = box30328_29_gram648_right := by decide +kernel

private def box30328_29_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram648_left.bind (run row30328Orientation.signs 32 0x52808250852082b680738672805287b082a0873082b680738672805287b082a0873082b6a2b5b0a58073a8538672a372805287b0b2a082a0873082b68073805287b082a08670873082b68073805287b082a08670873082b6a2b5a0b58073b052805287b086a0b2a082a0a8b782b6a2b5a0b5b0a58073b052805287b086a0b2a082a0a0b5b0a5a853a672a3726072b0528052537032707250))).map Grid.toRows)
private def box30328_29_gram649_run0 : Option (Grid 12) := box30328_29_gram649_run0Rows.map Grid.ofRows
private theorem box30328_29_gram649_run0_eq : (box30328_29_gram648_left.bind (run row30328Orientation.signs 32 0x52808250852082b680738672805287b082a0873082b680738672805287b082a0873082b6a2b5b0a58073a8538672a372805287b0b2a082a0873082b68073805287b082a08670873082b68073805287b082a08670873082b6a2b5a0b58073b052805287b086a0b2a082a0a8b782b6a2b5a0b5b0a58073b052805287b086a0b2a082a0a0b5b0a5a853a672a3726072b0528052537032707250)) = box30328_29_gram649_run0 := by decide +kernel

private def box30328_29_gram649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram649_run0.bind (run row30328Orientation.signs 32 0x52808250852082b680738672805287b082a0873082b680738672805287b082a0873082b6a2b5b0a58073a8538672a372805287b0b2a082a0873082b68073805287b082a08670873082b68073805287b082a08670873082b6))).map Grid.toRows)
private def box30328_29_gram649_run32 : Option (Grid 12) := box30328_29_gram649_run32Rows.map Grid.ofRows
private theorem box30328_29_gram649_run32_eq : (box30328_29_gram649_run0.bind (run row30328Orientation.signs 32 0x52808250852082b680738672805287b082a0873082b680738672805287b082a0873082b6a2b5b0a58073a8538672a372805287b0b2a082a0873082b68073805287b082a08670873082b68073805287b082a08670873082b6)) = box30328_29_gram649_run32 := by decide +kernel

private def box30328_29_gram649_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram649_run32.bind (run row30328Orientation.signs 12 0x52808250852082b680738672805287b082a0873082b68073))).map Grid.toRows)
private def box30328_29_gram649_run64 : Option (Grid 12) := box30328_29_gram649_run64Rows.map Grid.ofRows
private theorem box30328_29_gram649_run64_eq : (box30328_29_gram649_run32.bind (run row30328Orientation.signs 12 0x52808250852082b680738672805287b082a0873082b68073)) = box30328_29_gram649_run64 := by decide +kernel

private theorem box30328_29_gram649_run : box30328_29_gram648_left.bind (run row30328Orientation.signs 76 0x52808250852082b680738672805287b082a0873082b680738672805287b082a0873082b6a2b5b0a58073a8538672a372805287b0b2a082a0873082b68073805287b082a08670873082b68073805287b082a08670873082b6a2b5a0b58073b052805287b086a0b2a082a0a8b782b6a2b5a0b5b0a58073b052805287b086a0b2a082a0a0b5b0a5a853a672a3726072b0528052537032707250) = box30328_29_gram649_run64 :=
  run_from_eq row30328Orientation.signs 32 44 0x52808250852082b680738672805287b082a0873082b680738672805287b082a0873082b6a2b5b0a58073a8538672a372805287b0b2a082a0873082b68073805287b082a08670873082b68073805287b082a08670873082b6a2b5a0b58073b052805287b086a0b2a082a0a8b782b6a2b5a0b5b0a58073b052805287b086a0b2a082a0a0b5b0a5a853a672a3726072b0528052537032707250 box30328_29_gram649_run0_eq (run_from_eq row30328Orientation.signs 32 12 0x52808250852082b680738672805287b082a0873082b680738672805287b082a0873082b6a2b5b0a58073a8538672a372805287b0b2a082a0873082b68073805287b082a08670873082b68073805287b082a08670873082b6 box30328_29_gram649_run32_eq (box30328_29_gram649_run64_eq))

def box30328_29_gram649 : Tree 12 := .close 76 0x52808250852082b680738672805287b082a0873082b680738672805287b082a0873082b6a2b5b0a58073a8538672a372805287b0b2a082a0873082b68073805287b082a08670873082b68073805287b082a08670873082b6a2b5a0b58073b052805287b086a0b2a082a0a8b782b6a2b5a0b5b0a58073b052805287b086a0b2a082a0a0b5b0a5a853a672a3726072b0528052537032707250
private theorem box30328_29_gram649_checked : box30328_29_gram649.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram648_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram649_run (by decide +kernel)

private def box30328_29_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram648_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_29_gram650_run0 : Option (Grid 12) := box30328_29_gram650_run0Rows.map Grid.ofRows
private theorem box30328_29_gram650_run0_eq : (box30328_29_gram648_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_29_gram650_run0 := by decide +kernel

private theorem box30328_29_gram650_run : box30328_29_gram648_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_29_gram650_run0 :=
  box30328_29_gram650_run0_eq

def box30328_29_gram650 : Tree 12 := .close 1 0x7150
private theorem box30328_29_gram650_checked : box30328_29_gram650.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram648_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram650_run (by decide +kernel)

def box30328_29_gram648 : Tree 12 := .split 30 0x82b686a0a853a672607272b5b2a082a0a370a8b7b0a782b6a2b5a0b5807387b0b2a0b0a7a2b5a0b5b0a5b2a0b0a7a0b5b0a5ba75b075a075a8535370 0 5 (198079278175089) box30328_29_gram649 box30328_29_gram650
private theorem box30328_29_gram648_checked : box30328_29_gram648.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram646_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram648_run box30328_29_gram648_left_eq box30328_29_gram648_right_eq box30328_29_gram649_checked box30328_29_gram650_checked

def box30328_29_gram646 : Tree 12 := .split 1 0xa073 5 7 (-149416916714766) box30328_29_gram647 box30328_29_gram648
theorem box30328_29_gram646_checked : box30328_29_gram646.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram620_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram646_run box30328_29_gram646_left_eq box30328_29_gram646_right_eq box30328_29_gram647_checked box30328_29_gram648_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
