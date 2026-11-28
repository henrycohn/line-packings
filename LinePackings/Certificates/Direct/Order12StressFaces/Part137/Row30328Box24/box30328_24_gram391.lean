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
private theorem box30328_24_gram391_run : box30328_24_gram390_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram390_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram390_left

private def box30328_24_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram390_left 0 0 0 5 (185678623163833) false).map Grid.toRows)
private def box30328_24_gram391_left : Option (Grid 12) := box30328_24_gram391_leftRows.map Grid.ofRows
private theorem box30328_24_gram391_left_eq : splitChild? row30328Orientation.signs box30328_24_gram390_left 0 0 0 5 (185678623163833) false = box30328_24_gram391_left := by decide +kernel

private def box30328_24_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram390_left 0 0 0 5 (185678623163833) true).map Grid.toRows)
private def box30328_24_gram391_right : Option (Grid 12) := box30328_24_gram391_rightRows.map Grid.ofRows
private theorem box30328_24_gram391_right_eq : splitChild? row30328Orientation.signs box30328_24_gram390_left 0 0 0 5 (185678623163833) true = box30328_24_gram391_right := by decide +kernel

private theorem box30328_24_gram392_run : box30328_24_gram391_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram391_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram391_left

private def box30328_24_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram391_left 0 0 0 7 (94769787918475) false).map Grid.toRows)
private def box30328_24_gram392_left : Option (Grid 12) := box30328_24_gram392_leftRows.map Grid.ofRows
private theorem box30328_24_gram392_left_eq : splitChild? row30328Orientation.signs box30328_24_gram391_left 0 0 0 7 (94769787918475) false = box30328_24_gram392_left := by decide +kernel

private def box30328_24_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram391_left 0 0 0 7 (94769787918475) true).map Grid.toRows)
private def box30328_24_gram392_right : Option (Grid 12) := box30328_24_gram392_rightRows.map Grid.ofRows
private theorem box30328_24_gram392_right_eq : splitChild? row30328Orientation.signs box30328_24_gram391_left 0 0 0 7 (94769787918475) true = box30328_24_gram392_right := by decide +kernel

private theorem box30328_24_gram393_run : box30328_24_gram392_left.bind (run row30328Orientation.signs 0 0x0) = box30328_24_gram392_left :=
  run_from_zero row30328Orientation.signs 0 box30328_24_gram392_left

private def box30328_24_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram392_left 0 0 5 7 (-187768606334403) false).map Grid.toRows)
private def box30328_24_gram393_left : Option (Grid 12) := box30328_24_gram393_leftRows.map Grid.ofRows
private theorem box30328_24_gram393_left_eq : splitChild? row30328Orientation.signs box30328_24_gram392_left 0 0 5 7 (-187768606334403) false = box30328_24_gram393_left := by decide +kernel

private def box30328_24_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram392_left 0 0 5 7 (-187768606334403) true).map Grid.toRows)
private def box30328_24_gram393_right : Option (Grid 12) := box30328_24_gram393_rightRows.map Grid.ofRows
private theorem box30328_24_gram393_right_eq : splitChild? row30328Orientation.signs box30328_24_gram392_left 0 0 5 7 (-187768606334403) true = box30328_24_gram393_right := by decide +kernel

private def box30328_24_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram393_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_24_gram394_run0 : Option (Grid 12) := box30328_24_gram394_run0Rows.map Grid.ofRows
private theorem box30328_24_gram394_run0_eq : (box30328_24_gram393_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_24_gram394_run0 := by decide +kernel

private theorem box30328_24_gram394_run : box30328_24_gram393_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_24_gram394_run0 :=
  box30328_24_gram394_run0_eq

def box30328_24_gram394 : Tree 12 := .close 1 0x7150
private theorem box30328_24_gram394_checked : box30328_24_gram394.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram393_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram394_run (by decide +kernel)

private def box30328_24_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram393_right.bind (run row30328Orientation.signs 27 0x72b571a5b0a5a1b0b2a0a0b5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_24_gram395_run0 : Option (Grid 12) := box30328_24_gram395_run0Rows.map Grid.ofRows
private theorem box30328_24_gram395_run0_eq : (box30328_24_gram393_right.bind (run row30328Orientation.signs 27 0x72b571a5b0a5a1b0b2a0a0b5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_24_gram395_run0 := by decide +kernel

private theorem box30328_24_gram395_run : box30328_24_gram393_right.bind (run row30328Orientation.signs 27 0x72b571a5b0a5a1b0b2a0a0b5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_24_gram395_run0 :=
  box30328_24_gram395_run0_eq

private def box30328_24_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram395_run0 0 0 0 5 (174315018758163) false).map Grid.toRows)
private def box30328_24_gram395_left : Option (Grid 12) := box30328_24_gram395_leftRows.map Grid.ofRows
private theorem box30328_24_gram395_left_eq : splitChild? row30328Orientation.signs box30328_24_gram395_run0 0 0 0 5 (174315018758163) false = box30328_24_gram395_left := by decide +kernel

private def box30328_24_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram395_run0 0 0 0 5 (174315018758163) true).map Grid.toRows)
private def box30328_24_gram395_right : Option (Grid 12) := box30328_24_gram395_rightRows.map Grid.ofRows
private theorem box30328_24_gram395_right_eq : splitChild? row30328Orientation.signs box30328_24_gram395_run0 0 0 0 5 (174315018758163) true = box30328_24_gram395_right := by decide +kernel

private def box30328_24_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram395_left.bind (run row30328Orientation.signs 24 0xb0a56072b052a051a1b0b2a072a0a8b7a0b5b0a5b052b2a06372a051a1b072a072b5a0b5b052a051a1b0b2a032702150))).map Grid.toRows)
private def box30328_24_gram396_run0 : Option (Grid 12) := box30328_24_gram396_run0Rows.map Grid.ofRows
private theorem box30328_24_gram396_run0_eq : (box30328_24_gram395_left.bind (run row30328Orientation.signs 24 0xb0a56072b052a051a1b0b2a072a0a8b7a0b5b0a5b052b2a06372a051a1b072a072b5a0b5b052a051a1b0b2a032702150)) = box30328_24_gram396_run0 := by decide +kernel

private theorem box30328_24_gram396_run : box30328_24_gram395_left.bind (run row30328Orientation.signs 24 0xb0a56072b052a051a1b0b2a072a0a8b7a0b5b0a5b052b2a06372a051a1b072a072b5a0b5b052a051a1b0b2a032702150) = box30328_24_gram396_run0 :=
  box30328_24_gram396_run0_eq

private def box30328_24_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram396_run0 0 0 0 7 (83406183512805) false).map Grid.toRows)
private def box30328_24_gram396_left : Option (Grid 12) := box30328_24_gram396_leftRows.map Grid.ofRows
private theorem box30328_24_gram396_left_eq : splitChild? row30328Orientation.signs box30328_24_gram396_run0 0 0 0 7 (83406183512805) false = box30328_24_gram396_left := by decide +kernel

private def box30328_24_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram396_run0 0 0 0 7 (83406183512805) true).map Grid.toRows)
private def box30328_24_gram396_right : Option (Grid 12) := box30328_24_gram396_rightRows.map Grid.ofRows
private theorem box30328_24_gram396_right_eq : splitChild? row30328Orientation.signs box30328_24_gram396_run0 0 0 0 7 (83406183512805) true = box30328_24_gram396_right := by decide +kernel

private def box30328_24_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram396_left.bind (run row30328Orientation.signs 30 0x706360526385658353828532653263b882b6865382536532321063b853b7b3a58673827387536572b3706370b3105310607231703120327071b072a0))).map Grid.toRows)
private def box30328_24_gram397_run0 : Option (Grid 12) := box30328_24_gram397_run0Rows.map Grid.ofRows
private theorem box30328_24_gram397_run0_eq : (box30328_24_gram396_left.bind (run row30328Orientation.signs 30 0x706360526385658353828532653263b882b6865382536532321063b853b7b3a58673827387536572b3706370b3105310607231703120327071b072a0)) = box30328_24_gram397_run0 := by decide +kernel

private theorem box30328_24_gram397_run : box30328_24_gram396_left.bind (run row30328Orientation.signs 30 0x706360526385658353828532653263b882b6865382536532321063b853b7b3a58673827387536572b3706370b3105310607231703120327071b072a0) = box30328_24_gram397_run0 :=
  box30328_24_gram397_run0_eq

def box30328_24_gram397 : Tree 12 := .close 30 0x706360526385658353828532653263b882b6865382536532321063b853b7b3a58673827387536572b3706370b3105310607231703120327071b072a0
private theorem box30328_24_gram397_checked : box30328_24_gram397.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram396_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram397_run (by decide +kernel)

private def box30328_24_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram396_right.bind (run row30328Orientation.signs 32 0x87608730763063b88073607380526052653287b086708250873063b86587b38782768073805287b08670873082b680738672805287b0873082b680738672805287b0873082b686728052873082b68673805263b882b68673825382a063708230652063b886738073a85387536072b3a0a3706370537032707250))).map Grid.toRows)
private def box30328_24_gram398_run0 : Option (Grid 12) := box30328_24_gram398_run0Rows.map Grid.ofRows
private theorem box30328_24_gram398_run0_eq : (box30328_24_gram396_right.bind (run row30328Orientation.signs 32 0x87608730763063b88073607380526052653287b086708250873063b86587b38782768073805287b08670873082b680738672805287b0873082b680738672805287b0873082b686728052873082b68673805263b882b68673825382a063708230652063b886738073a85387536072b3a0a3706370537032707250)) = box30328_24_gram398_run0 := by decide +kernel

private def box30328_24_gram398_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram398_run0.bind (run row30328Orientation.signs 29 0x87608730763063b88073607380526052653287b086708250873063b86587b38782768073805287b08670873082b680738672805287b0873082b6))).map Grid.toRows)
private def box30328_24_gram398_run32 : Option (Grid 12) := box30328_24_gram398_run32Rows.map Grid.ofRows
private theorem box30328_24_gram398_run32_eq : (box30328_24_gram398_run0.bind (run row30328Orientation.signs 29 0x87608730763063b88073607380526052653287b086708250873063b86587b38782768073805287b08670873082b680738672805287b0873082b6)) = box30328_24_gram398_run32 := by decide +kernel

private theorem box30328_24_gram398_run : box30328_24_gram396_right.bind (run row30328Orientation.signs 61 0x87608730763063b88073607380526052653287b086708250873063b86587b38782768073805287b08670873082b680738672805287b0873082b680738672805287b0873082b686728052873082b68673805263b882b68673825382a063708230652063b886738073a85387536072b3a0a3706370537032707250) = box30328_24_gram398_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x87608730763063b88073607380526052653287b086708250873063b86587b38782768073805287b08670873082b680738672805287b0873082b680738672805287b0873082b686728052873082b68673805263b882b68673825382a063708230652063b886738073a85387536072b3a0a3706370537032707250 box30328_24_gram398_run0_eq (box30328_24_gram398_run32_eq)

def box30328_24_gram398 : Tree 12 := .close 61 0x87608730763063b88073607380526052653287b086708250873063b86587b38782768073805287b08670873082b680738672805287b0873082b680738672805287b0873082b686728052873082b68673805263b882b68673825382a063708230652063b886738073a85387536072b3a0a3706370537032707250
private theorem box30328_24_gram398_checked : box30328_24_gram398.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram396_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram398_run (by decide +kernel)

def box30328_24_gram396 : Tree 12 := .split 24 0xb0a56072b052a051a1b0b2a072a0a8b7a0b5b0a5b052b2a06372a051a1b072a072b5a0b5b052a051a1b0b2a032702150 0 7 (83406183512805) box30328_24_gram397 box30328_24_gram398
private theorem box30328_24_gram396_checked : box30328_24_gram396.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram395_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram396_run box30328_24_gram396_left_eq box30328_24_gram396_right_eq box30328_24_gram397_checked box30328_24_gram398_checked

private def box30328_24_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram395_right.bind (run row30328Orientation.signs 32 0xb0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051ba21a1b0b2a0a0b5b0a5b052a051b2a082a0a8b7a0b5b0a582738073a85387536372a172607253703270725071502150))).map Grid.toRows)
private def box30328_24_gram399_run0 : Option (Grid 12) := box30328_24_gram399_run0Rows.map Grid.ofRows
private theorem box30328_24_gram399_run0_eq : (box30328_24_gram395_right.bind (run row30328Orientation.signs 32 0xb0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051ba21a1b0b2a0a0b5b0a5b052a051b2a082a0a8b7a0b5b0a582738073a85387536372a172607253703270725071502150)) = box30328_24_gram399_run0 := by decide +kernel

private def box30328_24_gram399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram399_run0.bind (run row30328Orientation.signs 7 0xb0a5b052a051a1b0b2a0a0b5b0a5))).map Grid.toRows)
private def box30328_24_gram399_run32 : Option (Grid 12) := box30328_24_gram399_run32Rows.map Grid.ofRows
private theorem box30328_24_gram399_run32_eq : (box30328_24_gram399_run0.bind (run row30328Orientation.signs 7 0xb0a5b052a051a1b0b2a0a0b5b0a5)) = box30328_24_gram399_run32 := by decide +kernel

private theorem box30328_24_gram399_run : box30328_24_gram395_right.bind (run row30328Orientation.signs 39 0xb0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051ba21a1b0b2a0a0b5b0a5b052a051b2a082a0a8b7a0b5b0a582738073a85387536372a172607253703270725071502150) = box30328_24_gram399_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0xb0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051ba21a1b0b2a0a0b5b0a5b052a051b2a082a0a8b7a0b5b0a582738073a85387536372a172607253703270725071502150 box30328_24_gram399_run0_eq (box30328_24_gram399_run32_eq)

private def box30328_24_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram399_run32 0 0 0 7 (83406183512805) false).map Grid.toRows)
private def box30328_24_gram399_left : Option (Grid 12) := box30328_24_gram399_leftRows.map Grid.ofRows
private theorem box30328_24_gram399_left_eq : splitChild? row30328Orientation.signs box30328_24_gram399_run32 0 0 0 7 (83406183512805) false = box30328_24_gram399_left := by decide +kernel

private def box30328_24_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_24_gram399_run32 0 0 0 7 (83406183512805) true).map Grid.toRows)
private def box30328_24_gram399_right : Option (Grid 12) := box30328_24_gram399_rightRows.map Grid.ofRows
private theorem box30328_24_gram399_right_eq : splitChild? row30328Orientation.signs box30328_24_gram399_run32 0 0 0 7 (83406183512805) true = box30328_24_gram399_right := by decide +kernel

private def box30328_24_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram399_left.bind (run row30328Orientation.signs 32 0x50626587607387535382873063b882b6b3a586738073875382538052b370b3105310321063b882b6b0a58653b352b052a051a1b0b2a0b370637031706520312063b8a0b5b0a586738753825365726072b352b052a051ba21a1b0b2a0b37063705370327072507150))).map Grid.toRows)
private def box30328_24_gram400_run0 : Option (Grid 12) := box30328_24_gram400_run0Rows.map Grid.ofRows
private theorem box30328_24_gram400_run0_eq : (box30328_24_gram399_left.bind (run row30328Orientation.signs 32 0x50626587607387535382873063b882b6b3a586738073875382538052b370b3105310321063b882b6b0a58653b352b052a051a1b0b2a0b370637031706520312063b8a0b5b0a586738753825365726072b352b052a051ba21a1b0b2a0b37063705370327072507150)) = box30328_24_gram400_run0 := by decide +kernel

private def box30328_24_gram400_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram400_run0.bind (run row30328Orientation.signs 20 0x50626587607387535382873063b882b6b3a586738073875382538052b370b3105310321063b882b6))).map Grid.toRows)
private def box30328_24_gram400_run32 : Option (Grid 12) := box30328_24_gram400_run32Rows.map Grid.ofRows
private theorem box30328_24_gram400_run32_eq : (box30328_24_gram400_run0.bind (run row30328Orientation.signs 20 0x50626587607387535382873063b882b6b3a586738073875382538052b370b3105310321063b882b6)) = box30328_24_gram400_run32 := by decide +kernel

private theorem box30328_24_gram400_run : box30328_24_gram399_left.bind (run row30328Orientation.signs 52 0x50626587607387535382873063b882b6b3a586738073875382538052b370b3105310321063b882b6b0a58653b352b052a051a1b0b2a0b370637031706520312063b8a0b5b0a586738753825365726072b352b052a051ba21a1b0b2a0b37063705370327072507150) = box30328_24_gram400_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x50626587607387535382873063b882b6b3a586738073875382538052b370b3105310321063b882b6b0a58653b352b052a051a1b0b2a0b370637031706520312063b8a0b5b0a586738753825365726072b352b052a051ba21a1b0b2a0b37063705370327072507150 box30328_24_gram400_run0_eq (box30328_24_gram400_run32_eq)

def box30328_24_gram400 : Tree 12 := .close 52 0x50626587607387535382873063b882b6b3a586738073875382538052b370b3105310321063b882b6b0a58653b352b052a051a1b0b2a0b370637031706520312063b8a0b5b0a586738753825365726072b352b052a051ba21a1b0b2a0b37063705370327072507150
private theorem box30328_24_gram400_checked : box30328_24_gram400.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram399_left = true :=
  Tree.checkToFrom_close_eq box30328_24_gram400_run (by decide +kernel)

private def box30328_24_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram399_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_24_gram401_run0 : Option (Grid 12) := box30328_24_gram401_run0Rows.map Grid.ofRows
private theorem box30328_24_gram401_run0_eq : (box30328_24_gram399_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_24_gram401_run0 := by decide +kernel

private theorem box30328_24_gram401_run : box30328_24_gram399_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_24_gram401_run0 :=
  box30328_24_gram401_run0_eq

def box30328_24_gram401 : Tree 12 := .close 1 0x7150
private theorem box30328_24_gram401_checked : box30328_24_gram401.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram399_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram401_run (by decide +kernel)

def box30328_24_gram399 : Tree 12 := .split 39 0xb0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051ba21a1b0b2a0a0b5b0a5b052a051b2a082a0a8b7a0b5b0a582738073a85387536372a172607253703270725071502150 0 7 (83406183512805) box30328_24_gram400 box30328_24_gram401
private theorem box30328_24_gram399_checked : box30328_24_gram399.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram395_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram399_run box30328_24_gram399_left_eq box30328_24_gram399_right_eq box30328_24_gram400_checked box30328_24_gram401_checked

def box30328_24_gram395 : Tree 12 := .split 27 0x72b571a5b0a5a1b0b2a0a0b5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (174315018758163) box30328_24_gram396 box30328_24_gram399
private theorem box30328_24_gram395_checked : box30328_24_gram395.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram393_right = true :=
  Tree.checkToFrom_split_eq box30328_24_gram395_run box30328_24_gram395_left_eq box30328_24_gram395_right_eq box30328_24_gram396_checked box30328_24_gram399_checked

def box30328_24_gram393 : Tree 12 := .split 0 0x0 5 7 (-187768606334403) box30328_24_gram394 box30328_24_gram395
private theorem box30328_24_gram393_checked : box30328_24_gram393.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram392_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram393_run box30328_24_gram393_left_eq box30328_24_gram393_right_eq box30328_24_gram394_checked box30328_24_gram395_checked

private def box30328_24_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram392_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_24_gram402_run0 : Option (Grid 12) := box30328_24_gram402_run0Rows.map Grid.ofRows
private theorem box30328_24_gram402_run0_eq : (box30328_24_gram392_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_24_gram402_run0 := by decide +kernel

private theorem box30328_24_gram402_run : box30328_24_gram392_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_24_gram402_run0 :=
  box30328_24_gram402_run0_eq

def box30328_24_gram402 : Tree 12 := .close 1 0x7150
private theorem box30328_24_gram402_checked : box30328_24_gram402.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram392_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram402_run (by decide +kernel)

def box30328_24_gram392 : Tree 12 := .split 0 0x0 0 7 (94769787918475) box30328_24_gram393 box30328_24_gram402
private theorem box30328_24_gram392_checked : box30328_24_gram392.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram391_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram392_run box30328_24_gram392_left_eq box30328_24_gram392_right_eq box30328_24_gram393_checked box30328_24_gram402_checked

private def box30328_24_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_24_gram391_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_24_gram403_run0 : Option (Grid 12) := box30328_24_gram403_run0Rows.map Grid.ofRows
private theorem box30328_24_gram403_run0_eq : (box30328_24_gram391_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_24_gram403_run0 := by decide +kernel

private theorem box30328_24_gram403_run : box30328_24_gram391_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_24_gram403_run0 :=
  box30328_24_gram403_run0_eq

def box30328_24_gram403 : Tree 12 := .close 1 0x7150
private theorem box30328_24_gram403_checked : box30328_24_gram403.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram391_right = true :=
  Tree.checkToFrom_close_eq box30328_24_gram403_run (by decide +kernel)

def box30328_24_gram391 : Tree 12 := .split 0 0x0 0 5 (185678623163833) box30328_24_gram392 box30328_24_gram403
theorem box30328_24_gram391_checked : box30328_24_gram391.checkToFrom row30328Orientation.signs (fun _ => false) box30328_24_gram390_left = true :=
  Tree.checkToFrom_split_eq box30328_24_gram391_run box30328_24_gram391_left_eq box30328_24_gram391_right_eq box30328_24_gram392_checked box30328_24_gram403_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
