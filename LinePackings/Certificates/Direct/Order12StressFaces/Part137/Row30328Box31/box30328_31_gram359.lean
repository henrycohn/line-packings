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
private def box30328_31_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram331_right.bind (run row30328Orientation.signs 11 0x72b5b052a051a1b0b2a0a0b5b0a5b0524251a0512150))).map Grid.toRows)
private def box30328_31_gram359_run0 : Option (Grid 12) := box30328_31_gram359_run0Rows.map Grid.ofRows
private theorem box30328_31_gram359_run0_eq : (box30328_31_gram331_right.bind (run row30328Orientation.signs 11 0x72b5b052a051a1b0b2a0a0b5b0a5b0524251a0512150)) = box30328_31_gram359_run0 := by decide +kernel

private theorem box30328_31_gram359_run : box30328_31_gram331_right.bind (run row30328Orientation.signs 11 0x72b5b052a051a1b0b2a0a0b5b0a5b0524251a0512150) = box30328_31_gram359_run0 :=
  box30328_31_gram359_run0_eq

private def box30328_31_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram359_run0 0 0 0 7 (86448839603442) false).map Grid.toRows)
private def box30328_31_gram359_left : Option (Grid 12) := box30328_31_gram359_leftRows.map Grid.ofRows
private theorem box30328_31_gram359_left_eq : splitChild? row30328Orientation.signs box30328_31_gram359_run0 0 0 0 7 (86448839603442) false = box30328_31_gram359_left := by decide +kernel

private def box30328_31_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram359_run0 0 0 0 7 (86448839603442) true).map Grid.toRows)
private def box30328_31_gram359_right : Option (Grid 12) := box30328_31_gram359_rightRows.map Grid.ofRows
private theorem box30328_31_gram359_right_eq : splitChild? row30328Orientation.signs box30328_31_gram359_run0 0 0 0 7 (86448839603442) true = box30328_31_gram359_right := by decide +kernel

private def box30328_31_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram359_left.bind (run row30328Orientation.signs 4 0x637272a032a0a370))).map Grid.toRows)
private def box30328_31_gram360_run0 : Option (Grid 12) := box30328_31_gram360_run0Rows.map Grid.ofRows
private theorem box30328_31_gram360_run0_eq : (box30328_31_gram359_left.bind (run row30328Orientation.signs 4 0x637272a032a0a370)) = box30328_31_gram360_run0 := by decide +kernel

private theorem box30328_31_gram360_run : box30328_31_gram359_left.bind (run row30328Orientation.signs 4 0x637272a032a0a370) = box30328_31_gram360_run0 :=
  box30328_31_gram360_run0_eq

private def box30328_31_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram360_run0 0 0 5 7 (-199853574764677) false).map Grid.toRows)
private def box30328_31_gram360_left : Option (Grid 12) := box30328_31_gram360_leftRows.map Grid.ofRows
private theorem box30328_31_gram360_left_eq : splitChild? row30328Orientation.signs box30328_31_gram360_run0 0 0 5 7 (-199853574764677) false = box30328_31_gram360_left := by decide +kernel

private def box30328_31_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram360_run0 0 0 5 7 (-199853574764677) true).map Grid.toRows)
private def box30328_31_gram360_right : Option (Grid 12) := box30328_31_gram360_rightRows.map Grid.ofRows
private theorem box30328_31_gram360_right_eq : splitChild? row30328Orientation.signs box30328_31_gram360_run0 0 0 5 7 (-199853574764677) true = box30328_31_gram360_right := by decide +kernel

private def box30328_31_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram360_left.bind (run row30328Orientation.signs 20 0x53b786b1a6b065b065a0b370637031b76172607271b0b3a072a0a370a8b572b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_31_gram361_run0 : Option (Grid 12) := box30328_31_gram361_run0Rows.map Grid.ofRows
private theorem box30328_31_gram361_run0_eq : (box30328_31_gram360_left.bind (run row30328Orientation.signs 20 0x53b786b1a6b065b065a0b370637031b76172607271b0b3a072a0a370a8b572b5a0b571a5b0a5ba75)) = box30328_31_gram361_run0 := by decide +kernel

private theorem box30328_31_gram361_run : box30328_31_gram360_left.bind (run row30328Orientation.signs 20 0x53b786b1a6b065b065a0b370637031b76172607271b0b3a072a0a370a8b572b5a0b571a5b0a5ba75) = box30328_31_gram361_run0 :=
  box30328_31_gram361_run0_eq

private def box30328_31_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram361_run0 0 0 0 5 (136869301531349) false).map Grid.toRows)
private def box30328_31_gram361_left : Option (Grid 12) := box30328_31_gram361_leftRows.map Grid.ofRows
private theorem box30328_31_gram361_left_eq : splitChild? row30328Orientation.signs box30328_31_gram361_run0 0 0 0 5 (136869301531349) false = box30328_31_gram361_left := by decide +kernel

private def box30328_31_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram361_run0 0 0 0 5 (136869301531349) true).map Grid.toRows)
private def box30328_31_gram361_right : Option (Grid 12) := box30328_31_gram361_rightRows.map Grid.ofRows
private theorem box30328_31_gram361_right_eq : splitChild? row30328Orientation.signs box30328_31_gram361_run0 0 0 0 5 (136869301531349) true = box30328_31_gram361_right := by decide +kernel

private def box30328_31_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram361_left.bind (run row30328Orientation.signs 24 0x63b882b6865353b731b763a274b1a6b065b0b370b250a250b150b41086baa0b571a5b0a5a853b052a0515370a1502150))).map Grid.toRows)
private def box30328_31_gram362_run0 : Option (Grid 12) := box30328_31_gram362_run0Rows.map Grid.ofRows
private theorem box30328_31_gram362_run0_eq : (box30328_31_gram361_left.bind (run row30328Orientation.signs 24 0x63b882b6865353b731b763a274b1a6b065b0b370b250a250b150b41086baa0b571a5b0a5a853b052a0515370a1502150)) = box30328_31_gram362_run0 := by decide +kernel

private theorem box30328_31_gram362_run : box30328_31_gram361_left.bind (run row30328Orientation.signs 24 0x63b882b6865353b731b763a274b1a6b065b0b370b250a250b150b41086baa0b571a5b0a5a853b052a0515370a1502150) = box30328_31_gram362_run0 :=
  box30328_31_gram362_run0_eq

private def box30328_31_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram362_run0 0 0 0 7 (80846566055897) false).map Grid.toRows)
private def box30328_31_gram362_left : Option (Grid 12) := box30328_31_gram362_leftRows.map Grid.ofRows
private theorem box30328_31_gram362_left_eq : splitChild? row30328Orientation.signs box30328_31_gram362_run0 0 0 0 7 (80846566055897) false = box30328_31_gram362_left := by decide +kernel

private def box30328_31_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram362_run0 0 0 0 7 (80846566055897) true).map Grid.toRows)
private def box30328_31_gram362_right : Option (Grid 12) := box30328_31_gram362_rightRows.map Grid.ofRows
private theorem box30328_31_gram362_right_eq : splitChild? row30328Orientation.signs box30328_31_gram362_run0 0 0 0 7 (80846566055897) true = box30328_31_gram362_right := by decide +kernel

private def box30328_31_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram362_left.bind (run row30328Orientation.signs 32 0xa06464a3a643a432643242714071746143616431403164a963b88653a48274824382a6726172a83287326532427172a063b882b67483a85387538653a2538253a3726372873265324231a6b0637031505310321063b843b853b782b686538253607271b072a032a0b370a370637053703170))).map Grid.toRows)
private def box30328_31_gram363_run0 : Option (Grid 12) := box30328_31_gram363_run0Rows.map Grid.ofRows
private theorem box30328_31_gram363_run0_eq : (box30328_31_gram362_left.bind (run row30328Orientation.signs 32 0xa06464a3a643a432643242714071746143616431403164a963b88653a48274824382a6726172a83287326532427172a063b882b67483a85387538653a2538253a3726372873265324231a6b0637031505310321063b843b853b782b686538253607271b072a032a0b370a370637053703170)) = box30328_31_gram363_run0 := by decide +kernel

private def box30328_31_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram363_run0.bind (run row30328Orientation.signs 25 0xa06464a3a643a432643242714071746143616431403164a963b88653a48274824382a6726172a83287326532427172a063b8))).map Grid.toRows)
private def box30328_31_gram363_run32 : Option (Grid 12) := box30328_31_gram363_run32Rows.map Grid.ofRows
private theorem box30328_31_gram363_run32_eq : (box30328_31_gram363_run0.bind (run row30328Orientation.signs 25 0xa06464a3a643a432643242714071746143616431403164a963b88653a48274824382a6726172a83287326532427172a063b8)) = box30328_31_gram363_run32 := by decide +kernel

private theorem box30328_31_gram363_run : box30328_31_gram362_left.bind (run row30328Orientation.signs 57 0xa06464a3a643a432643242714071746143616431403164a963b88653a48274824382a6726172a83287326532427172a063b882b67483a85387538653a2538253a3726372873265324231a6b0637031505310321063b843b853b782b686538253607271b072a032a0b370a370637053703170) = box30328_31_gram363_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0xa06464a3a643a432643242714071746143616431403164a963b88653a48274824382a6726172a83287326532427172a063b882b67483a85387538653a2538253a3726372873265324231a6b0637031505310321063b843b853b782b686538253607271b072a032a0b370a370637053703170 box30328_31_gram363_run0_eq (box30328_31_gram363_run32_eq)

def box30328_31_gram363 : Tree 12 := .close 57 0xa06464a3a643a432643242714071746143616431403164a963b88653a48274824382a6726172a83287326532427172a063b882b67483a85387538653a2538253a3726372873265324231a6b0637031505310321063b843b853b782b686538253607271b072a032a0b370a370637053703170
private theorem box30328_31_gram363_checked : box30328_31_gram363.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram362_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram363_run (by decide +kernel)

private def box30328_31_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram362_right.bind (run row30328Orientation.signs 32 0x74a2a4b1b4714271746164a9a482a8324271643174b0748082b674838653a2538253a37263728052873265324031a6b0321063b843b853b782b68073a85387538653a253825361726072b370a370637053703270317072507150))).map Grid.toRows)
private def box30328_31_gram364_run0 : Option (Grid 12) := box30328_31_gram364_run0Rows.map Grid.ofRows
private theorem box30328_31_gram364_run0_eq : (box30328_31_gram362_right.bind (run row30328Orientation.signs 32 0x74a2a4b1b4714271746164a9a482a8324271643174b0748082b674838653a2538253a37263728052873265324031a6b0321063b843b853b782b68073a85387538653a253825361726072b370a370637053703270317072507150)) = box30328_31_gram364_run0 := by decide +kernel

private def box30328_31_gram364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram364_run0.bind (run row30328Orientation.signs 13 0x74a2a4b1b4714271746164a9a482a8324271643174b0748082b6))).map Grid.toRows)
private def box30328_31_gram364_run32 : Option (Grid 12) := box30328_31_gram364_run32Rows.map Grid.ofRows
private theorem box30328_31_gram364_run32_eq : (box30328_31_gram364_run0.bind (run row30328Orientation.signs 13 0x74a2a4b1b4714271746164a9a482a8324271643174b0748082b6)) = box30328_31_gram364_run32 := by decide +kernel

private theorem box30328_31_gram364_run : box30328_31_gram362_right.bind (run row30328Orientation.signs 45 0x74a2a4b1b4714271746164a9a482a8324271643174b0748082b674838653a2538253a37263728052873265324031a6b0321063b843b853b782b68073a85387538653a253825361726072b370a370637053703270317072507150) = box30328_31_gram364_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x74a2a4b1b4714271746164a9a482a8324271643174b0748082b674838653a2538253a37263728052873265324031a6b0321063b843b853b782b68073a85387538653a253825361726072b370a370637053703270317072507150 box30328_31_gram364_run0_eq (box30328_31_gram364_run32_eq)

def box30328_31_gram364 : Tree 12 := .close 45 0x74a2a4b1b4714271746164a9a482a8324271643174b0748082b674838653a2538253a37263728052873265324031a6b0321063b843b853b782b68073a85387538653a253825361726072b370a370637053703270317072507150
private theorem box30328_31_gram364_checked : box30328_31_gram364.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram362_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram364_run (by decide +kernel)

def box30328_31_gram362 : Tree 12 := .split 24 0x63b882b6865353b731b763a274b1a6b065b0b370b250a250b150b41086baa0b571a5b0a5a853b052a0515370a1502150 0 7 (80846566055897) box30328_31_gram363 box30328_31_gram364
private theorem box30328_31_gram362_checked : box30328_31_gram362.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram361_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram362_run box30328_31_gram362_left_eq box30328_31_gram362_right_eq box30328_31_gram363_checked box30328_31_gram364_checked

private def box30328_31_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram361_right.bind (run row30328Orientation.signs 32 0x74a2a4b1b4714271746174808750873064a942b6b486618486728052643174b0a480a870a850875081508730813064a963b882b67483807387538653a4828052a8328732653242314031315063b843b853b782b6a8538653a2538253a3726372a6b065b0b370a250b410321063b882b6a0b5b0a5865365726372a17261726072b052b2714271a0515370327031707450725071502150))).map Grid.toRows)
private def box30328_31_gram365_run0 : Option (Grid 12) := box30328_31_gram365_run0Rows.map Grid.ofRows
private theorem box30328_31_gram365_run0_eq : (box30328_31_gram361_right.bind (run row30328Orientation.signs 32 0x74a2a4b1b4714271746174808750873064a942b6b486618486728052643174b0a480a870a850875081508730813064a963b882b67483807387538653a4828052a8328732653242314031315063b843b853b782b6a8538653a2538253a3726372a6b065b0b370a250b410321063b882b6a0b5b0a5865365726372a17261726072b052b2714271a0515370327031707450725071502150)) = box30328_31_gram365_run0 := by decide +kernel

private def box30328_31_gram365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram365_run0.bind (run row30328Orientation.signs 32 0x74a2a4b1b4714271746174808750873064a942b6b486618486728052643174b0a480a870a850875081508730813064a963b882b67483807387538653a4828052a8328732653242314031315063b843b853b782b6a853))).map Grid.toRows)
private def box30328_31_gram365_run32 : Option (Grid 12) := box30328_31_gram365_run32Rows.map Grid.ofRows
private theorem box30328_31_gram365_run32_eq : (box30328_31_gram365_run0.bind (run row30328Orientation.signs 32 0x74a2a4b1b4714271746174808750873064a942b6b486618486728052643174b0a480a870a850875081508730813064a963b882b67483807387538653a4828052a8328732653242314031315063b843b853b782b6a853)) = box30328_31_gram365_run32 := by decide +kernel

private def box30328_31_gram365_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram365_run32.bind (run row30328Orientation.signs 11 0x74a2a4b1b4714271746174808750873064a942b6b486))).map Grid.toRows)
private def box30328_31_gram365_run64 : Option (Grid 12) := box30328_31_gram365_run64Rows.map Grid.ofRows
private theorem box30328_31_gram365_run64_eq : (box30328_31_gram365_run32.bind (run row30328Orientation.signs 11 0x74a2a4b1b4714271746174808750873064a942b6b486)) = box30328_31_gram365_run64 := by decide +kernel

private theorem box30328_31_gram365_run : box30328_31_gram361_right.bind (run row30328Orientation.signs 75 0x74a2a4b1b4714271746174808750873064a942b6b486618486728052643174b0a480a870a850875081508730813064a963b882b67483807387538653a4828052a8328732653242314031315063b843b853b782b6a8538653a2538253a3726372a6b065b0b370a250b410321063b882b6a0b5b0a5865365726372a17261726072b052b2714271a0515370327031707450725071502150) = box30328_31_gram365_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0x74a2a4b1b4714271746174808750873064a942b6b486618486728052643174b0a480a870a850875081508730813064a963b882b67483807387538653a4828052a8328732653242314031315063b843b853b782b6a8538653a2538253a3726372a6b065b0b370a250b410321063b882b6a0b5b0a5865365726372a17261726072b052b2714271a0515370327031707450725071502150 box30328_31_gram365_run0_eq (run_from_eq row30328Orientation.signs 32 11 0x74a2a4b1b4714271746174808750873064a942b6b486618486728052643174b0a480a870a850875081508730813064a963b882b67483807387538653a4828052a8328732653242314031315063b843b853b782b6a853 box30328_31_gram365_run32_eq (box30328_31_gram365_run64_eq))

def box30328_31_gram365 : Tree 12 := .close 75 0x74a2a4b1b4714271746174808750873064a942b6b486618486728052643174b0a480a870a850875081508730813064a963b882b67483807387538653a4828052a8328732653242314031315063b843b853b782b6a8538653a2538253a3726372a6b065b0b370a250b410321063b882b6a0b5b0a5865365726372a17261726072b052b2714271a0515370327031707450725071502150
private theorem box30328_31_gram365_checked : box30328_31_gram365.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram361_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram365_run (by decide +kernel)

def box30328_31_gram361 : Tree 12 := .split 20 0x53b786b1a6b065b065a0b370637031b76172607271b0b3a072a0a370a8b572b5a0b571a5b0a5ba75 0 5 (136869301531349) box30328_31_gram362 box30328_31_gram365
private theorem box30328_31_gram361_checked : box30328_31_gram361.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram360_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram361_run box30328_31_gram361_left_eq box30328_31_gram361_right_eq box30328_31_gram362_checked box30328_31_gram365_checked

private def box30328_31_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram360_right.bind (run row30328Orientation.signs 32 0x63b8658782b68672873287b082b680738672a37263728052873282b6a2538672a3726072873272a082b6a072a2538253a37272a0865363b843b8867382738753a25363a26572a3726372a072b071a6b065b071b072a0b4105310321053b7b370317031b7a0726072b071b37071b0b3a072a0a370a8b572b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_31_gram366_run0 : Option (Grid 12) := box30328_31_gram366_run0Rows.map Grid.ofRows
private theorem box30328_31_gram366_run0_eq : (box30328_31_gram360_right.bind (run row30328Orientation.signs 32 0x63b8658782b68672873287b082b680738672a37263728052873282b6a2538672a3726072873272a082b6a072a2538253a37272a0865363b843b8867382738753a25363a26572a3726372a072b071a6b065b071b072a0b4105310321053b7b370317031b7a0726072b071b37071b0b3a072a0a370a8b572b5a0b571a5b0a5ba75)) = box30328_31_gram366_run0 := by decide +kernel

private def box30328_31_gram366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram366_run0.bind (run row30328Orientation.signs 32 0x63b8658782b68672873287b082b680738672a37263728052873282b6a2538672a3726072873272a082b6a072a2538253a37272a0865363b843b8867382738753))).map Grid.toRows)
private def box30328_31_gram366_run32 : Option (Grid 12) := box30328_31_gram366_run32Rows.map Grid.ofRows
private theorem box30328_31_gram366_run32_eq : (box30328_31_gram366_run0.bind (run row30328Orientation.signs 32 0x63b8658782b68672873287b082b680738672a37263728052873282b6a2538672a3726072873272a082b6a072a2538253a37272a0865363b843b8867382738753)) = box30328_31_gram366_run32 := by decide +kernel

private theorem box30328_31_gram366_run : box30328_31_gram360_right.bind (run row30328Orientation.signs 64 0x63b8658782b68672873287b082b680738672a37263728052873282b6a2538672a3726072873272a082b6a072a2538253a37272a0865363b843b8867382738753a25363a26572a3726372a072b071a6b065b071b072a0b4105310321053b7b370317031b7a0726072b071b37071b0b3a072a0a370a8b572b5a0b571a5b0a5ba75) = box30328_31_gram366_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x63b8658782b68672873287b082b680738672a37263728052873282b6a2538672a3726072873272a082b6a072a2538253a37272a0865363b843b8867382738753a25363a26572a3726372a072b071a6b065b071b072a0b4105310321053b7b370317031b7a0726072b071b37071b0b3a072a0a370a8b572b5a0b571a5b0a5ba75 box30328_31_gram366_run0_eq (box30328_31_gram366_run32_eq)

private def box30328_31_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram366_run32 0 0 0 5 (136869301531349) false).map Grid.toRows)
private def box30328_31_gram366_left : Option (Grid 12) := box30328_31_gram366_leftRows.map Grid.ofRows
private theorem box30328_31_gram366_left_eq : splitChild? row30328Orientation.signs box30328_31_gram366_run32 0 0 0 5 (136869301531349) false = box30328_31_gram366_left := by decide +kernel

private def box30328_31_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram366_run32 0 0 0 5 (136869301531349) true).map Grid.toRows)
private def box30328_31_gram366_right : Option (Grid 12) := box30328_31_gram366_rightRows.map Grid.ofRows
private theorem box30328_31_gram366_right_eq : splitChild? row30328Orientation.signs box30328_31_gram366_run32 0 0 0 5 (136869301531349) true = box30328_31_gram366_right := by decide +kernel

private def box30328_31_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram366_left.bind (run row30328Orientation.signs 32 0x64a964a3a672a372a4326432427143617480315064a963b874838073a253a4825382438286728052a8328732853274b14271643142314031a6b0a850b150315043b882768765748380738653a25382535382a37263726172a0726072805287326532a4324271b071b370b15071207210321063b882b67483a25382538672b0528732a05121505310))).map Grid.toRows)
private def box30328_31_gram367_run0 : Option (Grid 12) := box30328_31_gram367_run0Rows.map Grid.ofRows
private theorem box30328_31_gram367_run0_eq : (box30328_31_gram366_left.bind (run row30328Orientation.signs 32 0x64a964a3a672a372a4326432427143617480315064a963b874838073a253a4825382438286728052a8328732853274b14271643142314031a6b0a850b150315043b882768765748380738653a25382535382a37263726172a0726072805287326532a4324271b071b370b15071207210321063b882b67483a25382538672b0528732a05121505310)) = box30328_31_gram367_run0 := by decide +kernel

private def box30328_31_gram367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram367_run0.bind (run row30328Orientation.signs 32 0x64a964a3a672a372a4326432427143617480315064a963b874838073a253a4825382438286728052a8328732853274b14271643142314031a6b0a850b150315043b8827687657483))).map Grid.toRows)
private def box30328_31_gram367_run32 : Option (Grid 12) := box30328_31_gram367_run32Rows.map Grid.ofRows
private theorem box30328_31_gram367_run32_eq : (box30328_31_gram367_run0.bind (run row30328Orientation.signs 32 0x64a964a3a672a372a4326432427143617480315064a963b874838073a253a4825382438286728052a8328732853274b14271643142314031a6b0a850b150315043b8827687657483)) = box30328_31_gram367_run32 := by decide +kernel

private def box30328_31_gram367_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram367_run32.bind (run row30328Orientation.signs 4 0x64a964a3a672a372))).map Grid.toRows)
private def box30328_31_gram367_run64 : Option (Grid 12) := box30328_31_gram367_run64Rows.map Grid.ofRows
private theorem box30328_31_gram367_run64_eq : (box30328_31_gram367_run32.bind (run row30328Orientation.signs 4 0x64a964a3a672a372)) = box30328_31_gram367_run64 := by decide +kernel

private theorem box30328_31_gram367_run : box30328_31_gram366_left.bind (run row30328Orientation.signs 68 0x64a964a3a672a372a4326432427143617480315064a963b874838073a253a4825382438286728052a8328732853274b14271643142314031a6b0a850b150315043b882768765748380738653a25382535382a37263726172a0726072805287326532a4324271b071b370b15071207210321063b882b67483a25382538672b0528732a05121505310) = box30328_31_gram367_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x64a964a3a672a372a4326432427143617480315064a963b874838073a253a4825382438286728052a8328732853274b14271643142314031a6b0a850b150315043b882768765748380738653a25382535382a37263726172a0726072805287326532a4324271b071b370b15071207210321063b882b67483a25382538672b0528732a05121505310 box30328_31_gram367_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x64a964a3a672a372a4326432427143617480315064a963b874838073a253a4825382438286728052a8328732853274b14271643142314031a6b0a850b150315043b8827687657483 box30328_31_gram367_run32_eq (box30328_31_gram367_run64_eq))

def box30328_31_gram367 : Tree 12 := .close 68 0x64a964a3a672a372a4326432427143617480315064a963b874838073a253a4825382438286728052a8328732853274b14271643142314031a6b0a850b150315043b882768765748380738653a25382535382a37263726172a0726072805287326532a4324271b071b370b15071207210321063b882b67483a25382538672b0528732a05121505310
private theorem box30328_31_gram367_checked : box30328_31_gram367.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram366_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram367_run (by decide +kernel)

private def box30328_31_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram366_right.bind (run row30328Orientation.signs 32 0x6194917497a274a2a47291726172647142717461643172a064a992a6a25397a2a48274825382a672a3726172a83285324231a6b072a0a850315053b782b692a674838073a25382535382a6728672a37260728052873274b1427187b0a6b071b072a0b370b150321082b6a0b5b0a57483807387538653a2538253b052805287326532a05121505310))).map Grid.toRows)
private def box30328_31_gram368_run0 : Option (Grid 12) := box30328_31_gram368_run0Rows.map Grid.ofRows
private theorem box30328_31_gram368_run0_eq : (box30328_31_gram366_right.bind (run row30328Orientation.signs 32 0x6194917497a274a2a47291726172647142717461643172a064a992a6a25397a2a48274825382a672a3726172a83285324231a6b072a0a850315053b782b692a674838073a25382535382a6728672a37260728052873274b1427187b0a6b071b072a0b370b150321082b6a0b5b0a57483807387538653a2538253b052805287326532a05121505310)) = box30328_31_gram368_run0 := by decide +kernel

private def box30328_31_gram368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram368_run0.bind (run row30328Orientation.signs 32 0x6194917497a274a2a47291726172647142717461643172a064a992a6a25397a2a48274825382a672a3726172a83285324231a6b072a0a850315053b782b692a674838073a2538253))).map Grid.toRows)
private def box30328_31_gram368_run32 : Option (Grid 12) := box30328_31_gram368_run32Rows.map Grid.ofRows
private theorem box30328_31_gram368_run32_eq : (box30328_31_gram368_run0.bind (run row30328Orientation.signs 32 0x6194917497a274a2a47291726172647142717461643172a064a992a6a25397a2a48274825382a672a3726172a83285324231a6b072a0a850315053b782b692a674838073a2538253)) = box30328_31_gram368_run32 := by decide +kernel

private def box30328_31_gram368_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram368_run32.bind (run row30328Orientation.signs 4 0x6194917497a274a2))).map Grid.toRows)
private def box30328_31_gram368_run64 : Option (Grid 12) := box30328_31_gram368_run64Rows.map Grid.ofRows
private theorem box30328_31_gram368_run64_eq : (box30328_31_gram368_run32.bind (run row30328Orientation.signs 4 0x6194917497a274a2)) = box30328_31_gram368_run64 := by decide +kernel

private theorem box30328_31_gram368_run : box30328_31_gram366_right.bind (run row30328Orientation.signs 68 0x6194917497a274a2a47291726172647142717461643172a064a992a6a25397a2a48274825382a672a3726172a83285324231a6b072a0a850315053b782b692a674838073a25382535382a6728672a37260728052873274b1427187b0a6b071b072a0b370b150321082b6a0b5b0a57483807387538653a2538253b052805287326532a05121505310) = box30328_31_gram368_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x6194917497a274a2a47291726172647142717461643172a064a992a6a25397a2a48274825382a672a3726172a83285324231a6b072a0a850315053b782b692a674838073a25382535382a6728672a37260728052873274b1427187b0a6b071b072a0b370b150321082b6a0b5b0a57483807387538653a2538253b052805287326532a05121505310 box30328_31_gram368_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x6194917497a274a2a47291726172647142717461643172a064a992a6a25397a2a48274825382a672a3726172a83285324231a6b072a0a850315053b782b692a674838073a2538253 box30328_31_gram368_run32_eq (box30328_31_gram368_run64_eq))

def box30328_31_gram368 : Tree 12 := .close 68 0x6194917497a274a2a47291726172647142717461643172a064a992a6a25397a2a48274825382a672a3726172a83285324231a6b072a0a850315053b782b692a674838073a25382535382a6728672a37260728052873274b1427187b0a6b071b072a0b370b150321082b6a0b5b0a57483807387538653a2538253b052805287326532a05121505310
private theorem box30328_31_gram368_checked : box30328_31_gram368.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram366_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram368_run (by decide +kernel)

def box30328_31_gram366 : Tree 12 := .split 64 0x63b8658782b68672873287b082b680738672a37263728052873282b6a2538672a3726072873272a082b6a072a2538253a37272a0865363b843b8867382738753a25363a26572a3726372a072b071a6b065b071b072a0b4105310321053b7b370317031b7a0726072b071b37071b0b3a072a0a370a8b572b5a0b571a5b0a5ba75 0 5 (136869301531349) box30328_31_gram367 box30328_31_gram368
private theorem box30328_31_gram366_checked : box30328_31_gram366.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram360_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram366_run box30328_31_gram366_left_eq box30328_31_gram366_right_eq box30328_31_gram367_checked box30328_31_gram368_checked

def box30328_31_gram360 : Tree 12 := .split 4 0x637272a032a0a370 5 7 (-199853574764677) box30328_31_gram361 box30328_31_gram366
private theorem box30328_31_gram360_checked : box30328_31_gram360.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram359_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram360_run box30328_31_gram360_left_eq box30328_31_gram360_right_eq box30328_31_gram361_checked box30328_31_gram366_checked

private def box30328_31_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram359_right.bind (run row30328Orientation.signs 3 0x637232a0a370))).map Grid.toRows)
private def box30328_31_gram369_run0 : Option (Grid 12) := box30328_31_gram369_run0Rows.map Grid.ofRows
private theorem box30328_31_gram369_run0_eq : (box30328_31_gram359_right.bind (run row30328Orientation.signs 3 0x637232a0a370)) = box30328_31_gram369_run0 := by decide +kernel

private theorem box30328_31_gram369_run : box30328_31_gram359_right.bind (run row30328Orientation.signs 3 0x637232a0a370) = box30328_31_gram369_run0 :=
  box30328_31_gram369_run0_eq

private def box30328_31_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram369_run0 0 0 5 7 (-199853574764677) false).map Grid.toRows)
private def box30328_31_gram369_left : Option (Grid 12) := box30328_31_gram369_leftRows.map Grid.ofRows
private theorem box30328_31_gram369_left_eq : splitChild? row30328Orientation.signs box30328_31_gram369_run0 0 0 5 7 (-199853574764677) false = box30328_31_gram369_left := by decide +kernel

private def box30328_31_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram369_run0 0 0 5 7 (-199853574764677) true).map Grid.toRows)
private def box30328_31_gram369_right : Option (Grid 12) := box30328_31_gram369_rightRows.map Grid.ofRows
private theorem box30328_31_gram369_right_eq : splitChild? row30328Orientation.signs box30328_31_gram369_run0 0 0 5 7 (-199853574764677) true = box30328_31_gram369_right := by decide +kernel

private def box30328_31_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram369_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram370_run0 : Option (Grid 12) := box30328_31_gram370_run0Rows.map Grid.ofRows
private theorem box30328_31_gram370_run0_eq : (box30328_31_gram369_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram370_run0 := by decide +kernel

private theorem box30328_31_gram370_run : box30328_31_gram369_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram370_run0 :=
  box30328_31_gram370_run0_eq

def box30328_31_gram370 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram370_checked : box30328_31_gram370.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram369_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram370_run (by decide +kernel)

private def box30328_31_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram369_right.bind (run row30328Orientation.signs 13 0x53b731b7b37071a574b1a1b0b3a0a8b572b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_31_gram371_run0 : Option (Grid 12) := box30328_31_gram371_run0Rows.map Grid.ofRows
private theorem box30328_31_gram371_run0_eq : (box30328_31_gram369_right.bind (run row30328Orientation.signs 13 0x53b731b7b37071a574b1a1b0b3a0a8b572b5a0b571a5b0a5ba75)) = box30328_31_gram371_run0 := by decide +kernel

private theorem box30328_31_gram371_run : box30328_31_gram369_right.bind (run row30328Orientation.signs 13 0x53b731b7b37071a574b1a1b0b3a0a8b572b5a0b571a5b0a5ba75) = box30328_31_gram371_run0 :=
  box30328_31_gram371_run0_eq

private def box30328_31_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram371_run0 0 0 0 5 (136869301531349) false).map Grid.toRows)
private def box30328_31_gram371_left : Option (Grid 12) := box30328_31_gram371_leftRows.map Grid.ofRows
private theorem box30328_31_gram371_left_eq : splitChild? row30328Orientation.signs box30328_31_gram371_run0 0 0 0 5 (136869301531349) false = box30328_31_gram371_left := by decide +kernel

private def box30328_31_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram371_run0 0 0 0 5 (136869301531349) true).map Grid.toRows)
private def box30328_31_gram371_right : Option (Grid 12) := box30328_31_gram371_rightRows.map Grid.ofRows
private theorem box30328_31_gram371_right_eq : splitChild? row30328Orientation.signs box30328_31_gram371_run0 0 0 0 5 (136869301531349) true = box30328_31_gram371_right := by decide +kernel

private def box30328_31_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram371_left.bind (run row30328Orientation.signs 5 0xb0a56072b052a0512150))).map Grid.toRows)
private def box30328_31_gram372_run0 : Option (Grid 12) := box30328_31_gram372_run0Rows.map Grid.ofRows
private theorem box30328_31_gram372_run0_eq : (box30328_31_gram371_left.bind (run row30328Orientation.signs 5 0xb0a56072b052a0512150)) = box30328_31_gram372_run0 := by decide +kernel

private theorem box30328_31_gram372_run : box30328_31_gram371_left.bind (run row30328Orientation.signs 5 0xb0a56072b052a0512150) = box30328_31_gram372_run0 :=
  box30328_31_gram372_run0_eq

private def box30328_31_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram372_run0 0 0 0 7 (92051113150987) false).map Grid.toRows)
private def box30328_31_gram372_left : Option (Grid 12) := box30328_31_gram372_leftRows.map Grid.ofRows
private theorem box30328_31_gram372_left_eq : splitChild? row30328Orientation.signs box30328_31_gram372_run0 0 0 0 7 (92051113150987) false = box30328_31_gram372_left := by decide +kernel

private def box30328_31_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram372_run0 0 0 0 7 (92051113150987) true).map Grid.toRows)
private def box30328_31_gram372_right : Option (Grid 12) := box30328_31_gram372_rightRows.map Grid.ofRows
private theorem box30328_31_gram372_right_eq : splitChild? row30328Orientation.signs box30328_31_gram372_run0 0 0 0 7 (92051113150987) true = box30328_31_gram372_right := by decide +kernel

private def box30328_31_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram372_left.bind (run row30328Orientation.signs 32 0x643243616341423161503150612064a965876385607342638653a482538243826052a832a63276328532653264324271643142317480a8503150873064a9658782766385876580738653a2538253a4825382438287628052a8328732a63285326532427163b8658782b674838653a253a372637287326532a432403172a063b843b882b6a85387538653a2538253a37263724271423165b086a0637031508230b41074105310321043b853b78073a8538753a672657261726072b370a3705370317071207210))).map Grid.toRows)
private def box30328_31_gram373_run0 : Option (Grid 12) := box30328_31_gram373_run0Rows.map Grid.ofRows
private theorem box30328_31_gram373_run0_eq : (box30328_31_gram372_left.bind (run row30328Orientation.signs 32 0x643243616341423161503150612064a965876385607342638653a482538243826052a832a63276328532653264324271643142317480a8503150873064a9658782766385876580738653a2538253a4825382438287628052a8328732a63285326532427163b8658782b674838653a253a372637287326532a432403172a063b843b882b6a85387538653a2538253a37263724271423165b086a0637031508230b41074105310321043b853b78073a8538753a672657261726072b370a3705370317071207210)) = box30328_31_gram373_run0 := by decide +kernel

private def box30328_31_gram373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram373_run0.bind (run row30328Orientation.signs 32 0x643243616341423161503150612064a965876385607342638653a482538243826052a832a63276328532653264324271643142317480a8503150873064a9658782766385876580738653a2538253a4825382438287628052a8328732a63285326532427163b8658782b674838653a253a372637287326532a432403172a063b843b882b6a853))).map Grid.toRows)
private def box30328_31_gram373_run32 : Option (Grid 12) := box30328_31_gram373_run32Rows.map Grid.ofRows
private theorem box30328_31_gram373_run32_eq : (box30328_31_gram373_run0.bind (run row30328Orientation.signs 32 0x643243616341423161503150612064a965876385607342638653a482538243826052a832a63276328532653264324271643142317480a8503150873064a9658782766385876580738653a2538253a4825382438287628052a8328732a63285326532427163b8658782b674838653a253a372637287326532a432403172a063b843b882b6a853)) = box30328_31_gram373_run32 := by decide +kernel

private def box30328_31_gram373_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram373_run32.bind (run row30328Orientation.signs 32 0x643243616341423161503150612064a965876385607342638653a482538243826052a832a63276328532653264324271643142317480a8503150873064a96587827663858765))).map Grid.toRows)
private def box30328_31_gram373_run64 : Option (Grid 12) := box30328_31_gram373_run64Rows.map Grid.ofRows
private theorem box30328_31_gram373_run64_eq : (box30328_31_gram373_run32.bind (run row30328Orientation.signs 32 0x643243616341423161503150612064a965876385607342638653a482538243826052a832a63276328532653264324271643142317480a8503150873064a96587827663858765)) = box30328_31_gram373_run64 := by decide +kernel

private def box30328_31_gram373_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram373_run64.bind (run row30328Orientation.signs 3 0x643243616341))).map Grid.toRows)
private def box30328_31_gram373_run96 : Option (Grid 12) := box30328_31_gram373_run96Rows.map Grid.ofRows
private theorem box30328_31_gram373_run96_eq : (box30328_31_gram373_run64.bind (run row30328Orientation.signs 3 0x643243616341)) = box30328_31_gram373_run96 := by decide +kernel

private theorem box30328_31_gram373_run : box30328_31_gram372_left.bind (run row30328Orientation.signs 99 0x643243616341423161503150612064a965876385607342638653a482538243826052a832a63276328532653264324271643142317480a8503150873064a9658782766385876580738653a2538253a4825382438287628052a8328732a63285326532427163b8658782b674838653a253a372637287326532a432403172a063b843b882b6a85387538653a2538253a37263724271423165b086a0637031508230b41074105310321043b853b78073a8538753a672657261726072b370a3705370317071207210) = box30328_31_gram373_run96 :=
  run_from_eq row30328Orientation.signs 32 67 0x643243616341423161503150612064a965876385607342638653a482538243826052a832a63276328532653264324271643142317480a8503150873064a9658782766385876580738653a2538253a4825382438287628052a8328732a63285326532427163b8658782b674838653a253a372637287326532a432403172a063b843b882b6a85387538653a2538253a37263724271423165b086a0637031508230b41074105310321043b853b78073a8538753a672657261726072b370a3705370317071207210 box30328_31_gram373_run0_eq (run_from_eq row30328Orientation.signs 32 35 0x643243616341423161503150612064a965876385607342638653a482538243826052a832a63276328532653264324271643142317480a8503150873064a9658782766385876580738653a2538253a4825382438287628052a8328732a63285326532427163b8658782b674838653a253a372637287326532a432403172a063b843b882b6a853 box30328_31_gram373_run32_eq (run_from_eq row30328Orientation.signs 32 3 0x643243616341423161503150612064a965876385607342638653a482538243826052a832a63276328532653264324271643142317480a8503150873064a96587827663858765 box30328_31_gram373_run64_eq (box30328_31_gram373_run96_eq)))

def box30328_31_gram373 : Tree 12 := .close 99 0x643243616341423161503150612064a965876385607342638653a482538243826052a832a63276328532653264324271643142317480a8503150873064a9658782766385876580738653a2538253a4825382438287628052a8328732a63285326532427163b8658782b674838653a253a372637287326532a432403172a063b843b882b6a85387538653a2538253a37263724271423165b086a0637031508230b41074105310321043b853b78073a8538753a672657261726072b370a3705370317071207210
private theorem box30328_31_gram373_checked : box30328_31_gram373.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram372_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram373_run (by decide +kernel)

private def box30328_31_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram372_right.bind (run row30328Orientation.signs 32 0x42a342634361315064a96385a48253824382a832a63285326532647142717480873063b8658782b674838073a2538672a372876280528732403143b882b6a8538653a2538253a372637265b0b410321063b853b7867382738753637261726072b370637053703270317072507150))).map Grid.toRows)
private def box30328_31_gram374_run0 : Option (Grid 12) := box30328_31_gram374_run0Rows.map Grid.ofRows
private theorem box30328_31_gram374_run0_eq : (box30328_31_gram372_right.bind (run row30328Orientation.signs 32 0x42a342634361315064a96385a48253824382a832a63285326532647142717480873063b8658782b674838073a2538672a372876280528732403143b882b6a8538653a2538253a372637265b0b410321063b853b7867382738753637261726072b370637053703270317072507150)) = box30328_31_gram374_run0 := by decide +kernel

private def box30328_31_gram374_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram374_run0.bind (run row30328Orientation.signs 23 0x42a342634361315064a96385a48253824382a832a63285326532647142717480873063b8658782b674838073a253))).map Grid.toRows)
private def box30328_31_gram374_run32 : Option (Grid 12) := box30328_31_gram374_run32Rows.map Grid.ofRows
private theorem box30328_31_gram374_run32_eq : (box30328_31_gram374_run0.bind (run row30328Orientation.signs 23 0x42a342634361315064a96385a48253824382a832a63285326532647142717480873063b8658782b674838073a253)) = box30328_31_gram374_run32 := by decide +kernel

private theorem box30328_31_gram374_run : box30328_31_gram372_right.bind (run row30328Orientation.signs 55 0x42a342634361315064a96385a48253824382a832a63285326532647142717480873063b8658782b674838073a2538672a372876280528732403143b882b6a8538653a2538253a372637265b0b410321063b853b7867382738753637261726072b370637053703270317072507150) = box30328_31_gram374_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x42a342634361315064a96385a48253824382a832a63285326532647142717480873063b8658782b674838073a2538672a372876280528732403143b882b6a8538653a2538253a372637265b0b410321063b853b7867382738753637261726072b370637053703270317072507150 box30328_31_gram374_run0_eq (box30328_31_gram374_run32_eq)

def box30328_31_gram374 : Tree 12 := .close 55 0x42a342634361315064a96385a48253824382a832a63285326532647142717480873063b8658782b674838073a2538672a372876280528732403143b882b6a8538653a2538253a372637265b0b410321063b853b7867382738753637261726072b370637053703270317072507150
private theorem box30328_31_gram374_checked : box30328_31_gram374.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram372_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram374_run (by decide +kernel)

def box30328_31_gram372 : Tree 12 := .split 5 0xb0a56072b052a0512150 0 7 (92051113150987) box30328_31_gram373 box30328_31_gram374
private theorem box30328_31_gram372_checked : box30328_31_gram372.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram371_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram372_run box30328_31_gram372_left_eq box30328_31_gram372_right_eq box30328_31_gram373_checked box30328_31_gram374_checked

private def box30328_31_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram371_right.bind (run row30328Orientation.signs 32 0x65406520541064a940b660736052a43264324081b4714271746143618150813064a963b865878073a48274824382a87286728052427187b07480a8508750873082b674838073a2538672a372805287b0873082b68653a253825380526532315063b843b853b782b68653825363a2a372637274b1a6b065b08670b370a250b1503210a0b5b0a582738073875361726072b052a0514051537032703170725071502150))).map Grid.toRows)
private def box30328_31_gram375_run0 : Option (Grid 12) := box30328_31_gram375_run0Rows.map Grid.ofRows
private theorem box30328_31_gram375_run0_eq : (box30328_31_gram371_right.bind (run row30328Orientation.signs 32 0x65406520541064a940b660736052a43264324081b4714271746143618150813064a963b865878073a48274824382a87286728052427187b07480a8508750873082b674838073a2538672a372805287b0873082b68653a253825380526532315063b843b853b782b68653825363a2a372637274b1a6b065b08670b370a250b1503210a0b5b0a582738073875361726072b052a0514051537032703170725071502150)) = box30328_31_gram375_run0 := by decide +kernel

private def box30328_31_gram375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram375_run0.bind (run row30328Orientation.signs 32 0x65406520541064a940b660736052a43264324081b4714271746143618150813064a963b865878073a48274824382a87286728052427187b07480a8508750873082b674838073a2538672a372805287b0873082b68653a253825380526532315063b8))).map Grid.toRows)
private def box30328_31_gram375_run32 : Option (Grid 12) := box30328_31_gram375_run32Rows.map Grid.ofRows
private theorem box30328_31_gram375_run32_eq : (box30328_31_gram375_run0.bind (run row30328Orientation.signs 32 0x65406520541064a940b660736052a43264324081b4714271746143618150813064a963b865878073a48274824382a87286728052427187b07480a8508750873082b674838073a2538672a372805287b0873082b68653a253825380526532315063b8)) = box30328_31_gram375_run32 := by decide +kernel

private def box30328_31_gram375_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram375_run32.bind (run row30328Orientation.signs 17 0x65406520541064a940b660736052a43264324081b4714271746143618150813064a9))).map Grid.toRows)
private def box30328_31_gram375_run64 : Option (Grid 12) := box30328_31_gram375_run64Rows.map Grid.ofRows
private theorem box30328_31_gram375_run64_eq : (box30328_31_gram375_run32.bind (run row30328Orientation.signs 17 0x65406520541064a940b660736052a43264324081b4714271746143618150813064a9)) = box30328_31_gram375_run64 := by decide +kernel

private theorem box30328_31_gram375_run : box30328_31_gram371_right.bind (run row30328Orientation.signs 81 0x65406520541064a940b660736052a43264324081b4714271746143618150813064a963b865878073a48274824382a87286728052427187b07480a8508750873082b674838073a2538672a372805287b0873082b68653a253825380526532315063b843b853b782b68653825363a2a372637274b1a6b065b08670b370a250b1503210a0b5b0a582738073875361726072b052a0514051537032703170725071502150) = box30328_31_gram375_run64 :=
  run_from_eq row30328Orientation.signs 32 49 0x65406520541064a940b660736052a43264324081b4714271746143618150813064a963b865878073a48274824382a87286728052427187b07480a8508750873082b674838073a2538672a372805287b0873082b68653a253825380526532315063b843b853b782b68653825363a2a372637274b1a6b065b08670b370a250b1503210a0b5b0a582738073875361726072b052a0514051537032703170725071502150 box30328_31_gram375_run0_eq (run_from_eq row30328Orientation.signs 32 17 0x65406520541064a940b660736052a43264324081b4714271746143618150813064a963b865878073a48274824382a87286728052427187b07480a8508750873082b674838073a2538672a372805287b0873082b68653a253825380526532315063b8 box30328_31_gram375_run32_eq (box30328_31_gram375_run64_eq))

def box30328_31_gram375 : Tree 12 := .close 81 0x65406520541064a940b660736052a43264324081b4714271746143618150813064a963b865878073a48274824382a87286728052427187b07480a8508750873082b674838073a2538672a372805287b0873082b68653a253825380526532315063b843b853b782b68653825363a2a372637274b1a6b065b08670b370a250b1503210a0b5b0a582738073875361726072b052a0514051537032703170725071502150
private theorem box30328_31_gram375_checked : box30328_31_gram375.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram371_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram375_run (by decide +kernel)

def box30328_31_gram371 : Tree 12 := .split 13 0x53b731b7b37071a574b1a1b0b3a0a8b572b5a0b571a5b0a5ba75 0 5 (136869301531349) box30328_31_gram372 box30328_31_gram375
private theorem box30328_31_gram371_checked : box30328_31_gram371.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram369_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram371_run box30328_31_gram371_left_eq box30328_31_gram371_right_eq box30328_31_gram372_checked box30328_31_gram375_checked

def box30328_31_gram369 : Tree 12 := .split 3 0x637232a0a370 5 7 (-199853574764677) box30328_31_gram370 box30328_31_gram371
private theorem box30328_31_gram369_checked : box30328_31_gram369.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram359_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram369_run box30328_31_gram369_left_eq box30328_31_gram369_right_eq box30328_31_gram370_checked box30328_31_gram371_checked

def box30328_31_gram359 : Tree 12 := .split 11 0x72b5b052a051a1b0b2a0a0b5b0a5b0524251a0512150 0 7 (86448839603442) box30328_31_gram360 box30328_31_gram369
theorem box30328_31_gram359_checked : box30328_31_gram359.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram331_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram359_run box30328_31_gram359_left_eq box30328_31_gram359_right_eq box30328_31_gram360_checked box30328_31_gram369_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
