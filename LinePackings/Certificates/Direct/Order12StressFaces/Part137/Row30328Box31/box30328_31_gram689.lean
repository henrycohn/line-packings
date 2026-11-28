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
private def box30328_31_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram688_left.bind (run row30328Orientation.signs 32 0x71a56372a172721071a5a17232707120721072b5b2a671a5a672a1727120721072b571a5b2a6a6727210a1b771a5a1b0712072b5a0b5b052a051a1b7b2a6b0a5a672712072b5a0b571a5b2a672a6a1522150))).map Grid.toRows)
private def box30328_31_gram689_run0 : Option (Grid 12) := box30328_31_gram689_run0Rows.map Grid.ofRows
private theorem box30328_31_gram689_run0_eq : (box30328_31_gram688_left.bind (run row30328Orientation.signs 32 0x71a56372a172721071a5a17232707120721072b5b2a671a5a672a1727120721072b571a5b2a6a6727210a1b771a5a1b0712072b5a0b5b052a051a1b7b2a6b0a5a672712072b5a0b571a5b2a672a6a1522150)) = box30328_31_gram689_run0 := by decide +kernel

private def box30328_31_gram689_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram689_run0.bind (run row30328Orientation.signs 9 0x71a56372a172721071a5a172327071207210))).map Grid.toRows)
private def box30328_31_gram689_run32 : Option (Grid 12) := box30328_31_gram689_run32Rows.map Grid.ofRows
private theorem box30328_31_gram689_run32_eq : (box30328_31_gram689_run0.bind (run row30328Orientation.signs 9 0x71a56372a172721071a5a172327071207210)) = box30328_31_gram689_run32 := by decide +kernel

private theorem box30328_31_gram689_run : box30328_31_gram688_left.bind (run row30328Orientation.signs 41 0x71a56372a172721071a5a17232707120721072b5b2a671a5a672a1727120721072b571a5b2a6a6727210a1b771a5a1b0712072b5a0b5b052a051a1b7b2a6b0a5a672712072b5a0b571a5b2a672a6a1522150) = box30328_31_gram689_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x71a56372a172721071a5a17232707120721072b5b2a671a5a672a1727120721072b571a5b2a6a6727210a1b771a5a1b0712072b5a0b5b052a051a1b7b2a6b0a5a672712072b5a0b571a5b2a672a6a1522150 box30328_31_gram689_run0_eq (box30328_31_gram689_run32_eq)

private def box30328_31_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram689_run32 0 0 0 7 (86448839603442) false).map Grid.toRows)
private def box30328_31_gram689_left : Option (Grid 12) := box30328_31_gram689_leftRows.map Grid.ofRows
private theorem box30328_31_gram689_left_eq : splitChild? row30328Orientation.signs box30328_31_gram689_run32 0 0 0 7 (86448839603442) false = box30328_31_gram689_left := by decide +kernel

private def box30328_31_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram689_run32 0 0 0 7 (86448839603442) true).map Grid.toRows)
private def box30328_31_gram689_right : Option (Grid 12) := box30328_31_gram689_rightRows.map Grid.ofRows
private theorem box30328_31_gram689_right_eq : splitChild? row30328Orientation.signs box30328_31_gram689_run32 0 0 0 7 (86448839603442) true = box30328_31_gram689_right := by decide +kernel

private def box30328_31_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram689_left.bind (run row30328Orientation.signs 32 0x61a9a175918498729172817261728732a63282a072a0321063b8a8b7a3b781b731b782b6a2b5b2758073a853865397a26572537271b072a0b37063703170b310531063b8b3a792a6a2b5b1a58675b275a1758765a6726572a3723172a0726072b052b271b071a0513270317071207210a2b572b5b1a571a5b275a1756372a172b271327071207210))).map Grid.toRows)
private def box30328_31_gram690_run0 : Option (Grid 12) := box30328_31_gram690_run0Rows.map Grid.ofRows
private theorem box30328_31_gram690_run0_eq : (box30328_31_gram689_left.bind (run row30328Orientation.signs 32 0x61a9a175918498729172817261728732a63282a072a0321063b8a8b7a3b781b731b782b6a2b5b2758073a853865397a26572537271b072a0b37063703170b310531063b8b3a792a6a2b5b1a58675b275a1758765a6726572a3723172a0726072b052b271b071a0513270317071207210a2b572b5b1a571a5b275a1756372a172b271327071207210)) = box30328_31_gram690_run0 := by decide +kernel

private def box30328_31_gram690_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram690_run0.bind (run row30328Orientation.signs 32 0x61a9a175918498729172817261728732a63282a072a0321063b8a8b7a3b781b731b782b6a2b5b2758073a853865397a26572537271b072a0b37063703170b310531063b8b3a792a6))).map Grid.toRows)
private def box30328_31_gram690_run32 : Option (Grid 12) := box30328_31_gram690_run32Rows.map Grid.ofRows
private theorem box30328_31_gram690_run32_eq : (box30328_31_gram690_run0.bind (run row30328Orientation.signs 32 0x61a9a175918498729172817261728732a63282a072a0321063b8a8b7a3b781b731b782b6a2b5b2758073a853865397a26572537271b072a0b37063703170b310531063b8b3a792a6)) = box30328_31_gram690_run32 := by decide +kernel

private def box30328_31_gram690_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram690_run32.bind (run row30328Orientation.signs 4 0x61a9a17591849872))).map Grid.toRows)
private def box30328_31_gram690_run64 : Option (Grid 12) := box30328_31_gram690_run64Rows.map Grid.ofRows
private theorem box30328_31_gram690_run64_eq : (box30328_31_gram690_run32.bind (run row30328Orientation.signs 4 0x61a9a17591849872)) = box30328_31_gram690_run64 := by decide +kernel

private theorem box30328_31_gram690_run : box30328_31_gram689_left.bind (run row30328Orientation.signs 68 0x61a9a175918498729172817261728732a63282a072a0321063b8a8b7a3b781b731b782b6a2b5b2758073a853865397a26572537271b072a0b37063703170b310531063b8b3a792a6a2b5b1a58675b275a1758765a6726572a3723172a0726072b052b271b071a0513270317071207210a2b572b5b1a571a5b275a1756372a172b271327071207210) = box30328_31_gram690_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x61a9a175918498729172817261728732a63282a072a0321063b8a8b7a3b781b731b782b6a2b5b2758073a853865397a26572537271b072a0b37063703170b310531063b8b3a792a6a2b5b1a58675b275a1758765a6726572a3723172a0726072b052b271b071a0513270317071207210a2b572b5b1a571a5b275a1756372a172b271327071207210 box30328_31_gram690_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x61a9a175918498729172817261728732a63282a072a0321063b8a8b7a3b781b731b782b6a2b5b2758073a853865397a26572537271b072a0b37063703170b310531063b8b3a792a6 box30328_31_gram690_run32_eq (box30328_31_gram690_run64_eq))

def box30328_31_gram690 : Tree 12 := .close 68 0x61a9a175918498729172817261728732a63282a072a0321063b8a8b7a3b781b731b782b6a2b5b2758073a853865397a26572537271b072a0b37063703170b310531063b8b3a792a6a2b5b1a58675b275a1758765a6726572a3723172a0726072b052b271b071a0513270317071207210a2b572b5b1a571a5b275a1756372a172b271327071207210
private theorem box30328_31_gram690_checked : box30328_31_gram690.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram689_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram690_run (by decide +kernel)

private theorem box30328_31_gram691_run : box30328_31_gram689_right.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram689_right :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram689_right

private def box30328_31_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram689_right 0 0 5 7 (-140781877456101) false).map Grid.toRows)
private def box30328_31_gram691_left : Option (Grid 12) := box30328_31_gram691_leftRows.map Grid.ofRows
private theorem box30328_31_gram691_left_eq : splitChild? row30328Orientation.signs box30328_31_gram689_right 0 0 5 7 (-140781877456101) false = box30328_31_gram691_left := by decide +kernel

private def box30328_31_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram689_right 0 0 5 7 (-140781877456101) true).map Grid.toRows)
private def box30328_31_gram691_right : Option (Grid 12) := box30328_31_gram691_rightRows.map Grid.ofRows
private theorem box30328_31_gram691_right_eq : splitChild? row30328Orientation.signs box30328_31_gram689_right 0 0 5 7 (-140781877456101) true = box30328_31_gram691_right := by decide +kernel

private def box30328_31_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram691_left.bind (run row30328Orientation.signs 32 0x82767685728586758275876372638732653263708730763063b882b680b6807386536072653272a0b370b3105310321063b8b1a5a1758673a072b052b071a05187b071b063703170b31063b8a2b5b1a58675b275a175b3a263a26572a37231726072b052b071327071207210b3a7a2b572b5b1a571a5b275a175a1727210b2a671a5a672a1727120721072b571a5ba75))).map Grid.toRows)
private def box30328_31_gram692_run0 : Option (Grid 12) := box30328_31_gram692_run0Rows.map Grid.ofRows
private theorem box30328_31_gram692_run0_eq : (box30328_31_gram691_left.bind (run row30328Orientation.signs 32 0x82767685728586758275876372638732653263708730763063b882b680b6807386536072653272a0b370b3105310321063b8b1a5a1758673a072b052b071a05187b071b063703170b31063b8a2b5b1a58675b275a175b3a263a26572a37231726072b052b071327071207210b3a7a2b572b5b1a571a5b275a175a1727210b2a671a5a672a1727120721072b571a5ba75)) = box30328_31_gram692_run0 := by decide +kernel

private def box30328_31_gram692_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram692_run0.bind (run row30328Orientation.signs 32 0x82767685728586758275876372638732653263708730763063b882b680b6807386536072653272a0b370b3105310321063b8b1a5a1758673a072b052b071a05187b071b063703170b31063b8a2b5b1a5))).map Grid.toRows)
private def box30328_31_gram692_run32 : Option (Grid 12) := box30328_31_gram692_run32Rows.map Grid.ofRows
private theorem box30328_31_gram692_run32_eq : (box30328_31_gram692_run0.bind (run row30328Orientation.signs 32 0x82767685728586758275876372638732653263708730763063b882b680b6807386536072653272a0b370b3105310321063b8b1a5a1758673a072b052b071a05187b071b063703170b31063b8a2b5b1a5)) = box30328_31_gram692_run32 := by decide +kernel

private def box30328_31_gram692_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram692_run32.bind (run row30328Orientation.signs 8 0x82767685728586758275876372638732))).map Grid.toRows)
private def box30328_31_gram692_run64 : Option (Grid 12) := box30328_31_gram692_run64Rows.map Grid.ofRows
private theorem box30328_31_gram692_run64_eq : (box30328_31_gram692_run32.bind (run row30328Orientation.signs 8 0x82767685728586758275876372638732)) = box30328_31_gram692_run64 := by decide +kernel

private theorem box30328_31_gram692_run : box30328_31_gram691_left.bind (run row30328Orientation.signs 72 0x82767685728586758275876372638732653263708730763063b882b680b6807386536072653272a0b370b3105310321063b8b1a5a1758673a072b052b071a05187b071b063703170b31063b8a2b5b1a58675b275a175b3a263a26572a37231726072b052b071327071207210b3a7a2b572b5b1a571a5b275a175a1727210b2a671a5a672a1727120721072b571a5ba75) = box30328_31_gram692_run64 :=
  run_from_eq row30328Orientation.signs 32 40 0x82767685728586758275876372638732653263708730763063b882b680b6807386536072653272a0b370b3105310321063b8b1a5a1758673a072b052b071a05187b071b063703170b31063b8a2b5b1a58675b275a175b3a263a26572a37231726072b052b071327071207210b3a7a2b572b5b1a571a5b275a175a1727210b2a671a5a672a1727120721072b571a5ba75 box30328_31_gram692_run0_eq (run_from_eq row30328Orientation.signs 32 8 0x82767685728586758275876372638732653263708730763063b882b680b6807386536072653272a0b370b3105310321063b8b1a5a1758673a072b052b071a05187b071b063703170b31063b8a2b5b1a5 box30328_31_gram692_run32_eq (box30328_31_gram692_run64_eq))

def box30328_31_gram692 : Tree 12 := .close 72 0x82767685728586758275876372638732653263708730763063b882b680b6807386536072653272a0b370b3105310321063b8b1a5a1758673a072b052b071a05187b071b063703170b31063b8a2b5b1a58675b275a175b3a263a26572a37231726072b052b071327071207210b3a7a2b572b5b1a571a5b275a175a1727210b2a671a5a672a1727120721072b571a5ba75
private theorem box30328_31_gram692_checked : box30328_31_gram692.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram691_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram692_run (by decide +kernel)

private def box30328_31_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram691_right.bind (run row30328Orientation.signs 32 0x76535382653282a032a063b8a3b753b7a0b782b6a2b5b27586738073b3706370b310531063b8a8b786758765b3a26572a37231726072b052b271b071a05132707210b3a772b5b1a571a5a175a1727120b2a672b571a5ba75))).map Grid.toRows)
private def box30328_31_gram693_run0 : Option (Grid 12) := box30328_31_gram693_run0Rows.map Grid.ofRows
private theorem box30328_31_gram693_run0_eq : (box30328_31_gram691_right.bind (run row30328Orientation.signs 32 0x76535382653282a032a063b8a3b753b7a0b782b6a2b5b27586738073b3706370b310531063b8a8b786758765b3a26572a37231726072b052b271b071a05132707210b3a772b5b1a571a5a175a1727120b2a672b571a5ba75)) = box30328_31_gram693_run0 := by decide +kernel

private def box30328_31_gram693_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram693_run0.bind (run row30328Orientation.signs 12 0x76535382653282a032a063b8a3b753b7a0b782b6a2b5b275))).map Grid.toRows)
private def box30328_31_gram693_run32 : Option (Grid 12) := box30328_31_gram693_run32Rows.map Grid.ofRows
private theorem box30328_31_gram693_run32_eq : (box30328_31_gram693_run0.bind (run row30328Orientation.signs 12 0x76535382653282a032a063b8a3b753b7a0b782b6a2b5b275)) = box30328_31_gram693_run32 := by decide +kernel

private theorem box30328_31_gram693_run : box30328_31_gram691_right.bind (run row30328Orientation.signs 44 0x76535382653282a032a063b8a3b753b7a0b782b6a2b5b27586738073b3706370b310531063b8a8b786758765b3a26572a37231726072b052b271b071a05132707210b3a772b5b1a571a5a175a1727120b2a672b571a5ba75) = box30328_31_gram693_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x76535382653282a032a063b8a3b753b7a0b782b6a2b5b27586738073b3706370b310531063b8a8b786758765b3a26572a37231726072b052b271b071a05132707210b3a772b5b1a571a5a175a1727120b2a672b571a5ba75 box30328_31_gram693_run0_eq (box30328_31_gram693_run32_eq)

def box30328_31_gram693 : Tree 12 := .close 44 0x76535382653282a032a063b8a3b753b7a0b782b6a2b5b27586738073b3706370b310531063b8a8b786758765b3a26572a37231726072b052b271b071a05132707210b3a772b5b1a571a5a175a1727120b2a672b571a5ba75
private theorem box30328_31_gram693_checked : box30328_31_gram693.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram691_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram693_run (by decide +kernel)

def box30328_31_gram691 : Tree 12 := .split 0 0x0 5 7 (-140781877456101) box30328_31_gram692 box30328_31_gram693
private theorem box30328_31_gram691_checked : box30328_31_gram691.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram689_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram691_run box30328_31_gram691_left_eq box30328_31_gram691_right_eq box30328_31_gram692_checked box30328_31_gram693_checked

def box30328_31_gram689 : Tree 12 := .split 41 0x71a56372a172721071a5a17232707120721072b5b2a671a5a672a1727120721072b571a5b2a6a6727210a1b771a5a1b0712072b5a0b5b052a051a1b7b2a6b0a5a672712072b5a0b571a5b2a672a6a1522150 0 7 (86448839603442) box30328_31_gram690 box30328_31_gram691
theorem box30328_31_gram689_checked : box30328_31_gram689.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram688_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram689_run box30328_31_gram689_left_eq box30328_31_gram689_right_eq box30328_31_gram690_checked box30328_31_gram691_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
