module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box26.Bounds

/-! # Gram checks for row 30328 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_26_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram411_left.bind (run row30328Orientation.signs 7 0xa05172b5a0b5a152b052b2512150))).map Grid.toRows)
private def box30328_26_gram412_run0 : Option (Grid 12) := box30328_26_gram412_run0Rows.map Grid.ofRows
private theorem box30328_26_gram412_run0_eq : (box30328_26_gram411_left.bind (run row30328Orientation.signs 7 0xa05172b5a0b5a152b052b2512150)) = box30328_26_gram412_run0 := by decide +kernel

private theorem box30328_26_gram412_run : box30328_26_gram411_left.bind (run row30328Orientation.signs 7 0xa05172b5a0b5a152b052b2512150) = box30328_26_gram412_run0 :=
  box30328_26_gram412_run0_eq

private def box30328_26_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram412_run0 0 0 0 7 (50318914074800) false).map Grid.toRows)
private def box30328_26_gram412_left : Option (Grid 12) := box30328_26_gram412_leftRows.map Grid.ofRows
private theorem box30328_26_gram412_left_eq : splitChild? row30328Orientation.signs box30328_26_gram412_run0 0 0 0 7 (50318914074800) false = box30328_26_gram412_left := by decide +kernel

private def box30328_26_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram412_run0 0 0 0 7 (50318914074800) true).map Grid.toRows)
private def box30328_26_gram412_right : Option (Grid 12) := box30328_26_gram412_rightRows.map Grid.ofRows
private theorem box30328_26_gram412_right_eq : splitChild? row30328Orientation.signs box30328_26_gram412_run0 0 0 0 7 (50318914074800) true = box30328_26_gram412_right := by decide +kernel

private def box30328_26_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram412_left.bind (run row30328Orientation.signs 2 0x72a07120))).map Grid.toRows)
private def box30328_26_gram413_run0 : Option (Grid 12) := box30328_26_gram413_run0Rows.map Grid.ofRows
private theorem box30328_26_gram413_run0_eq : (box30328_26_gram412_left.bind (run row30328Orientation.signs 2 0x72a07120)) = box30328_26_gram413_run0 := by decide +kernel

private theorem box30328_26_gram413_run : box30328_26_gram412_left.bind (run row30328Orientation.signs 2 0x72a07120) = box30328_26_gram413_run0 :=
  box30328_26_gram413_run0_eq

private def box30328_26_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram413_run0 0 0 5 7 (-147645824329605) false).map Grid.toRows)
private def box30328_26_gram413_left : Option (Grid 12) := box30328_26_gram413_leftRows.map Grid.ofRows
private theorem box30328_26_gram413_left_eq : splitChild? row30328Orientation.signs box30328_26_gram413_run0 0 0 5 7 (-147645824329605) false = box30328_26_gram413_left := by decide +kernel

private def box30328_26_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram413_run0 0 0 5 7 (-147645824329605) true).map Grid.toRows)
private def box30328_26_gram413_right : Option (Grid 12) := box30328_26_gram413_rightRows.map Grid.ofRows
private theorem box30328_26_gram413_right_eq : splitChild? row30328Orientation.signs box30328_26_gram413_run0 0 0 5 7 (-147645824329605) true = box30328_26_gram413_right := by decide +kernel

private def box30328_26_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram413_left.bind (run row30328Orientation.signs 26 0xb052b271b07171b072a0a270b1702170a0b772b571a5a175b052b271a05121707210a1b771a5a1727120721072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_26_gram414_run0 : Option (Grid 12) := box30328_26_gram414_run0Rows.map Grid.ofRows
private theorem box30328_26_gram414_run0_eq : (box30328_26_gram413_left.bind (run row30328Orientation.signs 26 0xb052b271b07171b072a0a270b1702170a0b772b571a5a175b052b271a05121707210a1b771a5a1727120721072b5b2a571a5ba75)) = box30328_26_gram414_run0 := by decide +kernel

private theorem box30328_26_gram414_run : box30328_26_gram413_left.bind (run row30328Orientation.signs 26 0xb052b271b07171b072a0a270b1702170a0b772b571a5a175b052b271a05121707210a1b771a5a1727120721072b5b2a571a5ba75) = box30328_26_gram414_run0 :=
  box30328_26_gram414_run0_eq

def box30328_26_gram414 : Tree 12 := .close 26 0xb052b271b07171b072a0a270b1702170a0b772b571a5a175b052b271a05121707210a1b771a5a1727120721072b5b2a571a5ba75
private theorem box30328_26_gram414_checked : box30328_26_gram414.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram413_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram414_run (by decide +kernel)

private def box30328_26_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram413_right.bind (run row30328Orientation.signs 12 0x7250721072b571a5a172b2717120721072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_26_gram415_run0 : Option (Grid 12) := box30328_26_gram415_run0Rows.map Grid.ofRows
private theorem box30328_26_gram415_run0_eq : (box30328_26_gram413_right.bind (run row30328Orientation.signs 12 0x7250721072b571a5a172b2717120721072b5b2a571a5ba75)) = box30328_26_gram415_run0 := by decide +kernel

private theorem box30328_26_gram415_run : box30328_26_gram413_right.bind (run row30328Orientation.signs 12 0x7250721072b571a5a172b2717120721072b5b2a571a5ba75) = box30328_26_gram415_run0 :=
  box30328_26_gram415_run0_eq

def box30328_26_gram415 : Tree 12 := .close 12 0x7250721072b571a5a172b2717120721072b5b2a571a5ba75
private theorem box30328_26_gram415_checked : box30328_26_gram415.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram413_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram415_run (by decide +kernel)

def box30328_26_gram413 : Tree 12 := .split 2 0x72a07120 5 7 (-147645824329605) box30328_26_gram414 box30328_26_gram415
private theorem box30328_26_gram413_checked : box30328_26_gram413.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram412_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram413_run box30328_26_gram413_left_eq box30328_26_gram413_right_eq box30328_26_gram414_checked box30328_26_gram415_checked

private theorem box30328_26_gram416_run : box30328_26_gram412_right.bind (run row30328Orientation.signs 0 0x0) = box30328_26_gram412_right :=
  run_from_zero row30328Orientation.signs 0 box30328_26_gram412_right

private def box30328_26_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram412_right 0 0 5 7 (-147645824329605) false).map Grid.toRows)
private def box30328_26_gram416_left : Option (Grid 12) := box30328_26_gram416_leftRows.map Grid.ofRows
private theorem box30328_26_gram416_left_eq : splitChild? row30328Orientation.signs box30328_26_gram412_right 0 0 5 7 (-147645824329605) false = box30328_26_gram416_left := by decide +kernel

private def box30328_26_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram412_right 0 0 5 7 (-147645824329605) true).map Grid.toRows)
private def box30328_26_gram416_right : Option (Grid 12) := box30328_26_gram416_rightRows.map Grid.ofRows
private theorem box30328_26_gram416_right_eq : splitChild? row30328Orientation.signs box30328_26_gram412_right 0 0 5 7 (-147645824329605) true = box30328_26_gram416_right := by decide +kernel

private def box30328_26_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram416_left.bind (run row30328Orientation.signs 6 0x71a5a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_26_gram417_run0 : Option (Grid 12) := box30328_26_gram417_run0Rows.map Grid.ofRows
private theorem box30328_26_gram417_run0_eq : (box30328_26_gram416_left.bind (run row30328Orientation.signs 6 0x71a5a05172b5a1b5b2a5ba75)) = box30328_26_gram417_run0 := by decide +kernel

private theorem box30328_26_gram417_run : box30328_26_gram416_left.bind (run row30328Orientation.signs 6 0x71a5a05172b5a1b5b2a5ba75) = box30328_26_gram417_run0 :=
  box30328_26_gram417_run0_eq

private def box30328_26_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram417_run0 0 0 0 5 (174820334923397) false).map Grid.toRows)
private def box30328_26_gram417_left : Option (Grid 12) := box30328_26_gram417_leftRows.map Grid.ofRows
private theorem box30328_26_gram417_left_eq : splitChild? row30328Orientation.signs box30328_26_gram417_run0 0 0 0 5 (174820334923397) false = box30328_26_gram417_left := by decide +kernel

private def box30328_26_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_26_gram417_run0 0 0 0 5 (174820334923397) true).map Grid.toRows)
private def box30328_26_gram417_right : Option (Grid 12) := box30328_26_gram417_rightRows.map Grid.ofRows
private theorem box30328_26_gram417_right_eq : splitChild? row30328Orientation.signs box30328_26_gram417_run0 0 0 0 5 (174820334923397) true = box30328_26_gram417_right := by decide +kernel

private def box30328_26_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram417_left.bind (run row30328Orientation.signs 32 0x918498729172873271b097a082a072a08130321031b782b680b692a6a2b58073a853865390a2657263725372a072b2a072a032a0ba70a670b3706370b170b3105310a8b781b792a6a2b5b1a58675a1758765a6726572a3723172a0726072b052b271b071a051a1b03270b1703170217071207210a0b772b571a5a172b052b271b071a05171207210b0a52150))).map Grid.toRows)
private def box30328_26_gram418_run0 : Option (Grid 12) := box30328_26_gram418_run0Rows.map Grid.ofRows
private theorem box30328_26_gram418_run0_eq : (box30328_26_gram417_left.bind (run row30328Orientation.signs 32 0x918498729172873271b097a082a072a08130321031b782b680b692a6a2b58073a853865390a2657263725372a072b2a072a032a0ba70a670b3706370b170b3105310a8b781b792a6a2b5b1a58675a1758765a6726572a3723172a0726072b052b271b071a051a1b03270b1703170217071207210a0b772b571a5a172b052b271b071a05171207210b0a52150)) = box30328_26_gram418_run0 := by decide +kernel

private def box30328_26_gram418_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram418_run0.bind (run row30328Orientation.signs 32 0x918498729172873271b097a082a072a08130321031b782b680b692a6a2b58073a853865390a2657263725372a072b2a072a032a0ba70a670b3706370b170b3105310a8b781b792a6a2b5b1a5))).map Grid.toRows)
private def box30328_26_gram418_run32 : Option (Grid 12) := box30328_26_gram418_run32Rows.map Grid.ofRows
private theorem box30328_26_gram418_run32_eq : (box30328_26_gram418_run0.bind (run row30328Orientation.signs 32 0x918498729172873271b097a082a072a08130321031b782b680b692a6a2b58073a853865390a2657263725372a072b2a072a032a0ba70a670b3706370b170b3105310a8b781b792a6a2b5b1a5)) = box30328_26_gram418_run32 := by decide +kernel

private def box30328_26_gram418_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram418_run32.bind (run row30328Orientation.signs 6 0x918498729172873271b097a0))).map Grid.toRows)
private def box30328_26_gram418_run64 : Option (Grid 12) := box30328_26_gram418_run64Rows.map Grid.ofRows
private theorem box30328_26_gram418_run64_eq : (box30328_26_gram418_run32.bind (run row30328Orientation.signs 6 0x918498729172873271b097a0)) = box30328_26_gram418_run64 := by decide +kernel

private theorem box30328_26_gram418_run : box30328_26_gram417_left.bind (run row30328Orientation.signs 70 0x918498729172873271b097a082a072a08130321031b782b680b692a6a2b58073a853865390a2657263725372a072b2a072a032a0ba70a670b3706370b170b3105310a8b781b792a6a2b5b1a58675a1758765a6726572a3723172a0726072b052b271b071a051a1b03270b1703170217071207210a0b772b571a5a172b052b271b071a05171207210b0a52150) = box30328_26_gram418_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0x918498729172873271b097a082a072a08130321031b782b680b692a6a2b58073a853865390a2657263725372a072b2a072a032a0ba70a670b3706370b170b3105310a8b781b792a6a2b5b1a58675a1758765a6726572a3723172a0726072b052b271b071a051a1b03270b1703170217071207210a0b772b571a5a172b052b271b071a05171207210b0a52150 box30328_26_gram418_run0_eq (run_from_eq row30328Orientation.signs 32 6 0x918498729172873271b097a082a072a08130321031b782b680b692a6a2b58073a853865390a2657263725372a072b2a072a032a0ba70a670b3706370b170b3105310a8b781b792a6a2b5b1a5 box30328_26_gram418_run32_eq (box30328_26_gram418_run64_eq))

def box30328_26_gram418 : Tree 12 := .close 70 0x918498729172873271b097a082a072a08130321031b782b680b692a6a2b58073a853865390a2657263725372a072b2a072a032a0ba70a670b3706370b170b3105310a8b781b792a6a2b5b1a58675a1758765a6726572a3723172a0726072b052b271b071a051a1b03270b1703170217071207210a0b772b571a5a172b052b271b071a05171207210b0a52150
private theorem box30328_26_gram418_checked : box30328_26_gram418.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram417_left = true :=
  Tree.checkToFrom_close_eq box30328_26_gram418_run (by decide +kernel)

private def box30328_26_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram417_right.bind (run row30328Orientation.signs 32 0x7631632132a0716031607630613061a963b831b7918486539872a672a372a17291728172607287326532a6b071b097a072a032a0ba708730b310531063b882b680b692a6a2b5b1a587658673825390a26572a372a172a0726072b052b271b071a051a6b071b082a072a032a0ba7063703170b310531063b8a8b781b731b792a6a2b5b1a58765867382738073a853a6726572a372a172a0726072b052b271b071a051a1b071b072a032a0a67063703170b310531063b831b7a2b5b1a5867587656572a372a172a0726072b052b271b071a051a1b071b072a032a03170b310a2b5b1a5a175a37263723172a072b052b271b071a051a1b071b072a032707210a2b572b5b1a571a5a172a072b052b271b071a051a1b07120721072b5a0b571a5a172b052b271b071a051a1b07120721072b5a0b571a5b0a5a1b2b052b2a12150))).map Grid.toRows)
private def box30328_26_gram419_run0 : Option (Grid 12) := box30328_26_gram419_run0Rows.map Grid.ofRows
private theorem box30328_26_gram419_run0_eq : (box30328_26_gram417_right.bind (run row30328Orientation.signs 32 0x7631632132a0716031607630613061a963b831b7918486539872a672a372a17291728172607287326532a6b071b097a072a032a0ba708730b310531063b882b680b692a6a2b5b1a587658673825390a26572a372a172a0726072b052b271b071a051a6b071b082a072a032a0ba7063703170b310531063b8a8b781b731b792a6a2b5b1a58765867382738073a853a6726572a372a172a0726072b052b271b071a051a1b071b072a032a0a67063703170b310531063b831b7a2b5b1a5867587656572a372a172a0726072b052b271b071a051a1b071b072a032a03170b310a2b5b1a5a175a37263723172a072b052b271b071a051a1b071b072a032707210a2b572b5b1a571a5a172a072b052b271b071a051a1b07120721072b5a0b571a5a172b052b271b071a051a1b07120721072b5a0b571a5b0a5a1b2b052b2a12150)) = box30328_26_gram419_run0 := by decide +kernel

private def box30328_26_gram419_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram419_run0.bind (run row30328Orientation.signs 32 0x7631632132a0716031607630613061a963b831b7918486539872a672a372a17291728172607287326532a6b071b097a072a032a0ba708730b310531063b882b680b692a6a2b5b1a587658673825390a26572a372a172a0726072b052b271b071a051a6b071b082a072a032a0ba7063703170b310531063b8a8b781b731b792a6a2b5b1a58765867382738073a853a6726572a372a172a0726072b052b271b071a051a1b071b072a032a0a67063703170b310531063b831b7a2b5b1a5867587656572a372a172a0726072b052b271b071a051a1b071b072a032a03170b310a2b5b1a5a175a37263723172a072b052b271b071a051a1b071b072a032707210))).map Grid.toRows)
private def box30328_26_gram419_run32 : Option (Grid 12) := box30328_26_gram419_run32Rows.map Grid.ofRows
private theorem box30328_26_gram419_run32_eq : (box30328_26_gram419_run0.bind (run row30328Orientation.signs 32 0x7631632132a0716031607630613061a963b831b7918486539872a672a372a17291728172607287326532a6b071b097a072a032a0ba708730b310531063b882b680b692a6a2b5b1a587658673825390a26572a372a172a0726072b052b271b071a051a6b071b082a072a032a0ba7063703170b310531063b8a8b781b731b792a6a2b5b1a58765867382738073a853a6726572a372a172a0726072b052b271b071a051a1b071b072a032a0a67063703170b310531063b831b7a2b5b1a5867587656572a372a172a0726072b052b271b071a051a1b071b072a032a03170b310a2b5b1a5a175a37263723172a072b052b271b071a051a1b071b072a032707210)) = box30328_26_gram419_run32 := by decide +kernel

private def box30328_26_gram419_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram419_run32.bind (run row30328Orientation.signs 32 0x7631632132a0716031607630613061a963b831b7918486539872a672a372a17291728172607287326532a6b071b097a072a032a0ba708730b310531063b882b680b692a6a2b5b1a587658673825390a26572a372a172a0726072b052b271b071a051a6b071b082a072a032a0ba7063703170b310531063b8a8b781b731b792a6a2b5b1a58765867382738073a853a6726572a372a172a0726072b052b271b071a051a1b071b072a032a0a67063703170b310531063b831b7a2b5b1a58675))).map Grid.toRows)
private def box30328_26_gram419_run64 : Option (Grid 12) := box30328_26_gram419_run64Rows.map Grid.ofRows
private theorem box30328_26_gram419_run64_eq : (box30328_26_gram419_run32.bind (run row30328Orientation.signs 32 0x7631632132a0716031607630613061a963b831b7918486539872a672a372a17291728172607287326532a6b071b097a072a032a0ba708730b310531063b882b680b692a6a2b5b1a587658673825390a26572a372a172a0726072b052b271b071a051a6b071b082a072a032a0ba7063703170b310531063b8a8b781b731b792a6a2b5b1a58765867382738073a853a6726572a372a172a0726072b052b271b071a051a1b071b072a032a0a67063703170b310531063b831b7a2b5b1a58675)) = box30328_26_gram419_run64 := by decide +kernel

private def box30328_26_gram419_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram419_run64.bind (run row30328Orientation.signs 32 0x7631632132a0716031607630613061a963b831b7918486539872a672a372a17291728172607287326532a6b071b097a072a032a0ba708730b310531063b882b680b692a6a2b5b1a587658673825390a26572a372a172a0726072b052b271b071a051a6b071b082a072a032a0ba7063703170b310531063b8a8b781b731b7))).map Grid.toRows)
private def box30328_26_gram419_run96 : Option (Grid 12) := box30328_26_gram419_run96Rows.map Grid.ofRows
private theorem box30328_26_gram419_run96_eq : (box30328_26_gram419_run64.bind (run row30328Orientation.signs 32 0x7631632132a0716031607630613061a963b831b7918486539872a672a372a17291728172607287326532a6b071b097a072a032a0ba708730b310531063b882b680b692a6a2b5b1a587658673825390a26572a372a172a0726072b052b271b071a051a6b071b082a072a032a0ba7063703170b310531063b8a8b781b731b7)) = box30328_26_gram419_run96 := by decide +kernel

private def box30328_26_gram419_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram419_run96.bind (run row30328Orientation.signs 31 0x7631632132a0716031607630613061a963b831b7918486539872a672a372a17291728172607287326532a6b071b097a072a032a0ba708730b310531063b8))).map Grid.toRows)
private def box30328_26_gram419_run128 : Option (Grid 12) := box30328_26_gram419_run128Rows.map Grid.ofRows
private theorem box30328_26_gram419_run128_eq : (box30328_26_gram419_run96.bind (run row30328Orientation.signs 31 0x7631632132a0716031607630613061a963b831b7918486539872a672a372a17291728172607287326532a6b071b097a072a032a0ba708730b310531063b8)) = box30328_26_gram419_run128 := by decide +kernel

private theorem box30328_26_gram419_run : box30328_26_gram417_right.bind (run row30328Orientation.signs 159 0x7631632132a0716031607630613061a963b831b7918486539872a672a372a17291728172607287326532a6b071b097a072a032a0ba708730b310531063b882b680b692a6a2b5b1a587658673825390a26572a372a172a0726072b052b271b071a051a6b071b082a072a032a0ba7063703170b310531063b8a8b781b731b792a6a2b5b1a58765867382738073a853a6726572a372a172a0726072b052b271b071a051a1b071b072a032a0a67063703170b310531063b831b7a2b5b1a5867587656572a372a172a0726072b052b271b071a051a1b071b072a032a03170b310a2b5b1a5a175a37263723172a072b052b271b071a051a1b071b072a032707210a2b572b5b1a571a5a172a072b052b271b071a051a1b07120721072b5a0b571a5a172b052b271b071a051a1b07120721072b5a0b571a5b0a5a1b2b052b2a12150) = box30328_26_gram419_run128 :=
  run_from_eq row30328Orientation.signs 32 127 0x7631632132a0716031607630613061a963b831b7918486539872a672a372a17291728172607287326532a6b071b097a072a032a0ba708730b310531063b882b680b692a6a2b5b1a587658673825390a26572a372a172a0726072b052b271b071a051a6b071b082a072a032a0ba7063703170b310531063b8a8b781b731b792a6a2b5b1a58765867382738073a853a6726572a372a172a0726072b052b271b071a051a1b071b072a032a0a67063703170b310531063b831b7a2b5b1a5867587656572a372a172a0726072b052b271b071a051a1b071b072a032a03170b310a2b5b1a5a175a37263723172a072b052b271b071a051a1b071b072a032707210a2b572b5b1a571a5a172a072b052b271b071a051a1b07120721072b5a0b571a5a172b052b271b071a051a1b07120721072b5a0b571a5b0a5a1b2b052b2a12150 box30328_26_gram419_run0_eq (run_from_eq row30328Orientation.signs 32 95 0x7631632132a0716031607630613061a963b831b7918486539872a672a372a17291728172607287326532a6b071b097a072a032a0ba708730b310531063b882b680b692a6a2b5b1a587658673825390a26572a372a172a0726072b052b271b071a051a6b071b082a072a032a0ba7063703170b310531063b8a8b781b731b792a6a2b5b1a58765867382738073a853a6726572a372a172a0726072b052b271b071a051a1b071b072a032a0a67063703170b310531063b831b7a2b5b1a5867587656572a372a172a0726072b052b271b071a051a1b071b072a032a03170b310a2b5b1a5a175a37263723172a072b052b271b071a051a1b071b072a032707210 box30328_26_gram419_run32_eq (run_from_eq row30328Orientation.signs 32 63 0x7631632132a0716031607630613061a963b831b7918486539872a672a372a17291728172607287326532a6b071b097a072a032a0ba708730b310531063b882b680b692a6a2b5b1a587658673825390a26572a372a172a0726072b052b271b071a051a6b071b082a072a032a0ba7063703170b310531063b8a8b781b731b792a6a2b5b1a58765867382738073a853a6726572a372a172a0726072b052b271b071a051a1b071b072a032a0a67063703170b310531063b831b7a2b5b1a58675 box30328_26_gram419_run64_eq (run_from_eq row30328Orientation.signs 32 31 0x7631632132a0716031607630613061a963b831b7918486539872a672a372a17291728172607287326532a6b071b097a072a032a0ba708730b310531063b882b680b692a6a2b5b1a587658673825390a26572a372a172a0726072b052b271b071a051a6b071b082a072a032a0ba7063703170b310531063b8a8b781b731b7 box30328_26_gram419_run96_eq (box30328_26_gram419_run128_eq))))

def box30328_26_gram419 : Tree 12 := .close 159 0x7631632132a0716031607630613061a963b831b7918486539872a672a372a17291728172607287326532a6b071b097a072a032a0ba708730b310531063b882b680b692a6a2b5b1a587658673825390a26572a372a172a0726072b052b271b071a051a6b071b082a072a032a0ba7063703170b310531063b8a8b781b731b792a6a2b5b1a58765867382738073a853a6726572a372a172a0726072b052b271b071a051a1b071b072a032a0a67063703170b310531063b831b7a2b5b1a5867587656572a372a172a0726072b052b271b071a051a1b071b072a032a03170b310a2b5b1a5a175a37263723172a072b052b271b071a051a1b071b072a032707210a2b572b5b1a571a5a172a072b052b271b071a051a1b07120721072b5a0b571a5a172b052b271b071a051a1b07120721072b5a0b571a5b0a5a1b2b052b2a12150
private theorem box30328_26_gram419_checked : box30328_26_gram419.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram417_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram419_run (by decide +kernel)

def box30328_26_gram417 : Tree 12 := .split 6 0x71a5a05172b5a1b5b2a5ba75 0 5 (174820334923397) box30328_26_gram418 box30328_26_gram419
private theorem box30328_26_gram417_checked : box30328_26_gram417.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram416_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram417_run box30328_26_gram417_left_eq box30328_26_gram417_right_eq box30328_26_gram418_checked box30328_26_gram419_checked

private def box30328_26_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram416_right.bind (run row30328Orientation.signs 32 0x71505071705171b0b052b271b07171b072a02170a0b7a2b572b5b1a571a5b275a175b052b271a051a1b071b0a072b052b271b0717210b0a771a5a051a1b7712072b5b2a671a5a6b7ba75))).map Grid.toRows)
private def box30328_26_gram420_run0 : Option (Grid 12) := box30328_26_gram420_run0Rows.map Grid.ofRows
private theorem box30328_26_gram420_run0_eq : (box30328_26_gram416_right.bind (run row30328Orientation.signs 32 0x71505071705171b0b052b271b07171b072a02170a0b7a2b572b5b1a571a5b275a175b052b271a051a1b071b0a072b052b271b0717210b0a771a5a051a1b7712072b5b2a671a5a6b7ba75)) = box30328_26_gram420_run0 := by decide +kernel

private def box30328_26_gram420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_26_gram420_run0.bind (run row30328Orientation.signs 5 0x71505071705171b0b052))).map Grid.toRows)
private def box30328_26_gram420_run32 : Option (Grid 12) := box30328_26_gram420_run32Rows.map Grid.ofRows
private theorem box30328_26_gram420_run32_eq : (box30328_26_gram420_run0.bind (run row30328Orientation.signs 5 0x71505071705171b0b052)) = box30328_26_gram420_run32 := by decide +kernel

private theorem box30328_26_gram420_run : box30328_26_gram416_right.bind (run row30328Orientation.signs 37 0x71505071705171b0b052b271b07171b072a02170a0b7a2b572b5b1a571a5b275a175b052b271a051a1b071b0a072b052b271b0717210b0a771a5a051a1b7712072b5b2a671a5a6b7ba75) = box30328_26_gram420_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x71505071705171b0b052b271b07171b072a02170a0b7a2b572b5b1a571a5b275a175b052b271a051a1b071b0a072b052b271b0717210b0a771a5a051a1b7712072b5b2a671a5a6b7ba75 box30328_26_gram420_run0_eq (box30328_26_gram420_run32_eq)

def box30328_26_gram420 : Tree 12 := .close 37 0x71505071705171b0b052b271b07171b072a02170a0b7a2b572b5b1a571a5b275a175b052b271a051a1b071b0a072b052b271b0717210b0a771a5a051a1b7712072b5b2a671a5a6b7ba75
private theorem box30328_26_gram420_checked : box30328_26_gram420.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram416_right = true :=
  Tree.checkToFrom_close_eq box30328_26_gram420_run (by decide +kernel)

def box30328_26_gram416 : Tree 12 := .split 0 0x0 5 7 (-147645824329605) box30328_26_gram417 box30328_26_gram420
private theorem box30328_26_gram416_checked : box30328_26_gram416.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram412_right = true :=
  Tree.checkToFrom_split_eq box30328_26_gram416_run box30328_26_gram416_left_eq box30328_26_gram416_right_eq box30328_26_gram417_checked box30328_26_gram420_checked

def box30328_26_gram412 : Tree 12 := .split 7 0xa05172b5a0b5a152b052b2512150 0 7 (50318914074800) box30328_26_gram413 box30328_26_gram416
theorem box30328_26_gram412_checked : box30328_26_gram412.checkToFrom row30328Orientation.signs (fun _ => false) box30328_26_gram411_left = true :=
  Tree.checkToFrom_split_eq box30328_26_gram412_run box30328_26_gram412_left_eq box30328_26_gram412_right_eq box30328_26_gram413_checked box30328_26_gram416_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
