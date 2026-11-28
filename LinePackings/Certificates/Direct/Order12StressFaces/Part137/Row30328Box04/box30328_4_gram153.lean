module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.Bounds

/-! # Gram checks for row 30328 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_4_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram152_left.bind (run row30328Orientation.signs 3 0x6120b2512150))).map Grid.toRows)
private def box30328_4_gram153_run0 : Option (Grid 12) := box30328_4_gram153_run0Rows.map Grid.ofRows
private theorem box30328_4_gram153_run0_eq : (box30328_4_gram152_left.bind (run row30328Orientation.signs 3 0x6120b2512150)) = box30328_4_gram153_run0 := by decide +kernel

private theorem box30328_4_gram153_run : box30328_4_gram152_left.bind (run row30328Orientation.signs 3 0x6120b2512150) = box30328_4_gram153_run0 :=
  box30328_4_gram153_run0_eq

private def box30328_4_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram153_run0 0 0 0 7 (86612758542120) false).map Grid.toRows)
private def box30328_4_gram153_left : Option (Grid 12) := box30328_4_gram153_leftRows.map Grid.ofRows
private theorem box30328_4_gram153_left_eq : splitChild? row30328Orientation.signs box30328_4_gram153_run0 0 0 0 7 (86612758542120) false = box30328_4_gram153_left := by decide +kernel

private def box30328_4_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram153_run0 0 0 0 7 (86612758542120) true).map Grid.toRows)
private def box30328_4_gram153_right : Option (Grid 12) := box30328_4_gram153_rightRows.map Grid.ofRows
private theorem box30328_4_gram153_right_eq : splitChild? row30328Orientation.signs box30328_4_gram153_run0 0 0 0 7 (86612758542120) true = box30328_4_gram153_right := by decide +kernel

private theorem box30328_4_gram154_run : box30328_4_gram153_left.bind (run row30328Orientation.signs 0 0x0) = box30328_4_gram153_left :=
  run_from_zero row30328Orientation.signs 0 box30328_4_gram153_left

private def box30328_4_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram153_left 0 0 5 7 (-136189205807270) false).map Grid.toRows)
private def box30328_4_gram154_left : Option (Grid 12) := box30328_4_gram154_leftRows.map Grid.ofRows
private theorem box30328_4_gram154_left_eq : splitChild? row30328Orientation.signs box30328_4_gram153_left 0 0 5 7 (-136189205807270) false = box30328_4_gram154_left := by decide +kernel

private def box30328_4_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram153_left 0 0 5 7 (-136189205807270) true).map Grid.toRows)
private def box30328_4_gram154_right : Option (Grid 12) := box30328_4_gram154_rightRows.map Grid.ofRows
private theorem box30328_4_gram154_right_eq : splitChild? row30328Orientation.signs box30328_4_gram153_left 0 0 5 7 (-136189205807270) true = box30328_4_gram154_right := by decide +kernel

private def box30328_4_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram154_left.bind (run row30328Orientation.signs 32 0x856386538572657263725372873265717261762171b082a072a032a0531061a963b8a8b782b6a2b5b1a586758073a853a6726572a3725372a172917261723172a072b052a05187b0a1b071b0b2a072a032a0a670b370a270b1702170b310531092a672b5b1a571a5a17597a2a672a3723172a0726072b052b271b071a051a1b071b072a03270217092a672b571a5a672a172a072b052b271b071a051a1b07120721072b571a5a172a072b052b271721071a5b0a5a051712072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_4_gram155_run0 : Option (Grid 12) := box30328_4_gram155_run0Rows.map Grid.ofRows
private theorem box30328_4_gram155_run0_eq : (box30328_4_gram154_left.bind (run row30328Orientation.signs 32 0x856386538572657263725372873265717261762171b082a072a032a0531061a963b8a8b782b6a2b5b1a586758073a853a6726572a3725372a172917261723172a072b052a05187b0a1b071b0b2a072a032a0a670b370a270b1702170b310531092a672b5b1a571a5a17597a2a672a3723172a0726072b052b271b071a051a1b071b072a03270217092a672b571a5a672a172a072b052b271b071a051a1b07120721072b571a5a172a072b052b271721071a5b0a5a051712072b5a1b5b2a5ba75)) = box30328_4_gram155_run0 := by decide +kernel

private def box30328_4_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram155_run0.bind (run row30328Orientation.signs 32 0x856386538572657263725372873265717261762171b082a072a032a0531061a963b8a8b782b6a2b5b1a586758073a853a6726572a3725372a172917261723172a072b052a05187b0a1b071b0b2a072a032a0a670b370a270b1702170b310531092a672b5b1a571a5a17597a2a672a3723172a0726072b052b271b071a051a1b0))).map Grid.toRows)
private def box30328_4_gram155_run32 : Option (Grid 12) := box30328_4_gram155_run32Rows.map Grid.ofRows
private theorem box30328_4_gram155_run32_eq : (box30328_4_gram155_run0.bind (run row30328Orientation.signs 32 0x856386538572657263725372873265717261762171b082a072a032a0531061a963b8a8b782b6a2b5b1a586758073a853a6726572a3725372a172917261723172a072b052a05187b0a1b071b0b2a072a032a0a670b370a270b1702170b310531092a672b5b1a571a5a17597a2a672a3723172a0726072b052b271b071a051a1b0)) = box30328_4_gram155_run32 := by decide +kernel

private def box30328_4_gram155_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram155_run32.bind (run row30328Orientation.signs 32 0x856386538572657263725372873265717261762171b082a072a032a0531061a963b8a8b782b6a2b5b1a586758073a853a6726572a3725372a172917261723172))).map Grid.toRows)
private def box30328_4_gram155_run64 : Option (Grid 12) := box30328_4_gram155_run64Rows.map Grid.ofRows
private theorem box30328_4_gram155_run64_eq : (box30328_4_gram155_run32.bind (run row30328Orientation.signs 32 0x856386538572657263725372873265717261762171b082a072a032a0531061a963b8a8b782b6a2b5b1a586758073a853a6726572a3725372a172917261723172)) = box30328_4_gram155_run64 := by decide +kernel

private theorem box30328_4_gram155_run : box30328_4_gram154_left.bind (run row30328Orientation.signs 96 0x856386538572657263725372873265717261762171b082a072a032a0531061a963b8a8b782b6a2b5b1a586758073a853a6726572a3725372a172917261723172a072b052a05187b0a1b071b0b2a072a032a0a670b370a270b1702170b310531092a672b5b1a571a5a17597a2a672a3723172a0726072b052b271b071a051a1b071b072a03270217092a672b571a5a672a172a072b052b271b071a051a1b07120721072b571a5a172a072b052b271721071a5b0a5a051712072b5a1b5b2a5ba75) = box30328_4_gram155_run64 :=
  run_from_eq row30328Orientation.signs 32 64 0x856386538572657263725372873265717261762171b082a072a032a0531061a963b8a8b782b6a2b5b1a586758073a853a6726572a3725372a172917261723172a072b052a05187b0a1b071b0b2a072a032a0a670b370a270b1702170b310531092a672b5b1a571a5a17597a2a672a3723172a0726072b052b271b071a051a1b071b072a03270217092a672b571a5a672a172a072b052b271b071a051a1b07120721072b571a5a172a072b052b271721071a5b0a5a051712072b5a1b5b2a5ba75 box30328_4_gram155_run0_eq (run_from_eq row30328Orientation.signs 32 32 0x856386538572657263725372873265717261762171b082a072a032a0531061a963b8a8b782b6a2b5b1a586758073a853a6726572a3725372a172917261723172a072b052a05187b0a1b071b0b2a072a032a0a670b370a270b1702170b310531092a672b5b1a571a5a17597a2a672a3723172a0726072b052b271b071a051a1b0 box30328_4_gram155_run32_eq (box30328_4_gram155_run64_eq))

def box30328_4_gram155 : Tree 12 := .close 96 0x856386538572657263725372873265717261762171b082a072a032a0531061a963b8a8b782b6a2b5b1a586758073a853a6726572a3725372a172917261723172a072b052a05187b0a1b071b0b2a072a032a0a670b370a270b1702170b310531092a672b5b1a571a5a17597a2a672a3723172a0726072b052b271b071a051a1b071b072a03270217092a672b571a5a672a172a072b052b271b071a051a1b07120721072b571a5a172a072b052b271721071a5b0a5a051712072b5a1b5b2a5ba75
private theorem box30328_4_gram155_checked : box30328_4_gram155.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram154_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram155_run (by decide +kernel)

private def box30328_4_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram154_right.bind (run row30328Orientation.signs 24 0xb052b271b07171b0b1702170715071a5a172b052b0717120b2a772b5b271721071a5b0a5a1b772a0712072b571a5ba75))).map Grid.toRows)
private def box30328_4_gram156_run0 : Option (Grid 12) := box30328_4_gram156_run0Rows.map Grid.ofRows
private theorem box30328_4_gram156_run0_eq : (box30328_4_gram154_right.bind (run row30328Orientation.signs 24 0xb052b271b07171b0b1702170715071a5a172b052b0717120b2a772b5b271721071a5b0a5a1b772a0712072b571a5ba75)) = box30328_4_gram156_run0 := by decide +kernel

private theorem box30328_4_gram156_run : box30328_4_gram154_right.bind (run row30328Orientation.signs 24 0xb052b271b07171b0b1702170715071a5a172b052b0717120b2a772b5b271721071a5b0a5a1b772a0712072b571a5ba75) = box30328_4_gram156_run0 :=
  box30328_4_gram156_run0_eq

def box30328_4_gram156 : Tree 12 := .close 24 0xb052b271b07171b0b1702170715071a5a172b052b0717120b2a772b5b271721071a5b0a5a1b772a0712072b571a5ba75
private theorem box30328_4_gram156_checked : box30328_4_gram156.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram154_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram156_run (by decide +kernel)

def box30328_4_gram154 : Tree 12 := .split 0 0x0 5 7 (-136189205807270) box30328_4_gram155 box30328_4_gram156
private theorem box30328_4_gram154_checked : box30328_4_gram154.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram153_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram154_run box30328_4_gram154_left_eq box30328_4_gram154_right_eq box30328_4_gram155_checked box30328_4_gram156_checked

private def box30328_4_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram153_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_4_gram157_run0 : Option (Grid 12) := box30328_4_gram157_run0Rows.map Grid.ofRows
private theorem box30328_4_gram157_run0_eq : (box30328_4_gram153_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_4_gram157_run0 := by decide +kernel

private theorem box30328_4_gram157_run : box30328_4_gram153_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_4_gram157_run0 :=
  box30328_4_gram157_run0_eq

private def box30328_4_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram157_run0 0 0 5 7 (-136189205807270) false).map Grid.toRows)
private def box30328_4_gram157_left : Option (Grid 12) := box30328_4_gram157_leftRows.map Grid.ofRows
private theorem box30328_4_gram157_left_eq : splitChild? row30328Orientation.signs box30328_4_gram157_run0 0 0 5 7 (-136189205807270) false = box30328_4_gram157_left := by decide +kernel

private def box30328_4_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram157_run0 0 0 5 7 (-136189205807270) true).map Grid.toRows)
private def box30328_4_gram157_right : Option (Grid 12) := box30328_4_gram157_rightRows.map Grid.ofRows
private theorem box30328_4_gram157_right_eq : splitChild? row30328Orientation.signs box30328_4_gram157_run0 0 0 5 7 (-136189205807270) true = box30328_4_gram157_right := by decide +kernel

private def box30328_4_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram157_left.bind (run row30328Orientation.signs 32 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a0a0b5b052b2a0a0b5b052b2a0a0b56372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75))).map Grid.toRows)
private def box30328_4_gram158_run0 : Option (Grid 12) := box30328_4_gram158_run0Rows.map Grid.ofRows
private theorem box30328_4_gram158_run0_eq : (box30328_4_gram157_left.bind (run row30328Orientation.signs 32 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a0a0b5b052b2a0a0b5b052b2a0a0b56372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75)) = box30328_4_gram158_run0 := by decide +kernel

private def box30328_4_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram158_run0.bind (run row30328Orientation.signs 24 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0))).map Grid.toRows)
private def box30328_4_gram158_run32 : Option (Grid 12) := box30328_4_gram158_run32Rows.map Grid.ofRows
private theorem box30328_4_gram158_run32_eq : (box30328_4_gram158_run0.bind (run row30328Orientation.signs 24 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0)) = box30328_4_gram158_run32 := by decide +kernel

private theorem box30328_4_gram158_run : box30328_4_gram157_left.bind (run row30328Orientation.signs 56 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a0a0b5b052b2a0a0b5b052b2a0a0b56372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75) = box30328_4_gram158_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a0a0b5b052b2a0a0b5b052b2a0a0b56372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75 box30328_4_gram158_run0_eq (box30328_4_gram158_run32_eq)

private def box30328_4_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram158_run32 0 0 0 5 (169281858596727) false).map Grid.toRows)
private def box30328_4_gram158_left : Option (Grid 12) := box30328_4_gram158_leftRows.map Grid.ofRows
private theorem box30328_4_gram158_left_eq : splitChild? row30328Orientation.signs box30328_4_gram158_run32 0 0 0 5 (169281858596727) false = box30328_4_gram158_left := by decide +kernel

private def box30328_4_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram158_run32 0 0 0 5 (169281858596727) true).map Grid.toRows)
private def box30328_4_gram158_right : Option (Grid 12) := box30328_4_gram158_rightRows.map Grid.ofRows
private theorem box30328_4_gram158_right_eq : splitChild? row30328Orientation.signs box30328_4_gram158_run32 0 0 0 5 (169281858596727) true = box30328_4_gram158_right := by decide +kernel

private def box30328_4_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram158_left.bind (run row30328Orientation.signs 32 0x85638653538263728532653272a032a063b882b682a386738273a853a253a3726372a072a05172a032a0b310531063b8a8b7a2b5867587656572a372a172a072b271b071a051a1b071b0b3a072a032a031706520712072b5a0b571a5a37231726072b052a051a1b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a02150))).map Grid.toRows)
private def box30328_4_gram159_run0 : Option (Grid 12) := box30328_4_gram159_run0Rows.map Grid.ofRows
private theorem box30328_4_gram159_run0_eq : (box30328_4_gram158_left.bind (run row30328Orientation.signs 32 0x85638653538263728532653272a032a063b882b682a386738273a853a253a3726372a072a05172a032a0b310531063b8a8b7a2b5867587656572a372a172a072b271b071a051a1b071b0b3a072a032a031706520712072b5a0b571a5a37231726072b052a051a1b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a02150)) = box30328_4_gram159_run0 := by decide +kernel

private def box30328_4_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram159_run0.bind (run row30328Orientation.signs 32 0x85638653538263728532653272a032a063b882b682a386738273a853a253a3726372a072a05172a032a0b310531063b8a8b7a2b5867587656572a372a172a072b271b071))).map Grid.toRows)
private def box30328_4_gram159_run32 : Option (Grid 12) := box30328_4_gram159_run32Rows.map Grid.ofRows
private theorem box30328_4_gram159_run32_eq : (box30328_4_gram159_run0.bind (run row30328Orientation.signs 32 0x85638653538263728532653272a032a063b882b682a386738273a853a253a3726372a072a05172a032a0b310531063b8a8b7a2b5867587656572a372a172a072b271b071)) = box30328_4_gram159_run32 := by decide +kernel

private def box30328_4_gram159_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram159_run32.bind (run row30328Orientation.signs 2 0x85638653))).map Grid.toRows)
private def box30328_4_gram159_run64 : Option (Grid 12) := box30328_4_gram159_run64Rows.map Grid.ofRows
private theorem box30328_4_gram159_run64_eq : (box30328_4_gram159_run32.bind (run row30328Orientation.signs 2 0x85638653)) = box30328_4_gram159_run64 := by decide +kernel

private theorem box30328_4_gram159_run : box30328_4_gram158_left.bind (run row30328Orientation.signs 66 0x85638653538263728532653272a032a063b882b682a386738273a853a253a3726372a072a05172a032a0b310531063b8a8b7a2b5867587656572a372a172a072b271b071a051a1b071b0b3a072a032a031706520712072b5a0b571a5a37231726072b052a051a1b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a02150) = box30328_4_gram159_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0x85638653538263728532653272a032a063b882b682a386738273a853a253a3726372a072a05172a032a0b310531063b8a8b7a2b5867587656572a372a172a072b271b071a051a1b071b0b3a072a032a031706520712072b5a0b571a5a37231726072b052a051a1b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a02150 box30328_4_gram159_run0_eq (run_from_eq row30328Orientation.signs 32 2 0x85638653538263728532653272a032a063b882b682a386738273a853a253a3726372a072a05172a032a0b310531063b8a8b7a2b5867587656572a372a172a072b271b071 box30328_4_gram159_run32_eq (box30328_4_gram159_run64_eq))

def box30328_4_gram159 : Tree 12 := .close 66 0x85638653538263728532653272a032a063b882b682a386738273a853a253a3726372a072a05172a032a0b310531063b8a8b7a2b5867587656572a372a172a072b271b071a051a1b071b0b3a072a032a031706520712072b5a0b571a5a37231726072b052a051a1b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a02150
private theorem box30328_4_gram159_checked : box30328_4_gram159.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram158_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram159_run (by decide +kernel)

private def box30328_4_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram158_right.bind (run row30328Orientation.signs 32 0x8562853282b6658386538253657272a08670637063b8b3a58673827380738753a253a3726072a051a1b072a063706520b3105310321063b8a2b5a0b5b1a5b0a56072b05286b1a051a1b0b2a072a03170b310a2b5a0b5b1a5b0a561723172b052a051a1b071b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a02150))).map Grid.toRows)
private def box30328_4_gram160_run0 : Option (Grid 12) := box30328_4_gram160_run0Rows.map Grid.ofRows
private theorem box30328_4_gram160_run0_eq : (box30328_4_gram158_right.bind (run row30328Orientation.signs 32 0x8562853282b6658386538253657272a08670637063b8b3a58673827380738753a253a3726072a051a1b072a063706520b3105310321063b8a2b5a0b5b1a5b0a56072b05286b1a051a1b0b2a072a03170b310a2b5a0b5b1a5b0a561723172b052a051a1b071b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a02150)) = box30328_4_gram160_run0 := by decide +kernel

private def box30328_4_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram160_run0.bind (run row30328Orientation.signs 32 0x8562853282b6658386538253657272a08670637063b8b3a58673827380738753a253a3726072a051a1b072a063706520b3105310321063b8a2b5a0b5b1a5b0a56072b05286b1a051a1b0b2a072a0))).map Grid.toRows)
private def box30328_4_gram160_run32 : Option (Grid 12) := box30328_4_gram160_run32Rows.map Grid.ofRows
private theorem box30328_4_gram160_run32_eq : (box30328_4_gram160_run0.bind (run row30328Orientation.signs 32 0x8562853282b6658386538253657272a08670637063b8b3a58673827380738753a253a3726072a051a1b072a063706520b3105310321063b8a2b5a0b5b1a5b0a56072b05286b1a051a1b0b2a072a0)) = box30328_4_gram160_run32 := by decide +kernel

private def box30328_4_gram160_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram160_run32.bind (run row30328Orientation.signs 7 0x8562853282b66583865382536572))).map Grid.toRows)
private def box30328_4_gram160_run64 : Option (Grid 12) := box30328_4_gram160_run64Rows.map Grid.ofRows
private theorem box30328_4_gram160_run64_eq : (box30328_4_gram160_run32.bind (run row30328Orientation.signs 7 0x8562853282b66583865382536572)) = box30328_4_gram160_run64 := by decide +kernel

private theorem box30328_4_gram160_run : box30328_4_gram158_right.bind (run row30328Orientation.signs 71 0x8562853282b6658386538253657272a08670637063b8b3a58673827380738753a253a3726072a051a1b072a063706520b3105310321063b8a2b5a0b5b1a5b0a56072b05286b1a051a1b0b2a072a03170b310a2b5a0b5b1a5b0a561723172b052a051a1b071b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a02150) = box30328_4_gram160_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x8562853282b6658386538253657272a08670637063b8b3a58673827380738753a253a3726072a051a1b072a063706520b3105310321063b8a2b5a0b5b1a5b0a56072b05286b1a051a1b0b2a072a03170b310a2b5a0b5b1a5b0a561723172b052a051a1b071b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a02150 box30328_4_gram160_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x8562853282b6658386538253657272a08670637063b8b3a58673827380738753a253a3726072a051a1b072a063706520b3105310321063b8a2b5a0b5b1a5b0a56072b05286b1a051a1b0b2a072a0 box30328_4_gram160_run32_eq (box30328_4_gram160_run64_eq))

def box30328_4_gram160 : Tree 12 := .close 71 0x8562853282b6658386538253657272a08670637063b8b3a58673827380738753a253a3726072a051a1b072a063706520b3105310321063b8a2b5a0b5b1a5b0a56072b05286b1a051a1b0b2a072a03170b310a2b5a0b5b1a5b0a561723172b052a051a1b071b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a02150
private theorem box30328_4_gram160_checked : box30328_4_gram160.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram158_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram160_run (by decide +kernel)

def box30328_4_gram158 : Tree 12 := .split 56 0xa0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a0a0b5b052b2a0a0b5b052b2a0a0b56372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75 0 5 (169281858596727) box30328_4_gram159 box30328_4_gram160
private theorem box30328_4_gram158_checked : box30328_4_gram158.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram157_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram158_run box30328_4_gram158_left_eq box30328_4_gram158_right_eq box30328_4_gram159_checked box30328_4_gram160_checked

private def box30328_4_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram157_right.bind (run row30328Orientation.signs 6 0x807372a065b7b3a787b5ba75))).map Grid.toRows)
private def box30328_4_gram161_run0 : Option (Grid 12) := box30328_4_gram161_run0Rows.map Grid.ofRows
private theorem box30328_4_gram161_run0_eq : (box30328_4_gram157_right.bind (run row30328Orientation.signs 6 0x807372a065b7b3a787b5ba75)) = box30328_4_gram161_run0 := by decide +kernel

private theorem box30328_4_gram161_run : box30328_4_gram157_right.bind (run row30328Orientation.signs 6 0x807372a065b7b3a787b5ba75) = box30328_4_gram161_run0 :=
  box30328_4_gram161_run0_eq

private def box30328_4_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram161_run0 0 0 0 5 (169281858596727) false).map Grid.toRows)
private def box30328_4_gram161_left : Option (Grid 12) := box30328_4_gram161_leftRows.map Grid.ofRows
private theorem box30328_4_gram161_left_eq : splitChild? row30328Orientation.signs box30328_4_gram161_run0 0 0 0 5 (169281858596727) false = box30328_4_gram161_left := by decide +kernel

private def box30328_4_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram161_run0 0 0 0 5 (169281858596727) true).map Grid.toRows)
private def box30328_4_gram161_right : Option (Grid 12) := box30328_4_gram161_rightRows.map Grid.ofRows
private theorem box30328_4_gram161_right_eq : splitChild? row30328Orientation.signs box30328_4_gram161_run0 0 0 0 5 (169281858596727) true = box30328_4_gram161_right := by decide +kernel

private def box30328_4_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram161_left.bind (run row30328Orientation.signs 32 0x852082b680b6807386538253657253726072b05282a06370327082305310721063b8a8b7a0b7a2b572b571a58675b2758765b3a26572a372a17231726072b052b271b071327065207120721072b571a56372a1726052b271327065207120721072b571a5b0a5a1526052b2512150))).map Grid.toRows)
private def box30328_4_gram162_run0 : Option (Grid 12) := box30328_4_gram162_run0Rows.map Grid.ofRows
private theorem box30328_4_gram162_run0_eq : (box30328_4_gram161_left.bind (run row30328Orientation.signs 32 0x852082b680b6807386538253657253726072b05282a06370327082305310721063b8a8b7a0b7a2b572b571a58675b2758765b3a26572a372a17231726072b052b271b071327065207120721072b571a56372a1726052b271327065207120721072b571a5b0a5a1526052b2512150)) = box30328_4_gram162_run0 := by decide +kernel

private def box30328_4_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram162_run0.bind (run row30328Orientation.signs 23 0x852082b680b6807386538253657253726072b05282a06370327082305310721063b8a8b7a0b7a2b572b571a58675))).map Grid.toRows)
private def box30328_4_gram162_run32 : Option (Grid 12) := box30328_4_gram162_run32Rows.map Grid.ofRows
private theorem box30328_4_gram162_run32_eq : (box30328_4_gram162_run0.bind (run row30328Orientation.signs 23 0x852082b680b6807386538253657253726072b05282a06370327082305310721063b8a8b7a0b7a2b572b571a58675)) = box30328_4_gram162_run32 := by decide +kernel

private theorem box30328_4_gram162_run : box30328_4_gram161_left.bind (run row30328Orientation.signs 55 0x852082b680b6807386538253657253726072b05282a06370327082305310721063b8a8b7a0b7a2b572b571a58675b2758765b3a26572a372a17231726072b052b271b071327065207120721072b571a56372a1726052b271327065207120721072b571a5b0a5a1526052b2512150) = box30328_4_gram162_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x852082b680b6807386538253657253726072b05282a06370327082305310721063b8a8b7a0b7a2b572b571a58675b2758765b3a26572a372a17231726072b052b271b071327065207120721072b571a56372a1726052b271327065207120721072b571a5b0a5a1526052b2512150 box30328_4_gram162_run0_eq (box30328_4_gram162_run32_eq)

def box30328_4_gram162 : Tree 12 := .close 55 0x852082b680b6807386538253657253726072b05282a06370327082305310721063b8a8b7a0b7a2b572b571a58675b2758765b3a26572a372a17231726072b052b271b071327065207120721072b571a56372a1726052b271327065207120721072b571a5b0a5a1526052b2512150
private theorem box30328_4_gram162_checked : box30328_4_gram162.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram161_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram162_run (by decide +kernel)

private def box30328_4_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram161_right.bind (run row30328Orientation.signs 32 0x7653538285728732653272a0825082305310321063b882b680b6a2b5807386536572a0726072b052b271b071a05131707130b3105310721063b8b376b1a571a58675a17587656572a1723172637032707130721063b8b37672b571a58675a17231726072b052b271637071306520721072b571a5a17231726072b27132707130721072b571a56372a1723172b27132707120721072b571a5a152b2512150))).map Grid.toRows)
private def box30328_4_gram163_run0 : Option (Grid 12) := box30328_4_gram163_run0Rows.map Grid.ofRows
private theorem box30328_4_gram163_run0_eq : (box30328_4_gram161_right.bind (run row30328Orientation.signs 32 0x7653538285728732653272a0825082305310321063b882b680b6a2b5807386536572a0726072b052b271b071a05131707130b3105310721063b8b376b1a571a58675a17587656572a1723172637032707130721063b8b37672b571a58675a17231726072b052b271637071306520721072b571a5a17231726072b27132707130721072b571a56372a1723172b27132707120721072b571a5a152b2512150)) = box30328_4_gram163_run0 := by decide +kernel

private def box30328_4_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram163_run0.bind (run row30328Orientation.signs 32 0x7653538285728732653272a0825082305310321063b882b680b6a2b5807386536572a0726072b052b271b071a05131707130b3105310721063b8b376b1a571a58675a17587656572a1723172637032707130721063b8b37672b571a58675))).map Grid.toRows)
private def box30328_4_gram163_run32 : Option (Grid 12) := box30328_4_gram163_run32Rows.map Grid.ofRows
private theorem box30328_4_gram163_run32_eq : (box30328_4_gram163_run0.bind (run row30328Orientation.signs 32 0x7653538285728732653272a0825082305310321063b882b680b6a2b5807386536572a0726072b052b271b071a05131707130b3105310721063b8b376b1a571a58675a17587656572a1723172637032707130721063b8b37672b571a58675)) = box30328_4_gram163_run32 := by decide +kernel

private def box30328_4_gram163_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram163_run32.bind (run row30328Orientation.signs 15 0x7653538285728732653272a0825082305310321063b882b680b6a2b58073))).map Grid.toRows)
private def box30328_4_gram163_run64 : Option (Grid 12) := box30328_4_gram163_run64Rows.map Grid.ofRows
private theorem box30328_4_gram163_run64_eq : (box30328_4_gram163_run32.bind (run row30328Orientation.signs 15 0x7653538285728732653272a0825082305310321063b882b680b6a2b58073)) = box30328_4_gram163_run64 := by decide +kernel

private theorem box30328_4_gram163_run : box30328_4_gram161_right.bind (run row30328Orientation.signs 79 0x7653538285728732653272a0825082305310321063b882b680b6a2b5807386536572a0726072b052b271b071a05131707130b3105310721063b8b376b1a571a58675a17587656572a1723172637032707130721063b8b37672b571a58675a17231726072b052b271637071306520721072b571a5a17231726072b27132707130721072b571a56372a1723172b27132707120721072b571a5a152b2512150) = box30328_4_gram163_run64 :=
  run_from_eq row30328Orientation.signs 32 47 0x7653538285728732653272a0825082305310321063b882b680b6a2b5807386536572a0726072b052b271b071a05131707130b3105310721063b8b376b1a571a58675a17587656572a1723172637032707130721063b8b37672b571a58675a17231726072b052b271637071306520721072b571a5a17231726072b27132707130721072b571a56372a1723172b27132707120721072b571a5a152b2512150 box30328_4_gram163_run0_eq (run_from_eq row30328Orientation.signs 32 15 0x7653538285728732653272a0825082305310321063b882b680b6a2b5807386536572a0726072b052b271b071a05131707130b3105310721063b8b376b1a571a58675a17587656572a1723172637032707130721063b8b37672b571a58675 box30328_4_gram163_run32_eq (box30328_4_gram163_run64_eq))

def box30328_4_gram163 : Tree 12 := .close 79 0x7653538285728732653272a0825082305310321063b882b680b6a2b5807386536572a0726072b052b271b071a05131707130b3105310721063b8b376b1a571a58675a17587656572a1723172637032707130721063b8b37672b571a58675a17231726072b052b271637071306520721072b571a5a17231726072b27132707130721072b571a56372a1723172b27132707120721072b571a5a152b2512150
private theorem box30328_4_gram163_checked : box30328_4_gram163.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram161_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram163_run (by decide +kernel)

def box30328_4_gram161 : Tree 12 := .split 6 0x807372a065b7b3a787b5ba75 0 5 (169281858596727) box30328_4_gram162 box30328_4_gram163
private theorem box30328_4_gram161_checked : box30328_4_gram161.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram157_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram161_run box30328_4_gram161_left_eq box30328_4_gram161_right_eq box30328_4_gram162_checked box30328_4_gram163_checked

def box30328_4_gram157 : Tree 12 := .split 1 0xa073 5 7 (-136189205807270) box30328_4_gram158 box30328_4_gram161
private theorem box30328_4_gram157_checked : box30328_4_gram157.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram153_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram157_run box30328_4_gram157_left_eq box30328_4_gram157_right_eq box30328_4_gram158_checked box30328_4_gram161_checked

def box30328_4_gram153 : Tree 12 := .split 3 0x6120b2512150 0 7 (86612758542120) box30328_4_gram154 box30328_4_gram157
theorem box30328_4_gram153_checked : box30328_4_gram153.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram152_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram153_run box30328_4_gram153_left_eq box30328_4_gram153_right_eq box30328_4_gram154_checked box30328_4_gram157_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
