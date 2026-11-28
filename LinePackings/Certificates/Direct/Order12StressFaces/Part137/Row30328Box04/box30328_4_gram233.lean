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
private def box30328_4_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram193_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_4_gram233_run0 : Option (Grid 12) := box30328_4_gram233_run0Rows.map Grid.ofRows
private theorem box30328_4_gram233_run0_eq : (box30328_4_gram193_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_4_gram233_run0 := by decide +kernel

private theorem box30328_4_gram233_run : box30328_4_gram193_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_4_gram233_run0 :=
  box30328_4_gram233_run0_eq

private def box30328_4_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram233_run0 0 0 0 7 (157471987160355) false).map Grid.toRows)
private def box30328_4_gram233_left : Option (Grid 12) := box30328_4_gram233_leftRows.map Grid.ofRows
private theorem box30328_4_gram233_left_eq : splitChild? row30328Orientation.signs box30328_4_gram233_run0 0 0 0 7 (157471987160355) false = box30328_4_gram233_left := by decide +kernel

private def box30328_4_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram233_run0 0 0 0 7 (157471987160355) true).map Grid.toRows)
private def box30328_4_gram233_right : Option (Grid 12) := box30328_4_gram233_rightRows.map Grid.ofRows
private theorem box30328_4_gram233_right_eq : splitChild? row30328Orientation.signs box30328_4_gram233_run0 0 0 0 7 (157471987160355) true = box30328_4_gram233_right := by decide +kernel

private theorem box30328_4_gram234_run : box30328_4_gram233_left.bind (run row30328Orientation.signs 0 0x0) = box30328_4_gram233_left :=
  run_from_zero row30328Orientation.signs 0 box30328_4_gram233_left

private def box30328_4_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram233_left 0 0 5 7 (-159029961506795) false).map Grid.toRows)
private def box30328_4_gram234_left : Option (Grid 12) := box30328_4_gram234_leftRows.map Grid.ofRows
private theorem box30328_4_gram234_left_eq : splitChild? row30328Orientation.signs box30328_4_gram233_left 0 0 5 7 (-159029961506795) false = box30328_4_gram234_left := by decide +kernel

private def box30328_4_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram233_left 0 0 5 7 (-159029961506795) true).map Grid.toRows)
private def box30328_4_gram234_right : Option (Grid 12) := box30328_4_gram234_rightRows.map Grid.ofRows
private theorem box30328_4_gram234_right_eq : splitChild? row30328Orientation.signs box30328_4_gram233_left 0 0 5 7 (-159029961506795) true = box30328_4_gram234_right := by decide +kernel

private def box30328_4_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram234_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_4_gram235_run0 : Option (Grid 12) := box30328_4_gram235_run0Rows.map Grid.ofRows
private theorem box30328_4_gram235_run0_eq : (box30328_4_gram234_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_4_gram235_run0 := by decide +kernel

private theorem box30328_4_gram235_run : box30328_4_gram234_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_4_gram235_run0 :=
  box30328_4_gram235_run0_eq

def box30328_4_gram235 : Tree 12 := .close 1 0x7150
private theorem box30328_4_gram235_checked : box30328_4_gram235.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram234_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram235_run (by decide +kernel)

private def box30328_4_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram234_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_4_gram236_run0 : Option (Grid 12) := box30328_4_gram236_run0Rows.map Grid.ofRows
private theorem box30328_4_gram236_run0_eq : (box30328_4_gram234_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_4_gram236_run0 := by decide +kernel

private theorem box30328_4_gram236_run : box30328_4_gram234_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_4_gram236_run0 :=
  box30328_4_gram236_run0_eq

private def box30328_4_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram236_run0 0 0 0 5 (181091730033100) false).map Grid.toRows)
private def box30328_4_gram236_left : Option (Grid 12) := box30328_4_gram236_leftRows.map Grid.ofRows
private theorem box30328_4_gram236_left_eq : splitChild? row30328Orientation.signs box30328_4_gram236_run0 0 0 0 5 (181091730033100) false = box30328_4_gram236_left := by decide +kernel

private def box30328_4_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram236_run0 0 0 0 5 (181091730033100) true).map Grid.toRows)
private def box30328_4_gram236_right : Option (Grid 12) := box30328_4_gram236_rightRows.map Grid.ofRows
private theorem box30328_4_gram236_right_eq : splitChild? row30328Orientation.signs box30328_4_gram236_run0 0 0 0 5 (181091730033100) true = box30328_4_gram236_right := by decide +kernel

private def box30328_4_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram236_left.bind (run row30328Orientation.signs 4 0xa152b052b2512150))).map Grid.toRows)
private def box30328_4_gram237_run0 : Option (Grid 12) := box30328_4_gram237_run0Rows.map Grid.ofRows
private theorem box30328_4_gram237_run0_eq : (box30328_4_gram236_left.bind (run row30328Orientation.signs 4 0xa152b052b2512150)) = box30328_4_gram237_run0 := by decide +kernel

private theorem box30328_4_gram237_run : box30328_4_gram236_left.bind (run row30328Orientation.signs 4 0xa152b052b2512150) = box30328_4_gram237_run0 :=
  box30328_4_gram237_run0_eq

private def box30328_4_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram237_run0 0 0 0 7 (133852244287610) false).map Grid.toRows)
private def box30328_4_gram237_left : Option (Grid 12) := box30328_4_gram237_leftRows.map Grid.ofRows
private theorem box30328_4_gram237_left_eq : splitChild? row30328Orientation.signs box30328_4_gram237_run0 0 0 0 7 (133852244287610) false = box30328_4_gram237_left := by decide +kernel

private def box30328_4_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram237_run0 0 0 0 7 (133852244287610) true).map Grid.toRows)
private def box30328_4_gram237_right : Option (Grid 12) := box30328_4_gram237_rightRows.map Grid.ofRows
private theorem box30328_4_gram237_right_eq : splitChild? row30328Orientation.signs box30328_4_gram237_run0 0 0 0 7 (133852244287610) true = box30328_4_gram237_right := by decide +kernel

private def box30328_4_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram237_left.bind (run row30328Orientation.signs 5 0x71303120a372327072a0))).map Grid.toRows)
private def box30328_4_gram238_run0 : Option (Grid 12) := box30328_4_gram238_run0Rows.map Grid.ofRows
private theorem box30328_4_gram238_run0_eq : (box30328_4_gram237_left.bind (run row30328Orientation.signs 5 0x71303120a372327072a0)) = box30328_4_gram238_run0 := by decide +kernel

private theorem box30328_4_gram238_run : box30328_4_gram237_left.bind (run row30328Orientation.signs 5 0x71303120a372327072a0) = box30328_4_gram238_run0 :=
  box30328_4_gram238_run0_eq

private def box30328_4_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram238_run0 0 0 5 7 (-136189205807270) false).map Grid.toRows)
private def box30328_4_gram238_left : Option (Grid 12) := box30328_4_gram238_leftRows.map Grid.ofRows
private theorem box30328_4_gram238_left_eq : splitChild? row30328Orientation.signs box30328_4_gram238_run0 0 0 5 7 (-136189205807270) false = box30328_4_gram238_left := by decide +kernel

private def box30328_4_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram238_run0 0 0 5 7 (-136189205807270) true).map Grid.toRows)
private def box30328_4_gram238_right : Option (Grid 12) := box30328_4_gram238_rightRows.map Grid.ofRows
private theorem box30328_4_gram238_right_eq : splitChild? row30328Orientation.signs box30328_4_gram238_run0 0 0 5 7 (-136189205807270) true = box30328_4_gram238_right := by decide +kernel

private def box30328_4_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram238_left.bind (run row30328Orientation.signs 32 0x63b8a372a2b5a0b5b3a2a372b052b2a072a032a086708230a8b7a2b5a0b580738753a372b2a032a05310317031726072b052b2a072a07130a2b5a0b571a5a3723172b052a1b0b2a072a032a072b5a0b571a5a372b052b2a072a032a0b0a7a0b5b0a5ba75))).map Grid.toRows)
private def box30328_4_gram239_run0 : Option (Grid 12) := box30328_4_gram239_run0Rows.map Grid.ofRows
private theorem box30328_4_gram239_run0_eq : (box30328_4_gram238_left.bind (run row30328Orientation.signs 32 0x63b8a372a2b5a0b5b3a2a372b052b2a072a032a086708230a8b7a2b5a0b580738753a372b2a032a05310317031726072b052b2a072a07130a2b5a0b571a5a3723172b052a1b0b2a072a032a072b5a0b571a5a372b052b2a072a032a0b0a7a0b5b0a5ba75)) = box30328_4_gram239_run0 := by decide +kernel

private def box30328_4_gram239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram239_run0.bind (run row30328Orientation.signs 18 0x63b8a372a2b5a0b5b3a2a372b052b2a072a032a086708230a8b7a2b5a0b580738753a372))).map Grid.toRows)
private def box30328_4_gram239_run32 : Option (Grid 12) := box30328_4_gram239_run32Rows.map Grid.ofRows
private theorem box30328_4_gram239_run32_eq : (box30328_4_gram239_run0.bind (run row30328Orientation.signs 18 0x63b8a372a2b5a0b5b3a2a372b052b2a072a032a086708230a8b7a2b5a0b580738753a372)) = box30328_4_gram239_run32 := by decide +kernel

private theorem box30328_4_gram239_run : box30328_4_gram238_left.bind (run row30328Orientation.signs 50 0x63b8a372a2b5a0b5b3a2a372b052b2a072a032a086708230a8b7a2b5a0b580738753a372b2a032a05310317031726072b052b2a072a07130a2b5a0b571a5a3723172b052a1b0b2a072a032a072b5a0b571a5a372b052b2a072a032a0b0a7a0b5b0a5ba75) = box30328_4_gram239_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x63b8a372a2b5a0b5b3a2a372b052b2a072a032a086708230a8b7a2b5a0b580738753a372b2a032a05310317031726072b052b2a072a07130a2b5a0b571a5a3723172b052a1b0b2a072a032a072b5a0b571a5a372b052b2a072a032a0b0a7a0b5b0a5ba75 box30328_4_gram239_run0_eq (box30328_4_gram239_run32_eq)

private def box30328_4_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram239_run32 0 0 0 5 (169281858596727) false).map Grid.toRows)
private def box30328_4_gram239_left : Option (Grid 12) := box30328_4_gram239_leftRows.map Grid.ofRows
private theorem box30328_4_gram239_left_eq : splitChild? row30328Orientation.signs box30328_4_gram239_run32 0 0 0 5 (169281858596727) false = box30328_4_gram239_left := by decide +kernel

private def box30328_4_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram239_run32 0 0 0 5 (169281858596727) true).map Grid.toRows)
private def box30328_4_gram239_right : Option (Grid 12) := box30328_4_gram239_rightRows.map Grid.ofRows
private theorem box30328_4_gram239_right_eq : splitChild? row30328Orientation.signs box30328_4_gram239_run32 0 0 0 5 (169281858596727) true = box30328_4_gram239_right := by decide +kernel

private def box30328_4_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram239_left.bind (run row30328Orientation.signs 32 0x6320327672b56385b265658360737263865353826372653232a063b882b6a2b5a372637286a0b3a0b2a072a032a0a2b5a0b5a8538253a672a3726072b052b2a072a032a0a0b580738753b05265205310))).map Grid.toRows)
private def box30328_4_gram240_run0 : Option (Grid 12) := box30328_4_gram240_run0Rows.map Grid.ofRows
private theorem box30328_4_gram240_run0_eq : (box30328_4_gram239_left.bind (run row30328Orientation.signs 32 0x6320327672b56385b265658360737263865353826372653232a063b882b6a2b5a372637286a0b3a0b2a072a032a0a2b5a0b5a8538253a672a3726072b052b2a072a032a0a0b580738753b05265205310)) = box30328_4_gram240_run0 := by decide +kernel

private def box30328_4_gram240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram240_run0.bind (run row30328Orientation.signs 8 0x6320327672b56385b265658360737263))).map Grid.toRows)
private def box30328_4_gram240_run32 : Option (Grid 12) := box30328_4_gram240_run32Rows.map Grid.ofRows
private theorem box30328_4_gram240_run32_eq : (box30328_4_gram240_run0.bind (run row30328Orientation.signs 8 0x6320327672b56385b265658360737263)) = box30328_4_gram240_run32 := by decide +kernel

private theorem box30328_4_gram240_run : box30328_4_gram239_left.bind (run row30328Orientation.signs 40 0x6320327672b56385b265658360737263865353826372653232a063b882b6a2b5a372637286a0b3a0b2a072a032a0a2b5a0b5a8538253a672a3726072b052b2a072a032a0a0b580738753b05265205310) = box30328_4_gram240_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x6320327672b56385b265658360737263865353826372653232a063b882b6a2b5a372637286a0b3a0b2a072a032a0a2b5a0b5a8538253a672a3726072b052b2a072a032a0a0b580738753b05265205310 box30328_4_gram240_run0_eq (box30328_4_gram240_run32_eq)

def box30328_4_gram240 : Tree 12 := .close 40 0x6320327672b56385b265658360737263865353826372653232a063b882b6a2b5a372637286a0b3a0b2a072a032a0a2b5a0b5a8538253a672a3726072b052b2a072a032a0a0b580738753b05265205310
private theorem box30328_4_gram240_checked : box30328_4_gram240.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram239_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram240_run (by decide +kernel)

private def box30328_4_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram239_right.bind (run row30328Orientation.signs 27 0x60b880b68673807363728762b05286a0b2a032a063b882b6a0b5b0a586738073a85387538253b3a2a672a3726372607232a072505310))).map Grid.toRows)
private def box30328_4_gram241_run0 : Option (Grid 12) := box30328_4_gram241_run0Rows.map Grid.ofRows
private theorem box30328_4_gram241_run0_eq : (box30328_4_gram239_right.bind (run row30328Orientation.signs 27 0x60b880b68673807363728762b05286a0b2a032a063b882b6a0b5b0a586738073a85387538253b3a2a672a3726372607232a072505310)) = box30328_4_gram241_run0 := by decide +kernel

private theorem box30328_4_gram241_run : box30328_4_gram239_right.bind (run row30328Orientation.signs 27 0x60b880b68673807363728762b05286a0b2a032a063b882b6a0b5b0a586738073a85387538253b3a2a672a3726372607232a072505310) = box30328_4_gram241_run0 :=
  box30328_4_gram241_run0_eq

def box30328_4_gram241 : Tree 12 := .close 27 0x60b880b68673807363728762b05286a0b2a032a063b882b6a0b5b0a586738073a85387538253b3a2a672a3726372607232a072505310
private theorem box30328_4_gram241_checked : box30328_4_gram241.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram239_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram241_run (by decide +kernel)

def box30328_4_gram239 : Tree 12 := .split 50 0x63b8a372a2b5a0b5b3a2a372b052b2a072a032a086708230a8b7a2b5a0b580738753a372b2a032a05310317031726072b052b2a072a07130a2b5a0b571a5a3723172b052a1b0b2a072a032a072b5a0b571a5a372b052b2a072a032a0b0a7a0b5b0a5ba75 0 5 (169281858596727) box30328_4_gram240 box30328_4_gram241
private theorem box30328_4_gram239_checked : box30328_4_gram239.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram238_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram239_run box30328_4_gram239_left_eq box30328_4_gram239_right_eq box30328_4_gram240_checked box30328_4_gram241_checked

private def box30328_4_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram238_right.bind (run row30328Orientation.signs 32 0x856386535382637276328532653272a032a063b8a3b753b782b6a2b5867382536372b271a05172a032a0b310531063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5b0a5a175b3a2a372a1723172b052b27172a032a08670713072b5a0b571a5a372a1723172b0526052b2a072a032a07130a0b571a5a372a1723172b052b2a072a032a07130a0b571a5b0a5807331a2a372a172b052b2a072a032a065b765a7b3a7b2a787b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_4_gram242_run0 : Option (Grid 12) := box30328_4_gram242_run0Rows.map Grid.ofRows
private theorem box30328_4_gram242_run0_eq : (box30328_4_gram238_right.bind (run row30328Orientation.signs 32 0x856386535382637276328532653272a032a063b8a3b753b782b6a2b5867382536372b271a05172a032a0b310531063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5b0a5a175b3a2a372a1723172b052b27172a032a08670713072b5a0b571a5a372a1723172b0526052b2a072a032a07130a0b571a5a372a1723172b052b2a072a032a07130a0b571a5b0a5807331a2a372a172b052b2a072a032a065b765a7b3a7b2a787b5a0b571a5b0a5ba75)) = box30328_4_gram242_run0 := by decide +kernel

private def box30328_4_gram242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram242_run0.bind (run row30328Orientation.signs 32 0x856386535382637276328532653272a032a063b8a3b753b782b6a2b5867382536372b271a05172a032a0b310531063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5b0a5a175b3a2a372a1723172b052b27172a032a08670713072b5a0b571a5a372a1723172b0526052b2a072a0))).map Grid.toRows)
private def box30328_4_gram242_run32 : Option (Grid 12) := box30328_4_gram242_run32Rows.map Grid.ofRows
private theorem box30328_4_gram242_run32_eq : (box30328_4_gram242_run0.bind (run row30328Orientation.signs 32 0x856386535382637276328532653272a032a063b8a3b753b782b6a2b5867382536372b271a05172a032a0b310531063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5b0a5a175b3a2a372a1723172b052b27172a032a08670713072b5a0b571a5a372a1723172b0526052b2a072a0)) = box30328_4_gram242_run32 := by decide +kernel

private def box30328_4_gram242_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram242_run32.bind (run row30328Orientation.signs 32 0x856386535382637276328532653272a032a063b8a3b753b782b6a2b5867382536372b271a05172a032a0b310531063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a0))).map Grid.toRows)
private def box30328_4_gram242_run64 : Option (Grid 12) := box30328_4_gram242_run64Rows.map Grid.ofRows
private theorem box30328_4_gram242_run64_eq : (box30328_4_gram242_run32.bind (run row30328Orientation.signs 32 0x856386535382637276328532653272a032a063b8a3b753b782b6a2b5867382536372b271a05172a032a0b310531063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a0)) = box30328_4_gram242_run64 := by decide +kernel

private def box30328_4_gram242_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram242_run64.bind (run row30328Orientation.signs 5 0x85638653538263727632))).map Grid.toRows)
private def box30328_4_gram242_run96 : Option (Grid 12) := box30328_4_gram242_run96Rows.map Grid.ofRows
private theorem box30328_4_gram242_run96_eq : (box30328_4_gram242_run64.bind (run row30328Orientation.signs 5 0x85638653538263727632)) = box30328_4_gram242_run96 := by decide +kernel

private theorem box30328_4_gram242_run : box30328_4_gram238_right.bind (run row30328Orientation.signs 101 0x856386535382637276328532653272a032a063b8a3b753b782b6a2b5867382536372b271a05172a032a0b310531063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5b0a5a175b3a2a372a1723172b052b27172a032a08670713072b5a0b571a5a372a1723172b0526052b2a072a032a07130a0b571a5a372a1723172b052b2a072a032a07130a0b571a5b0a5807331a2a372a172b052b2a072a032a065b765a7b3a7b2a787b5a0b571a5b0a5ba75) = box30328_4_gram242_run96 :=
  run_from_eq row30328Orientation.signs 32 69 0x856386535382637276328532653272a032a063b8a3b753b782b6a2b5867382536372b271a05172a032a0b310531063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5b0a5a175b3a2a372a1723172b052b27172a032a08670713072b5a0b571a5a372a1723172b0526052b2a072a032a07130a0b571a5a372a1723172b052b2a072a032a07130a0b571a5b0a5807331a2a372a172b052b2a072a032a065b765a7b3a7b2a787b5a0b571a5b0a5ba75 box30328_4_gram242_run0_eq (run_from_eq row30328Orientation.signs 32 37 0x856386535382637276328532653272a032a063b8a3b753b782b6a2b5867382536372b271a05172a032a0b310531063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5b0a5a175b3a2a372a1723172b052b27172a032a08670713072b5a0b571a5a372a1723172b0526052b2a072a0 box30328_4_gram242_run32_eq (run_from_eq row30328Orientation.signs 32 5 0x856386535382637276328532653272a032a063b8a3b753b782b6a2b5867382536372b271a05172a032a0b310531063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a0 box30328_4_gram242_run64_eq (box30328_4_gram242_run96_eq)))

def box30328_4_gram242 : Tree 12 := .close 101 0x856386535382637276328532653272a032a063b8a3b753b782b6a2b5867382536372b271a05172a032a0b310531063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5b0a5a175b3a2a372a1723172b052b27172a032a08670713072b5a0b571a5a372a1723172b0526052b2a072a032a07130a0b571a5a372a1723172b052b2a072a032a07130a0b571a5b0a5807331a2a372a172b052b2a072a032a065b765a7b3a7b2a787b5a0b571a5b0a5ba75
private theorem box30328_4_gram242_checked : box30328_4_gram242.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram238_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram242_run (by decide +kernel)

def box30328_4_gram238 : Tree 12 := .split 5 0x71303120a372327072a0 5 7 (-136189205807270) box30328_4_gram239 box30328_4_gram242
private theorem box30328_4_gram238_checked : box30328_4_gram238.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram237_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram238_run box30328_4_gram238_left_eq box30328_4_gram238_right_eq box30328_4_gram239_checked box30328_4_gram242_checked

private def box30328_4_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram237_right.bind (run row30328Orientation.signs 32 0x70636372605263b86583b35286a065a053a032a0a83063b8a853a672a3726372b35280526052b271a05186a065a053a072a032a082b6a873a8538253a6726572a372a1726052b271a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a072a032a0823071a56572a372a1726052a05172a032a071306520531071a56572a372a17231726052a05172a032a0713071a5a1723172a05172a032a07130652071a5a372a17231726052a05172a032a0713071a531a26572a372a172a07272a032a07130712031a2a372a07272a032a0a370a120a0b5b0a5b075a07380737230))).map Grid.toRows)
private def box30328_4_gram243_run0 : Option (Grid 12) := box30328_4_gram243_run0Rows.map Grid.ofRows
private theorem box30328_4_gram243_run0_eq : (box30328_4_gram237_right.bind (run row30328Orientation.signs 32 0x70636372605263b86583b35286a065a053a032a0a83063b8a853a672a3726372b35280526052b271a05186a065a053a072a032a082b6a873a8538253a6726572a372a1726052b271a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a072a032a0823071a56572a372a1726052a05172a032a071306520531071a56572a372a17231726052a05172a032a0713071a5a1723172a05172a032a07130652071a5a372a17231726052a05172a032a0713071a531a26572a372a172a07272a032a07130712031a2a372a07272a032a0a370a120a0b5b0a5b075a07380737230)) = box30328_4_gram243_run0 := by decide +kernel

private def box30328_4_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram243_run0.bind (run row30328Orientation.signs 32 0x70636372605263b86583b35286a065a053a032a0a83063b8a853a672a3726372b35280526052b271a05186a065a053a072a032a082b6a873a8538253a6726572a372a1726052b271a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a072a032a0823071a56572a372a1726052a05172a032a071306520531071a56572a372a17231726052a05172a032a0713071a5a1723172a05172a032a071306520))).map Grid.toRows)
private def box30328_4_gram243_run32 : Option (Grid 12) := box30328_4_gram243_run32Rows.map Grid.ofRows
private theorem box30328_4_gram243_run32_eq : (box30328_4_gram243_run0.bind (run row30328Orientation.signs 32 0x70636372605263b86583b35286a065a053a032a0a83063b8a853a672a3726372b35280526052b271a05186a065a053a072a032a082b6a873a8538253a6726572a372a1726052b271a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a072a032a0823071a56572a372a1726052a05172a032a071306520531071a56572a372a17231726052a05172a032a0713071a5a1723172a05172a032a071306520)) = box30328_4_gram243_run32 := by decide +kernel

private def box30328_4_gram243_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram243_run32.bind (run row30328Orientation.signs 32 0x70636372605263b86583b35286a065a053a032a0a83063b8a853a672a3726372b35280526052b271a05186a065a053a072a032a082b6a873a8538253a6726572a372a1726052b271a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a0))).map Grid.toRows)
private def box30328_4_gram243_run64 : Option (Grid 12) := box30328_4_gram243_run64Rows.map Grid.ofRows
private theorem box30328_4_gram243_run64_eq : (box30328_4_gram243_run32.bind (run row30328Orientation.signs 32 0x70636372605263b86583b35286a065a053a032a0a83063b8a853a672a3726372b35280526052b271a05186a065a053a072a032a082b6a873a8538253a6726572a372a1726052b271a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a0)) = box30328_4_gram243_run64 := by decide +kernel

private def box30328_4_gram243_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram243_run64.bind (run row30328Orientation.signs 21 0x70636372605263b86583b35286a065a053a032a0a83063b8a853a672a3726372b35280526052b271a051))).map Grid.toRows)
private def box30328_4_gram243_run96 : Option (Grid 12) := box30328_4_gram243_run96Rows.map Grid.ofRows
private theorem box30328_4_gram243_run96_eq : (box30328_4_gram243_run64.bind (run row30328Orientation.signs 21 0x70636372605263b86583b35286a065a053a032a0a83063b8a853a672a3726372b35280526052b271a051)) = box30328_4_gram243_run96 := by decide +kernel

private theorem box30328_4_gram243_run : box30328_4_gram237_right.bind (run row30328Orientation.signs 117 0x70636372605263b86583b35286a065a053a032a0a83063b8a853a672a3726372b35280526052b271a05186a065a053a072a032a082b6a873a8538253a6726572a372a1726052b271a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a072a032a0823071a56572a372a1726052a05172a032a071306520531071a56572a372a17231726052a05172a032a0713071a5a1723172a05172a032a07130652071a5a372a17231726052a05172a032a0713071a531a26572a372a172a07272a032a07130712031a2a372a07272a032a0a370a120a0b5b0a5b075a07380737230) = box30328_4_gram243_run96 :=
  run_from_eq row30328Orientation.signs 32 85 0x70636372605263b86583b35286a065a053a032a0a83063b8a853a672a3726372b35280526052b271a05186a065a053a072a032a082b6a873a8538253a6726572a372a1726052b271a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a072a032a0823071a56572a372a1726052a05172a032a071306520531071a56572a372a17231726052a05172a032a0713071a5a1723172a05172a032a07130652071a5a372a17231726052a05172a032a0713071a531a26572a372a172a07272a032a07130712031a2a372a07272a032a0a370a120a0b5b0a5b075a07380737230 box30328_4_gram243_run0_eq (run_from_eq row30328Orientation.signs 32 53 0x70636372605263b86583b35286a065a053a032a0a83063b8a853a672a3726372b35280526052b271a05186a065a053a072a032a082b6a873a8538253a6726572a372a1726052b271a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a072a032a0823071a56572a372a1726052a05172a032a071306520531071a56572a372a17231726052a05172a032a0713071a5a1723172a05172a032a071306520 box30328_4_gram243_run32_eq (run_from_eq row30328Orientation.signs 32 21 0x70636372605263b86583b35286a065a053a032a0a83063b8a853a672a3726372b35280526052b271a05186a065a053a072a032a082b6a873a8538253a6726572a372a1726052b271a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a0 box30328_4_gram243_run64_eq (box30328_4_gram243_run96_eq)))

def box30328_4_gram243 : Tree 12 := .close 117 0x70636372605263b86583b35286a065a053a032a0a83063b8a853a672a3726372b35280526052b271a05186a065a053a072a032a082b6a873a8538253a6726572a372a1726052b271a05186a065a053a072a032a071a5a873a853a6726572a372a1726052a05165a053a072a032a0823071a56572a372a1726052a05172a032a071306520531071a56572a372a17231726052a05172a032a0713071a5a1723172a05172a032a07130652071a5a372a17231726052a05172a032a0713071a531a26572a372a172a07272a032a07130712031a2a372a07272a032a0a370a120a0b5b0a5b075a07380737230
private theorem box30328_4_gram243_checked : box30328_4_gram243.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram237_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram243_run (by decide +kernel)

def box30328_4_gram237 : Tree 12 := .split 4 0xa152b052b2512150 0 7 (133852244287610) box30328_4_gram238 box30328_4_gram243
private theorem box30328_4_gram237_checked : box30328_4_gram237.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram236_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram237_run box30328_4_gram237_left_eq box30328_4_gram237_right_eq box30328_4_gram238_checked box30328_4_gram243_checked

private def box30328_4_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram236_right.bind (run row30328Orientation.signs 4 0x71a5a152a0522150))).map Grid.toRows)
private def box30328_4_gram244_run0 : Option (Grid 12) := box30328_4_gram244_run0Rows.map Grid.ofRows
private theorem box30328_4_gram244_run0_eq : (box30328_4_gram236_right.bind (run row30328Orientation.signs 4 0x71a5a152a0522150)) = box30328_4_gram244_run0 := by decide +kernel

private theorem box30328_4_gram244_run : box30328_4_gram236_right.bind (run row30328Orientation.signs 4 0x71a5a152a0522150) = box30328_4_gram244_run0 :=
  box30328_4_gram244_run0_eq

private def box30328_4_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram244_run0 0 0 0 7 (133852244287610) false).map Grid.toRows)
private def box30328_4_gram244_left : Option (Grid 12) := box30328_4_gram244_leftRows.map Grid.ofRows
private theorem box30328_4_gram244_left_eq : splitChild? row30328Orientation.signs box30328_4_gram244_run0 0 0 0 7 (133852244287610) false = box30328_4_gram244_left := by decide +kernel

private def box30328_4_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram244_run0 0 0 0 7 (133852244287610) true).map Grid.toRows)
private def box30328_4_gram244_right : Option (Grid 12) := box30328_4_gram244_rightRows.map Grid.ofRows
private theorem box30328_4_gram244_right_eq : splitChild? row30328Orientation.signs box30328_4_gram244_run0 0 0 0 7 (133852244287610) true = box30328_4_gram244_right := by decide +kernel

private def box30328_4_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram244_left.bind (run row30328Orientation.signs 32 0xa0b5a3723172b052b27172a032a07130a0b5b0a5a37231726072b052b27172a032a07130a0b571a5b0a5a372a1723172b052b27172a032a07130a0b571a5b0a5a1723172b052b27172a032a07130a0b571a5b0a5a372a1723172b052b27132a0713071a531a2a372a17232a0713031a2a37272a032a0a370))).map Grid.toRows)
private def box30328_4_gram245_run0 : Option (Grid 12) := box30328_4_gram245_run0Rows.map Grid.ofRows
private theorem box30328_4_gram245_run0_eq : (box30328_4_gram244_left.bind (run row30328Orientation.signs 32 0xa0b5a3723172b052b27172a032a07130a0b5b0a5a37231726072b052b27172a032a07130a0b571a5b0a5a372a1723172b052b27172a032a07130a0b571a5b0a5a1723172b052b27172a032a07130a0b571a5b0a5a372a1723172b052b27132a0713071a531a2a372a17232a0713031a2a37272a032a0a370)) = box30328_4_gram245_run0 := by decide +kernel

private def box30328_4_gram245_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram245_run0.bind (run row30328Orientation.signs 28 0xa0b5a3723172b052b27172a032a07130a0b5b0a5a37231726072b052b27172a032a07130a0b571a5b0a5a372a1723172b052b27172a032a0))).map Grid.toRows)
private def box30328_4_gram245_run32 : Option (Grid 12) := box30328_4_gram245_run32Rows.map Grid.ofRows
private theorem box30328_4_gram245_run32_eq : (box30328_4_gram245_run0.bind (run row30328Orientation.signs 28 0xa0b5a3723172b052b27172a032a07130a0b5b0a5a37231726072b052b27172a032a07130a0b571a5b0a5a372a1723172b052b27172a032a0)) = box30328_4_gram245_run32 := by decide +kernel

private theorem box30328_4_gram245_run : box30328_4_gram244_left.bind (run row30328Orientation.signs 60 0xa0b5a3723172b052b27172a032a07130a0b5b0a5a37231726072b052b27172a032a07130a0b571a5b0a5a372a1723172b052b27172a032a07130a0b571a5b0a5a1723172b052b27172a032a07130a0b571a5b0a5a372a1723172b052b27132a0713071a531a2a372a17232a0713031a2a37272a032a0a370) = box30328_4_gram245_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0xa0b5a3723172b052b27172a032a07130a0b5b0a5a37231726072b052b27172a032a07130a0b571a5b0a5a372a1723172b052b27172a032a07130a0b571a5b0a5a1723172b052b27172a032a07130a0b571a5b0a5a372a1723172b052b27132a0713071a531a2a372a17232a0713031a2a37272a032a0a370 box30328_4_gram245_run0_eq (box30328_4_gram245_run32_eq)

private def box30328_4_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram245_run32 0 0 5 7 (-136189205807270) false).map Grid.toRows)
private def box30328_4_gram245_left : Option (Grid 12) := box30328_4_gram245_leftRows.map Grid.ofRows
private theorem box30328_4_gram245_left_eq : splitChild? row30328Orientation.signs box30328_4_gram245_run32 0 0 5 7 (-136189205807270) false = box30328_4_gram245_left := by decide +kernel

private def box30328_4_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram245_run32 0 0 5 7 (-136189205807270) true).map Grid.toRows)
private def box30328_4_gram245_right : Option (Grid 12) := box30328_4_gram245_rightRows.map Grid.ofRows
private theorem box30328_4_gram245_right_eq : splitChild? row30328Orientation.signs box30328_4_gram245_run32 0 0 5 7 (-136189205807270) true = box30328_4_gram245_right := by decide +kernel

private def box30328_4_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram245_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_4_gram246_run0 : Option (Grid 12) := box30328_4_gram246_run0Rows.map Grid.ofRows
private theorem box30328_4_gram246_run0_eq : (box30328_4_gram245_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_4_gram246_run0 := by decide +kernel

private theorem box30328_4_gram246_run : box30328_4_gram245_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_4_gram246_run0 :=
  box30328_4_gram246_run0_eq

def box30328_4_gram246 : Tree 12 := .close 1 0x7150
private theorem box30328_4_gram246_checked : box30328_4_gram246.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram245_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram246_run (by decide +kernel)

private def box30328_4_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram245_right.bind (run row30328Orientation.signs 32 0x20a8a8b782b6a086a2b58765b26580736073a853865387626052a832a6327632653287b082a072a032a0531063b8a8b782b6a2b572b5a0b5b0a586738073a853b3a2a672a3726372b05287b0b2a072a032a03170531063b865b7b3a7b0a7a2b572b5a0b571a5b0a5ba758675a3723172b352b052b27172a032a0713065205310))).map Grid.toRows)
private def box30328_4_gram247_run0 : Option (Grid 12) := box30328_4_gram247_run0Rows.map Grid.ofRows
private theorem box30328_4_gram247_run0_eq : (box30328_4_gram245_right.bind (run row30328Orientation.signs 32 0x20a8a8b782b6a086a2b58765b26580736073a853865387626052a832a6327632653287b082a072a032a0531063b8a8b782b6a2b572b5a0b5b0a586738073a853b3a2a672a3726372b05287b0b2a072a032a03170531063b865b7b3a7b0a7a2b572b5a0b571a5b0a5ba758675a3723172b352b052b27172a032a0713065205310)) = box30328_4_gram247_run0 := by decide +kernel

private def box30328_4_gram247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram247_run0.bind (run row30328Orientation.signs 32 0x20a8a8b782b6a086a2b58765b26580736073a853865387626052a832a6327632653287b082a072a032a0531063b8a8b782b6a2b572b5a0b5b0a586738073a853))).map Grid.toRows)
private def box30328_4_gram247_run32 : Option (Grid 12) := box30328_4_gram247_run32Rows.map Grid.ofRows
private theorem box30328_4_gram247_run32_eq : (box30328_4_gram247_run0.bind (run row30328Orientation.signs 32 0x20a8a8b782b6a086a2b58765b26580736073a853865387626052a832a6327632653287b082a072a032a0531063b8a8b782b6a2b572b5a0b5b0a586738073a853)) = box30328_4_gram247_run32 := by decide +kernel

private theorem box30328_4_gram247_run : box30328_4_gram245_right.bind (run row30328Orientation.signs 64 0x20a8a8b782b6a086a2b58765b26580736073a853865387626052a832a6327632653287b082a072a032a0531063b8a8b782b6a2b572b5a0b5b0a586738073a853b3a2a672a3726372b05287b0b2a072a032a03170531063b865b7b3a7b0a7a2b572b5a0b571a5b0a5ba758675a3723172b352b052b27172a032a0713065205310) = box30328_4_gram247_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x20a8a8b782b6a086a2b58765b26580736073a853865387626052a832a6327632653287b082a072a032a0531063b8a8b782b6a2b572b5a0b5b0a586738073a853b3a2a672a3726372b05287b0b2a072a032a03170531063b865b7b3a7b0a7a2b572b5a0b571a5b0a5ba758675a3723172b352b052b27172a032a0713065205310 box30328_4_gram247_run0_eq (box30328_4_gram247_run32_eq)

def box30328_4_gram247 : Tree 12 := .close 64 0x20a8a8b782b6a086a2b58765b26580736073a853865387626052a832a6327632653287b082a072a032a0531063b8a8b782b6a2b572b5a0b5b0a586738073a853b3a2a672a3726372b05287b0b2a072a032a03170531063b865b7b3a7b0a7a2b572b5a0b571a5b0a5ba758675a3723172b352b052b27172a032a0713065205310
private theorem box30328_4_gram247_checked : box30328_4_gram247.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram245_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram247_run (by decide +kernel)

def box30328_4_gram245 : Tree 12 := .split 60 0xa0b5a3723172b052b27172a032a07130a0b5b0a5a37231726072b052b27172a032a07130a0b571a5b0a5a372a1723172b052b27172a032a07130a0b571a5b0a5a1723172b052b27172a032a07130a0b571a5b0a5a372a1723172b052b27132a0713071a531a2a372a17232a0713031a2a37272a032a0a370 5 7 (-136189205807270) box30328_4_gram246 box30328_4_gram247
private theorem box30328_4_gram245_checked : box30328_4_gram245.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram244_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram245_run box30328_4_gram245_left_eq box30328_4_gram245_right_eq box30328_4_gram246_checked box30328_4_gram247_checked

private def box30328_4_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram244_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_4_gram248_run0 : Option (Grid 12) := box30328_4_gram248_run0Rows.map Grid.ofRows
private theorem box30328_4_gram248_run0_eq : (box30328_4_gram244_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_4_gram248_run0 := by decide +kernel

private theorem box30328_4_gram248_run : box30328_4_gram244_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_4_gram248_run0 :=
  box30328_4_gram248_run0_eq

def box30328_4_gram248 : Tree 12 := .close 1 0x7150
private theorem box30328_4_gram248_checked : box30328_4_gram248.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram244_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram248_run (by decide +kernel)

def box30328_4_gram244 : Tree 12 := .split 4 0x71a5a152a0522150 0 7 (133852244287610) box30328_4_gram245 box30328_4_gram248
private theorem box30328_4_gram244_checked : box30328_4_gram244.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram236_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram244_run box30328_4_gram244_left_eq box30328_4_gram244_right_eq box30328_4_gram245_checked box30328_4_gram248_checked

def box30328_4_gram236 : Tree 12 := .split 1 0xba75 0 5 (181091730033100) box30328_4_gram237 box30328_4_gram244
private theorem box30328_4_gram236_checked : box30328_4_gram236.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram234_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram236_run box30328_4_gram236_left_eq box30328_4_gram236_right_eq box30328_4_gram237_checked box30328_4_gram244_checked

def box30328_4_gram234 : Tree 12 := .split 0 0x0 5 7 (-159029961506795) box30328_4_gram235 box30328_4_gram236
private theorem box30328_4_gram234_checked : box30328_4_gram234.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram233_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram234_run box30328_4_gram234_left_eq box30328_4_gram234_right_eq box30328_4_gram235_checked box30328_4_gram236_checked

private def box30328_4_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram233_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_4_gram249_run0 : Option (Grid 12) := box30328_4_gram249_run0Rows.map Grid.ofRows
private theorem box30328_4_gram249_run0_eq : (box30328_4_gram233_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_4_gram249_run0 := by decide +kernel

private theorem box30328_4_gram249_run : box30328_4_gram233_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_4_gram249_run0 :=
  box30328_4_gram249_run0_eq

def box30328_4_gram249 : Tree 12 := .close 1 0x7150
private theorem box30328_4_gram249_checked : box30328_4_gram249.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram233_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram249_run (by decide +kernel)

def box30328_4_gram233 : Tree 12 := .split 1 0xa052 0 7 (157471987160355) box30328_4_gram234 box30328_4_gram249
theorem box30328_4_gram233_checked : box30328_4_gram233.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram193_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram233_run box30328_4_gram233_left_eq box30328_4_gram233_right_eq box30328_4_gram234_checked box30328_4_gram249_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
