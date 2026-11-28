module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.Bounds

/-! # Gram checks for row 30328 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_7_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram231_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_7_gram273_run0 : Option (Grid 12) := box30328_7_gram273_run0Rows.map Grid.ofRows
private theorem box30328_7_gram273_run0_eq : (box30328_7_gram231_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_7_gram273_run0 := by decide +kernel

private theorem box30328_7_gram273_run : box30328_7_gram231_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_7_gram273_run0 :=
  box30328_7_gram273_run0_eq

private def box30328_7_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram273_run0 0 0 0 7 (158290810099673) false).map Grid.toRows)
private def box30328_7_gram273_left : Option (Grid 12) := box30328_7_gram273_leftRows.map Grid.ofRows
private theorem box30328_7_gram273_left_eq : splitChild? row30328Orientation.signs box30328_7_gram273_run0 0 0 0 7 (158290810099673) false = box30328_7_gram273_left := by decide +kernel

private def box30328_7_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram273_run0 0 0 0 7 (158290810099673) true).map Grid.toRows)
private def box30328_7_gram273_right : Option (Grid 12) := box30328_7_gram273_rightRows.map Grid.ofRows
private theorem box30328_7_gram273_right_eq : splitChild? row30328Orientation.signs box30328_7_gram273_run0 0 0 0 7 (158290810099673) true = box30328_7_gram273_right := by decide +kernel

private theorem box30328_7_gram274_run : box30328_7_gram273_left.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram273_left :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram273_left

private def box30328_7_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram273_left 0 0 5 7 (-160155246073441) false).map Grid.toRows)
private def box30328_7_gram274_left : Option (Grid 12) := box30328_7_gram274_leftRows.map Grid.ofRows
private theorem box30328_7_gram274_left_eq : splitChild? row30328Orientation.signs box30328_7_gram273_left 0 0 5 7 (-160155246073441) false = box30328_7_gram274_left := by decide +kernel

private def box30328_7_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram273_left 0 0 5 7 (-160155246073441) true).map Grid.toRows)
private def box30328_7_gram274_right : Option (Grid 12) := box30328_7_gram274_rightRows.map Grid.ofRows
private theorem box30328_7_gram274_right_eq : splitChild? row30328Orientation.signs box30328_7_gram273_left 0 0 5 7 (-160155246073441) true = box30328_7_gram274_right := by decide +kernel

private def box30328_7_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram274_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_7_gram275_run0 : Option (Grid 12) := box30328_7_gram275_run0Rows.map Grid.ofRows
private theorem box30328_7_gram275_run0_eq : (box30328_7_gram274_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_7_gram275_run0 := by decide +kernel

private theorem box30328_7_gram275_run : box30328_7_gram274_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_7_gram275_run0 :=
  box30328_7_gram275_run0_eq

def box30328_7_gram275 : Tree 12 := .close 1 0x7150
private theorem box30328_7_gram275_checked : box30328_7_gram275.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram274_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram275_run (by decide +kernel)

private theorem box30328_7_gram276_run : box30328_7_gram274_right.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram274_right :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram274_right

private def box30328_7_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram274_right 0 0 0 5 (181778218432959) false).map Grid.toRows)
private def box30328_7_gram276_left : Option (Grid 12) := box30328_7_gram276_leftRows.map Grid.ofRows
private theorem box30328_7_gram276_left_eq : splitChild? row30328Orientation.signs box30328_7_gram274_right 0 0 0 5 (181778218432959) false = box30328_7_gram276_left := by decide +kernel

private def box30328_7_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram274_right 0 0 0 5 (181778218432959) true).map Grid.toRows)
private def box30328_7_gram276_right : Option (Grid 12) := box30328_7_gram276_rightRows.map Grid.ofRows
private theorem box30328_7_gram276_right_eq : splitChild? row30328Orientation.signs box30328_7_gram274_right 0 0 0 5 (181778218432959) true = box30328_7_gram276_right := by decide +kernel

private def box30328_7_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram276_left.bind (run row30328Orientation.signs 4 0xa152b052b2512150))).map Grid.toRows)
private def box30328_7_gram277_run0 : Option (Grid 12) := box30328_7_gram277_run0Rows.map Grid.ofRows
private theorem box30328_7_gram277_run0_eq : (box30328_7_gram276_left.bind (run row30328Orientation.signs 4 0xa152b052b2512150)) = box30328_7_gram277_run0 := by decide +kernel

private theorem box30328_7_gram277_run : box30328_7_gram276_left.bind (run row30328Orientation.signs 4 0xa152b052b2512150) = box30328_7_gram277_run0 :=
  box30328_7_gram277_run0_eq

private def box30328_7_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram277_run0 0 0 0 7 (134803401766387) false).map Grid.toRows)
private def box30328_7_gram277_left : Option (Grid 12) := box30328_7_gram277_leftRows.map Grid.ofRows
private theorem box30328_7_gram277_left_eq : splitChild? row30328Orientation.signs box30328_7_gram277_run0 0 0 0 7 (134803401766387) false = box30328_7_gram277_left := by decide +kernel

private def box30328_7_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram277_run0 0 0 0 7 (134803401766387) true).map Grid.toRows)
private def box30328_7_gram277_right : Option (Grid 12) := box30328_7_gram277_rightRows.map Grid.ofRows
private theorem box30328_7_gram277_right_eq : splitChild? row30328Orientation.signs box30328_7_gram277_run0 0 0 0 7 (134803401766387) true = box30328_7_gram277_right := by decide +kernel

private def box30328_7_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram277_left.bind (run row30328Orientation.signs 5 0x71303120a372327072a0))).map Grid.toRows)
private def box30328_7_gram278_run0 : Option (Grid 12) := box30328_7_gram278_run0Rows.map Grid.ofRows
private theorem box30328_7_gram278_run0_eq : (box30328_7_gram277_left.bind (run row30328Orientation.signs 5 0x71303120a372327072a0)) = box30328_7_gram278_run0 := by decide +kernel

private theorem box30328_7_gram278_run : box30328_7_gram277_left.bind (run row30328Orientation.signs 5 0x71303120a372327072a0) = box30328_7_gram278_run0 :=
  box30328_7_gram278_run0_eq

private def box30328_7_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram278_run0 0 0 5 7 (-137600055727039) false).map Grid.toRows)
private def box30328_7_gram278_left : Option (Grid 12) := box30328_7_gram278_leftRows.map Grid.ofRows
private theorem box30328_7_gram278_left_eq : splitChild? row30328Orientation.signs box30328_7_gram278_run0 0 0 5 7 (-137600055727039) false = box30328_7_gram278_left := by decide +kernel

private def box30328_7_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram278_run0 0 0 5 7 (-137600055727039) true).map Grid.toRows)
private def box30328_7_gram278_right : Option (Grid 12) := box30328_7_gram278_rightRows.map Grid.ofRows
private theorem box30328_7_gram278_right_eq : splitChild? row30328Orientation.signs box30328_7_gram278_run0 0 0 5 7 (-137600055727039) true = box30328_7_gram278_right := by decide +kernel

private def box30328_7_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram278_left.bind (run row30328Orientation.signs 32 0x63b8317082307130b3a2a372317272a032a08670a8b7a2b5a0b571a58073a3726072b05287b0a1b0b2a072a032a072b5a0b58073a372b05287b0b2a072a032a0b0a7a0b5b0a5ba75))).map Grid.toRows)
private def box30328_7_gram279_run0 : Option (Grid 12) := box30328_7_gram279_run0Rows.map Grid.ofRows
private theorem box30328_7_gram279_run0_eq : (box30328_7_gram278_left.bind (run row30328Orientation.signs 32 0x63b8317082307130b3a2a372317272a032a08670a8b7a2b5a0b571a58073a3726072b05287b0a1b0b2a072a032a072b5a0b58073a372b05287b0b2a072a032a0b0a7a0b5b0a5ba75)) = box30328_7_gram279_run0 := by decide +kernel

private def box30328_7_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram279_run0.bind (run row30328Orientation.signs 4 0x63b8317082307130))).map Grid.toRows)
private def box30328_7_gram279_run32 : Option (Grid 12) := box30328_7_gram279_run32Rows.map Grid.ofRows
private theorem box30328_7_gram279_run32_eq : (box30328_7_gram279_run0.bind (run row30328Orientation.signs 4 0x63b8317082307130)) = box30328_7_gram279_run32 := by decide +kernel

private theorem box30328_7_gram279_run : box30328_7_gram278_left.bind (run row30328Orientation.signs 36 0x63b8317082307130b3a2a372317272a032a08670a8b7a2b5a0b571a58073a3726072b05287b0a1b0b2a072a032a072b5a0b58073a372b05287b0b2a072a032a0b0a7a0b5b0a5ba75) = box30328_7_gram279_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x63b8317082307130b3a2a372317272a032a08670a8b7a2b5a0b571a58073a3726072b05287b0a1b0b2a072a032a072b5a0b58073a372b05287b0b2a072a032a0b0a7a0b5b0a5ba75 box30328_7_gram279_run0_eq (box30328_7_gram279_run32_eq)

private def box30328_7_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram279_run32 0 0 0 5 (170034514266316) false).map Grid.toRows)
private def box30328_7_gram279_left : Option (Grid 12) := box30328_7_gram279_leftRows.map Grid.ofRows
private theorem box30328_7_gram279_left_eq : splitChild? row30328Orientation.signs box30328_7_gram279_run32 0 0 0 5 (170034514266316) false = box30328_7_gram279_left := by decide +kernel

private def box30328_7_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram279_run32 0 0 0 5 (170034514266316) true).map Grid.toRows)
private def box30328_7_gram279_right : Option (Grid 12) := box30328_7_gram279_rightRows.map Grid.ofRows
private theorem box30328_7_gram279_right_eq : splitChild? row30328Orientation.signs box30328_7_gram279_run32 0 0 0 5 (170034514266316) true = box30328_7_gram279_right := by decide +kernel

private def box30328_7_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram279_left.bind (run row30328Orientation.signs 32 0x80738762805282b686737263875382535382637232a063b882b6a37286a0b3a032a0a2b5a8538253a672a372b2a072a032a0a8b7a2b5a0b580738753b052b2a05310))).map Grid.toRows)
private def box30328_7_gram280_run0 : Option (Grid 12) := box30328_7_gram280_run0Rows.map Grid.ofRows
private theorem box30328_7_gram280_run0_eq : (box30328_7_gram279_left.bind (run row30328Orientation.signs 32 0x80738762805282b686737263875382535382637232a063b882b6a37286a0b3a032a0a2b5a8538253a672a372b2a072a032a0a8b7a2b5a0b580738753b052b2a05310)) = box30328_7_gram280_run0 := by decide +kernel

private def box30328_7_gram280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram280_run0.bind (run row30328Orientation.signs 1 0x8073))).map Grid.toRows)
private def box30328_7_gram280_run32 : Option (Grid 12) := box30328_7_gram280_run32Rows.map Grid.ofRows
private theorem box30328_7_gram280_run32_eq : (box30328_7_gram280_run0.bind (run row30328Orientation.signs 1 0x8073)) = box30328_7_gram280_run32 := by decide +kernel

private theorem box30328_7_gram280_run : box30328_7_gram279_left.bind (run row30328Orientation.signs 33 0x80738762805282b686737263875382535382637232a063b882b6a37286a0b3a032a0a2b5a8538253a672a372b2a072a032a0a8b7a2b5a0b580738753b052b2a05310) = box30328_7_gram280_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x80738762805282b686737263875382535382637232a063b882b6a37286a0b3a032a0a2b5a8538253a672a372b2a072a032a0a8b7a2b5a0b580738753b052b2a05310 box30328_7_gram280_run0_eq (box30328_7_gram280_run32_eq)

def box30328_7_gram280 : Tree 12 := .close 33 0x80738762805282b686737263875382535382637232a063b882b6a37286a0b3a032a0a2b5a8538253a672a372b2a072a032a0a8b7a2b5a0b580738753b052b2a05310
private theorem box30328_7_gram280_checked : box30328_7_gram280.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram279_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram280_run (by decide +kernel)

private def box30328_7_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram279_right.bind (run row30328Orientation.signs 24 0x60b880b680738762b05286a0b2a082b6a2b5a0b5b0a586738073a85387538253a672a37263726072b2a032a072505310))).map Grid.toRows)
private def box30328_7_gram281_run0 : Option (Grid 12) := box30328_7_gram281_run0Rows.map Grid.ofRows
private theorem box30328_7_gram281_run0_eq : (box30328_7_gram279_right.bind (run row30328Orientation.signs 24 0x60b880b680738762b05286a0b2a082b6a2b5a0b5b0a586738073a85387538253a672a37263726072b2a032a072505310)) = box30328_7_gram281_run0 := by decide +kernel

private theorem box30328_7_gram281_run : box30328_7_gram279_right.bind (run row30328Orientation.signs 24 0x60b880b680738762b05286a0b2a082b6a2b5a0b5b0a586738073a85387538253a672a37263726072b2a032a072505310) = box30328_7_gram281_run0 :=
  box30328_7_gram281_run0_eq

def box30328_7_gram281 : Tree 12 := .close 24 0x60b880b680738762b05286a0b2a082b6a2b5a0b5b0a586738073a85387538253a672a37263726072b2a032a072505310
private theorem box30328_7_gram281_checked : box30328_7_gram281.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram279_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram281_run (by decide +kernel)

def box30328_7_gram279 : Tree 12 := .split 36 0x63b8317082307130b3a2a372317272a032a08670a8b7a2b5a0b571a58073a3726072b05287b0a1b0b2a072a032a072b5a0b58073a372b05287b0b2a072a032a0b0a7a0b5b0a5ba75 0 5 (170034514266316) box30328_7_gram280 box30328_7_gram281
private theorem box30328_7_gram279_checked : box30328_7_gram279.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram278_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram279_run box30328_7_gram279_left_eq box30328_7_gram279_right_eq box30328_7_gram280_checked box30328_7_gram281_checked

private def box30328_7_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram278_right.bind (run row30328Orientation.signs 32 0x8263865382535382637276328532653232a063b8a3b753b782b6a2b5b275867372638253637272a032a0b31063b8a3b753b7a2b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5b0a5a1758673b3a2a3726372a1723172b052b27172a032a0713063b8a2b572b5a0b5b1a571a5b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a0867071303120a0b571a5b0a58073a372a172b0526052b2a072a032a065b765a7b3a7b0a787b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_7_gram282_run0 : Option (Grid 12) := box30328_7_gram282_run0Rows.map Grid.ofRows
private theorem box30328_7_gram282_run0_eq : (box30328_7_gram278_right.bind (run row30328Orientation.signs 32 0x8263865382535382637276328532653232a063b8a3b753b782b6a2b5b275867372638253637272a032a0b31063b8a3b753b7a2b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5b0a5a1758673b3a2a3726372a1723172b052b27172a032a0713063b8a2b572b5a0b5b1a571a5b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a0867071303120a0b571a5b0a58073a372a172b0526052b2a072a032a065b765a7b3a7b0a787b5a0b571a5b0a5ba75)) = box30328_7_gram282_run0 := by decide +kernel

private def box30328_7_gram282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram282_run0.bind (run row30328Orientation.signs 32 0x8263865382535382637276328532653232a063b8a3b753b782b6a2b5b275867372638253637272a032a0b31063b8a3b753b7a2b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5b0a5a1758673b3a2a3726372a1723172b052b27172a032a0713063b8a2b572b5a0b5b1a571a5b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a07130a0b5))).map Grid.toRows)
private def box30328_7_gram282_run32 : Option (Grid 12) := box30328_7_gram282_run32Rows.map Grid.ofRows
private theorem box30328_7_gram282_run32_eq : (box30328_7_gram282_run0.bind (run row30328Orientation.signs 32 0x8263865382535382637276328532653232a063b8a3b753b782b6a2b5b275867372638253637272a032a0b31063b8a3b753b7a2b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5b0a5a1758673b3a2a3726372a1723172b052b27172a032a0713063b8a2b572b5a0b5b1a571a5b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a07130a0b5)) = box30328_7_gram282_run32 := by decide +kernel

private def box30328_7_gram282_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram282_run32.bind (run row30328Orientation.signs 32 0x8263865382535382637276328532653232a063b8a3b753b782b6a2b5b275867372638253637272a032a0b31063b8a3b753b7a2b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5b0a5a1758673b3a2a3726372a1723172b052b271))).map Grid.toRows)
private def box30328_7_gram282_run64 : Option (Grid 12) := box30328_7_gram282_run64Rows.map Grid.ofRows
private theorem box30328_7_gram282_run64_eq : (box30328_7_gram282_run32.bind (run row30328Orientation.signs 32 0x8263865382535382637276328532653232a063b8a3b753b782b6a2b5b275867372638253637272a032a0b31063b8a3b753b7a2b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5b0a5a1758673b3a2a3726372a1723172b052b271)) = box30328_7_gram282_run64 := by decide +kernel

private def box30328_7_gram282_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram282_run64.bind (run row30328Orientation.signs 32 0x8263865382535382637276328532653232a063b8a3b753b782b6a2b5b275867372638253637272a032a0b31063b8a3b753b7a2b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a3b7))).map Grid.toRows)
private def box30328_7_gram282_run96 : Option (Grid 12) := box30328_7_gram282_run96Rows.map Grid.ofRows
private theorem box30328_7_gram282_run96_eq : (box30328_7_gram282_run64.bind (run row30328Orientation.signs 32 0x8263865382535382637276328532653232a063b8a3b753b782b6a2b5b275867372638253637272a032a0b31063b8a3b753b7a2b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a3b7)) = box30328_7_gram282_run96 := by decide +kernel

private def box30328_7_gram282_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram282_run96.bind (run row30328Orientation.signs 9 0x8263865382535382637276328532653232a0))).map Grid.toRows)
private def box30328_7_gram282_run128 : Option (Grid 12) := box30328_7_gram282_run128Rows.map Grid.ofRows
private theorem box30328_7_gram282_run128_eq : (box30328_7_gram282_run96.bind (run row30328Orientation.signs 9 0x8263865382535382637276328532653232a0)) = box30328_7_gram282_run128 := by decide +kernel

private theorem box30328_7_gram282_run : box30328_7_gram278_right.bind (run row30328Orientation.signs 137 0x8263865382535382637276328532653232a063b8a3b753b782b6a2b5b275867372638253637272a032a0b31063b8a3b753b7a2b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5b0a5a1758673b3a2a3726372a1723172b052b27172a032a0713063b8a2b572b5a0b5b1a571a5b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a0867071303120a0b571a5b0a58073a372a172b0526052b2a072a032a065b765a7b3a7b0a787b5a0b571a5b0a5ba75) = box30328_7_gram282_run128 :=
  run_from_eq row30328Orientation.signs 32 105 0x8263865382535382637276328532653232a063b8a3b753b782b6a2b5b275867372638253637272a032a0b31063b8a3b753b7a2b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5b0a5a1758673b3a2a3726372a1723172b052b27172a032a0713063b8a2b572b5a0b5b1a571a5b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a0867071303120a0b571a5b0a58073a372a172b0526052b2a072a032a065b765a7b3a7b0a787b5a0b571a5b0a5ba75 box30328_7_gram282_run0_eq (run_from_eq row30328Orientation.signs 32 73 0x8263865382535382637276328532653232a063b8a3b753b782b6a2b5b275867372638253637272a032a0b31063b8a3b753b7a2b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5b0a5a1758673b3a2a3726372a1723172b052b27172a032a0713063b8a2b572b5a0b5b1a571a5b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a07130a0b5 box30328_7_gram282_run32_eq (run_from_eq row30328Orientation.signs 32 41 0x8263865382535382637276328532653232a063b8a3b753b782b6a2b5b275867372638253637272a032a0b31063b8a3b753b7a2b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5b0a5a1758673b3a2a3726372a1723172b052b271 box30328_7_gram282_run64_eq (run_from_eq row30328Orientation.signs 32 9 0x8263865382535382637276328532653232a063b8a3b753b782b6a2b5b275867372638253637272a032a0b31063b8a3b753b7a2b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a3b7 box30328_7_gram282_run96_eq (box30328_7_gram282_run128_eq))))

def box30328_7_gram282 : Tree 12 := .close 137 0x8263865382535382637276328532653232a063b8a3b753b782b6a2b5b275867372638253637272a032a0b31063b8a3b753b7a2b5b1a5a1758673b0736372b052b271a05172a032a07130b310531063b8a3b7a2b572b5b1a5a1758673b0736372b052b271a05172a032a0317082307130b31063b8a2b572b5a0b5b1a571a5b0a5a1758673b3a2a3726372a1723172b052b27172a032a0713063b8a2b572b5a0b5b1a571a5b3a2a372a1723172b052b2a072a032a07130a2b572b5a0b571a5b0a5a372a1723172b052b2a072a032a07130a0b571a5b0a5a372a1723172b052b2a072a032a0867071303120a0b571a5b0a58073a372a172b0526052b2a072a032a065b765a7b3a7b0a787b5a0b571a5b0a5ba75
private theorem box30328_7_gram282_checked : box30328_7_gram282.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram278_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram282_run (by decide +kernel)

def box30328_7_gram278 : Tree 12 := .split 5 0x71303120a372327072a0 5 7 (-137600055727039) box30328_7_gram279 box30328_7_gram282
private theorem box30328_7_gram278_checked : box30328_7_gram278.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram277_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram278_run box30328_7_gram278_left_eq box30328_7_gram278_right_eq box30328_7_gram279_checked box30328_7_gram282_checked

private def box30328_7_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram277_right.bind (run row30328Orientation.signs 32 0x63b8b3766583637286a065a072a032a0a850a83063b8b37680526052a05186a065a063b882b6b376a8538253a6726572a3726372a1726052b271a05186a065a053a072a032a0823071a5a873a853a6726572a372a1726052a05165a053a072a032a06572a372a1726052a05165a072a032a06572a372a1726052a05165a072a032a071305310a17231726052a05165a072a032a0713071a56572a372a17231726052a05172a032a0713071a5a1723172a051713071a531a2a372a17272a032707130712031a26572a372a172a07272a07130a12071203120a0738073327072507230))).map Grid.toRows)
private def box30328_7_gram283_run0 : Option (Grid 12) := box30328_7_gram283_run0Rows.map Grid.ofRows
private theorem box30328_7_gram283_run0_eq : (box30328_7_gram277_right.bind (run row30328Orientation.signs 32 0x63b8b3766583637286a065a072a032a0a850a83063b8b37680526052a05186a065a063b882b6b376a8538253a6726572a3726372a1726052b271a05186a065a053a072a032a0823071a5a873a853a6726572a372a1726052a05165a053a072a032a06572a372a1726052a05165a072a032a06572a372a1726052a05165a072a032a071305310a17231726052a05165a072a032a0713071a56572a372a17231726052a05172a032a0713071a5a1723172a051713071a531a2a372a17272a032707130712031a26572a372a172a07272a07130a12071203120a0738073327072507230)) = box30328_7_gram283_run0 := by decide +kernel

private def box30328_7_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram283_run0.bind (run row30328Orientation.signs 32 0x63b8b3766583637286a065a072a032a0a850a83063b8b37680526052a05186a065a063b882b6b376a8538253a6726572a3726372a1726052b271a05186a065a053a072a032a0823071a5a873a853a6726572a372a1726052a05165a053a072a032a06572a372a1726052a05165a072a032a06572a372a1726052a05165a072a032a071305310a17231726052a05165a072a032a0713071a56572a372a17231726052))).map Grid.toRows)
private def box30328_7_gram283_run32 : Option (Grid 12) := box30328_7_gram283_run32Rows.map Grid.ofRows
private theorem box30328_7_gram283_run32_eq : (box30328_7_gram283_run0.bind (run row30328Orientation.signs 32 0x63b8b3766583637286a065a072a032a0a850a83063b8b37680526052a05186a065a063b882b6b376a8538253a6726572a3726372a1726052b271a05186a065a053a072a032a0823071a5a873a853a6726572a372a1726052a05165a053a072a032a06572a372a1726052a05165a072a032a06572a372a1726052a05165a072a032a071305310a17231726052a05165a072a032a0713071a56572a372a17231726052)) = box30328_7_gram283_run32 := by decide +kernel

private def box30328_7_gram283_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram283_run32.bind (run row30328Orientation.signs 32 0x63b8b3766583637286a065a072a032a0a850a83063b8b37680526052a05186a065a063b882b6b376a8538253a6726572a3726372a1726052b271a05186a065a053a072a032a0823071a5a873a853a6726572a372a1726052a05165a053a072a032a0))).map Grid.toRows)
private def box30328_7_gram283_run64 : Option (Grid 12) := box30328_7_gram283_run64Rows.map Grid.ofRows
private theorem box30328_7_gram283_run64_eq : (box30328_7_gram283_run32.bind (run row30328Orientation.signs 32 0x63b8b3766583637286a065a072a032a0a850a83063b8b37680526052a05186a065a063b882b6b376a8538253a6726572a3726372a1726052b271a05186a065a053a072a032a0823071a5a873a853a6726572a372a1726052a05165a053a072a032a0)) = box30328_7_gram283_run64 := by decide +kernel

private def box30328_7_gram283_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram283_run64.bind (run row30328Orientation.signs 17 0x63b8b3766583637286a065a072a032a0a850a83063b8b37680526052a05186a065a0))).map Grid.toRows)
private def box30328_7_gram283_run96 : Option (Grid 12) := box30328_7_gram283_run96Rows.map Grid.ofRows
private theorem box30328_7_gram283_run96_eq : (box30328_7_gram283_run64.bind (run row30328Orientation.signs 17 0x63b8b3766583637286a065a072a032a0a850a83063b8b37680526052a05186a065a0)) = box30328_7_gram283_run96 := by decide +kernel

private theorem box30328_7_gram283_run : box30328_7_gram277_right.bind (run row30328Orientation.signs 113 0x63b8b3766583637286a065a072a032a0a850a83063b8b37680526052a05186a065a063b882b6b376a8538253a6726572a3726372a1726052b271a05186a065a053a072a032a0823071a5a873a853a6726572a372a1726052a05165a053a072a032a06572a372a1726052a05165a072a032a06572a372a1726052a05165a072a032a071305310a17231726052a05165a072a032a0713071a56572a372a17231726052a05172a032a0713071a5a1723172a051713071a531a2a372a17272a032707130712031a26572a372a172a07272a07130a12071203120a0738073327072507230) = box30328_7_gram283_run96 :=
  run_from_eq row30328Orientation.signs 32 81 0x63b8b3766583637286a065a072a032a0a850a83063b8b37680526052a05186a065a063b882b6b376a8538253a6726572a3726372a1726052b271a05186a065a053a072a032a0823071a5a873a853a6726572a372a1726052a05165a053a072a032a06572a372a1726052a05165a072a032a06572a372a1726052a05165a072a032a071305310a17231726052a05165a072a032a0713071a56572a372a17231726052a05172a032a0713071a5a1723172a051713071a531a2a372a17272a032707130712031a26572a372a172a07272a07130a12071203120a0738073327072507230 box30328_7_gram283_run0_eq (run_from_eq row30328Orientation.signs 32 49 0x63b8b3766583637286a065a072a032a0a850a83063b8b37680526052a05186a065a063b882b6b376a8538253a6726572a3726372a1726052b271a05186a065a053a072a032a0823071a5a873a853a6726572a372a1726052a05165a053a072a032a06572a372a1726052a05165a072a032a06572a372a1726052a05165a072a032a071305310a17231726052a05165a072a032a0713071a56572a372a17231726052 box30328_7_gram283_run32_eq (run_from_eq row30328Orientation.signs 32 17 0x63b8b3766583637286a065a072a032a0a850a83063b8b37680526052a05186a065a063b882b6b376a8538253a6726572a3726372a1726052b271a05186a065a053a072a032a0823071a5a873a853a6726572a372a1726052a05165a053a072a032a0 box30328_7_gram283_run64_eq (box30328_7_gram283_run96_eq)))

private def box30328_7_gram283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram283_run96 0 0 5 7 (-137600055727039) false).map Grid.toRows)
private def box30328_7_gram283_left : Option (Grid 12) := box30328_7_gram283_leftRows.map Grid.ofRows
private theorem box30328_7_gram283_left_eq : splitChild? row30328Orientation.signs box30328_7_gram283_run96 0 0 5 7 (-137600055727039) false = box30328_7_gram283_left := by decide +kernel

private def box30328_7_gram283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram283_run96 0 0 5 7 (-137600055727039) true).map Grid.toRows)
private def box30328_7_gram283_right : Option (Grid 12) := box30328_7_gram283_rightRows.map Grid.ofRows
private theorem box30328_7_gram283_right_eq : splitChild? row30328Orientation.signs box30328_7_gram283_run96 0 0 5 7 (-137600055727039) true = box30328_7_gram283_right := by decide +kernel

private def box30328_7_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram283_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_7_gram284_run0 : Option (Grid 12) := box30328_7_gram284_run0Rows.map Grid.ofRows
private theorem box30328_7_gram284_run0_eq : (box30328_7_gram283_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_7_gram284_run0 := by decide +kernel

private theorem box30328_7_gram284_run : box30328_7_gram283_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_7_gram284_run0 :=
  box30328_7_gram284_run0_eq

def box30328_7_gram284 : Tree 12 := .close 1 0x7150
private theorem box30328_7_gram284_checked : box30328_7_gram284.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram283_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram284_run (by decide +kernel)

private def box30328_7_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram283_right.bind (run row30328Orientation.signs 2 0x70636052))).map Grid.toRows)
private def box30328_7_gram285_run0 : Option (Grid 12) := box30328_7_gram285_run0Rows.map Grid.ofRows
private theorem box30328_7_gram285_run0_eq : (box30328_7_gram283_right.bind (run row30328Orientation.signs 2 0x70636052)) = box30328_7_gram285_run0 := by decide +kernel

private theorem box30328_7_gram285_run : box30328_7_gram283_right.bind (run row30328Orientation.signs 2 0x70636052) = box30328_7_gram285_run0 :=
  box30328_7_gram285_run0_eq

def box30328_7_gram285 : Tree 12 := .close 2 0x70636052
private theorem box30328_7_gram285_checked : box30328_7_gram285.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram283_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram285_run (by decide +kernel)

def box30328_7_gram283 : Tree 12 := .split 113 0x63b8b3766583637286a065a072a032a0a850a83063b8b37680526052a05186a065a063b882b6b376a8538253a6726572a3726372a1726052b271a05186a065a053a072a032a0823071a5a873a853a6726572a372a1726052a05165a053a072a032a06572a372a1726052a05165a072a032a06572a372a1726052a05165a072a032a071305310a17231726052a05165a072a032a0713071a56572a372a17231726052a05172a032a0713071a5a1723172a051713071a531a2a372a17272a032707130712031a26572a372a172a07272a07130a12071203120a0738073327072507230 5 7 (-137600055727039) box30328_7_gram284 box30328_7_gram285
private theorem box30328_7_gram283_checked : box30328_7_gram283.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram277_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram283_run box30328_7_gram283_left_eq box30328_7_gram283_right_eq box30328_7_gram284_checked box30328_7_gram285_checked

def box30328_7_gram277 : Tree 12 := .split 4 0xa152b052b2512150 0 7 (134803401766387) box30328_7_gram278 box30328_7_gram283
private theorem box30328_7_gram277_checked : box30328_7_gram277.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram276_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram277_run box30328_7_gram277_left_eq box30328_7_gram277_right_eq box30328_7_gram278_checked box30328_7_gram283_checked

private def box30328_7_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram276_right.bind (run row30328Orientation.signs 2 0xa0522150))).map Grid.toRows)
private def box30328_7_gram286_run0 : Option (Grid 12) := box30328_7_gram286_run0Rows.map Grid.ofRows
private theorem box30328_7_gram286_run0_eq : (box30328_7_gram276_right.bind (run row30328Orientation.signs 2 0xa0522150)) = box30328_7_gram286_run0 := by decide +kernel

private theorem box30328_7_gram286_run : box30328_7_gram276_right.bind (run row30328Orientation.signs 2 0xa0522150) = box30328_7_gram286_run0 :=
  box30328_7_gram286_run0_eq

private def box30328_7_gram286_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram286_run0 0 0 0 7 (134803401766387) false).map Grid.toRows)
private def box30328_7_gram286_left : Option (Grid 12) := box30328_7_gram286_leftRows.map Grid.ofRows
private theorem box30328_7_gram286_left_eq : splitChild? row30328Orientation.signs box30328_7_gram286_run0 0 0 0 7 (134803401766387) false = box30328_7_gram286_left := by decide +kernel

private def box30328_7_gram286_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram286_run0 0 0 0 7 (134803401766387) true).map Grid.toRows)
private def box30328_7_gram286_right : Option (Grid 12) := box30328_7_gram286_rightRows.map Grid.ofRows
private theorem box30328_7_gram286_right_eq : splitChild? row30328Orientation.signs box30328_7_gram286_run0 0 0 0 7 (134803401766387) true = box30328_7_gram286_right := by decide +kernel

private def box30328_7_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram286_left.bind (run row30328Orientation.signs 21 0x71a5a372a172607232a0713071a5a372a172312032a07130312071a5a372a13232a0a37272a032a0a370))).map Grid.toRows)
private def box30328_7_gram287_run0 : Option (Grid 12) := box30328_7_gram287_run0Rows.map Grid.ofRows
private theorem box30328_7_gram287_run0_eq : (box30328_7_gram286_left.bind (run row30328Orientation.signs 21 0x71a5a372a172607232a0713071a5a372a172312032a07130312071a5a372a13232a0a37272a032a0a370)) = box30328_7_gram287_run0 := by decide +kernel

private theorem box30328_7_gram287_run : box30328_7_gram286_left.bind (run row30328Orientation.signs 21 0x71a5a372a172607232a0713071a5a372a172312032a07130312071a5a372a13232a0a37272a032a0a370) = box30328_7_gram287_run0 :=
  box30328_7_gram287_run0_eq

private def box30328_7_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram287_run0 0 0 5 7 (-137600055727039) false).map Grid.toRows)
private def box30328_7_gram287_left : Option (Grid 12) := box30328_7_gram287_leftRows.map Grid.ofRows
private theorem box30328_7_gram287_left_eq : splitChild? row30328Orientation.signs box30328_7_gram287_run0 0 0 5 7 (-137600055727039) false = box30328_7_gram287_left := by decide +kernel

private def box30328_7_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram287_run0 0 0 5 7 (-137600055727039) true).map Grid.toRows)
private def box30328_7_gram287_right : Option (Grid 12) := box30328_7_gram287_rightRows.map Grid.ofRows
private theorem box30328_7_gram287_right_eq : splitChild? row30328Orientation.signs box30328_7_gram287_run0 0 0 5 7 (-137600055727039) true = box30328_7_gram287_right := by decide +kernel

private def box30328_7_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram287_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_7_gram288_run0 : Option (Grid 12) := box30328_7_gram288_run0Rows.map Grid.ofRows
private theorem box30328_7_gram288_run0_eq : (box30328_7_gram287_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_7_gram288_run0 := by decide +kernel

private theorem box30328_7_gram288_run : box30328_7_gram287_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_7_gram288_run0 :=
  box30328_7_gram288_run0_eq

def box30328_7_gram288 : Tree 12 := .close 1 0x7150
private theorem box30328_7_gram288_checked : box30328_7_gram288.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram287_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram288_run (by decide +kernel)

private def box30328_7_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram287_right.bind (run row30328Orientation.signs 32 0x852082b68673807363728762805282a072a032a0867063b8a8b782b6a2b572b5a0b586738073a853b3a2a3726372b05287b0b2a072a032a0531063b8b3a7b0a7b376a0b5b0a5ba758675b075a0756372317232a06520))).map Grid.toRows)
private def box30328_7_gram289_run0 : Option (Grid 12) := box30328_7_gram289_run0Rows.map Grid.ofRows
private theorem box30328_7_gram289_run0_eq : (box30328_7_gram287_right.bind (run row30328Orientation.signs 32 0x852082b68673807363728762805282a072a032a0867063b8a8b782b6a2b572b5a0b586738073a853b3a2a3726372b05287b0b2a072a032a0531063b8b3a7b0a7b376a0b5b0a5ba758675b075a0756372317232a06520)) = box30328_7_gram289_run0 := by decide +kernel

private def box30328_7_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram289_run0.bind (run row30328Orientation.signs 11 0x852082b68673807363728762805282a072a032a08670))).map Grid.toRows)
private def box30328_7_gram289_run32 : Option (Grid 12) := box30328_7_gram289_run32Rows.map Grid.ofRows
private theorem box30328_7_gram289_run32_eq : (box30328_7_gram289_run0.bind (run row30328Orientation.signs 11 0x852082b68673807363728762805282a072a032a08670)) = box30328_7_gram289_run32 := by decide +kernel

private theorem box30328_7_gram289_run : box30328_7_gram287_right.bind (run row30328Orientation.signs 43 0x852082b68673807363728762805282a072a032a0867063b8a8b782b6a2b572b5a0b586738073a853b3a2a3726372b05287b0b2a072a032a0531063b8b3a7b0a7b376a0b5b0a5ba758675b075a0756372317232a06520) = box30328_7_gram289_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x852082b68673807363728762805282a072a032a0867063b8a8b782b6a2b572b5a0b586738073a853b3a2a3726372b05287b0b2a072a032a0531063b8b3a7b0a7b376a0b5b0a5ba758675b075a0756372317232a06520 box30328_7_gram289_run0_eq (box30328_7_gram289_run32_eq)

def box30328_7_gram289 : Tree 12 := .close 43 0x852082b68673807363728762805282a072a032a0867063b8a8b782b6a2b572b5a0b586738073a853b3a2a3726372b05287b0b2a072a032a0531063b8b3a7b0a7b376a0b5b0a5ba758675b075a0756372317232a06520
private theorem box30328_7_gram289_checked : box30328_7_gram289.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram287_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram289_run (by decide +kernel)

def box30328_7_gram287 : Tree 12 := .split 21 0x71a5a372a172607232a0713071a5a372a172312032a07130312071a5a372a13232a0a37272a032a0a370 5 7 (-137600055727039) box30328_7_gram288 box30328_7_gram289
private theorem box30328_7_gram287_checked : box30328_7_gram287.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram286_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram287_run box30328_7_gram287_left_eq box30328_7_gram287_right_eq box30328_7_gram288_checked box30328_7_gram289_checked

private def box30328_7_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram286_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_7_gram290_run0 : Option (Grid 12) := box30328_7_gram290_run0Rows.map Grid.ofRows
private theorem box30328_7_gram290_run0_eq : (box30328_7_gram286_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_7_gram290_run0 := by decide +kernel

private theorem box30328_7_gram290_run : box30328_7_gram286_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_7_gram290_run0 :=
  box30328_7_gram290_run0_eq

def box30328_7_gram290 : Tree 12 := .close 1 0x7150
private theorem box30328_7_gram290_checked : box30328_7_gram290.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram286_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram290_run (by decide +kernel)

def box30328_7_gram286 : Tree 12 := .split 2 0xa0522150 0 7 (134803401766387) box30328_7_gram287 box30328_7_gram290
private theorem box30328_7_gram286_checked : box30328_7_gram286.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram276_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram286_run box30328_7_gram286_left_eq box30328_7_gram286_right_eq box30328_7_gram287_checked box30328_7_gram290_checked

def box30328_7_gram276 : Tree 12 := .split 0 0x0 0 5 (181778218432959) box30328_7_gram277 box30328_7_gram286
private theorem box30328_7_gram276_checked : box30328_7_gram276.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram274_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram276_run box30328_7_gram276_left_eq box30328_7_gram276_right_eq box30328_7_gram277_checked box30328_7_gram286_checked

def box30328_7_gram274 : Tree 12 := .split 0 0x0 5 7 (-160155246073441) box30328_7_gram275 box30328_7_gram276
private theorem box30328_7_gram274_checked : box30328_7_gram274.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram273_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram274_run box30328_7_gram274_left_eq box30328_7_gram274_right_eq box30328_7_gram275_checked box30328_7_gram276_checked

private def box30328_7_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram273_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_7_gram291_run0 : Option (Grid 12) := box30328_7_gram291_run0Rows.map Grid.ofRows
private theorem box30328_7_gram291_run0_eq : (box30328_7_gram273_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_7_gram291_run0 := by decide +kernel

private theorem box30328_7_gram291_run : box30328_7_gram273_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_7_gram291_run0 :=
  box30328_7_gram291_run0_eq

def box30328_7_gram291 : Tree 12 := .close 1 0x7150
private theorem box30328_7_gram291_checked : box30328_7_gram291.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram273_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram291_run (by decide +kernel)

def box30328_7_gram273 : Tree 12 := .split 1 0xa052 0 7 (158290810099673) box30328_7_gram274 box30328_7_gram291
theorem box30328_7_gram273_checked : box30328_7_gram273.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram231_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram273_run box30328_7_gram273_left_eq box30328_7_gram273_right_eq box30328_7_gram274_checked box30328_7_gram291_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
