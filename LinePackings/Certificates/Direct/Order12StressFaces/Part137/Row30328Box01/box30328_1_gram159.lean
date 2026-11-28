module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box01.Bounds

/-! # Gram checks for row 30328 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_1_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram158_left.bind (run row30328Orientation.signs 6 0xa05172b5a152b052b2512150))).map Grid.toRows)
private def box30328_1_gram159_run0 : Option (Grid 12) := box30328_1_gram159_run0Rows.map Grid.ofRows
private theorem box30328_1_gram159_run0_eq : (box30328_1_gram158_left.bind (run row30328Orientation.signs 6 0xa05172b5a152b052b2512150)) = box30328_1_gram159_run0 := by decide +kernel

private theorem box30328_1_gram159_run : box30328_1_gram158_left.bind (run row30328Orientation.signs 6 0xa05172b5a152b052b2512150) = box30328_1_gram159_run0 :=
  box30328_1_gram159_run0_eq

private def box30328_1_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram159_run0 0 0 0 7 (85399659460456) false).map Grid.toRows)
private def box30328_1_gram159_left : Option (Grid 12) := box30328_1_gram159_leftRows.map Grid.ofRows
private theorem box30328_1_gram159_left_eq : splitChild? row30328Orientation.signs box30328_1_gram159_run0 0 0 0 7 (85399659460456) false = box30328_1_gram159_left := by decide +kernel

private def box30328_1_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram159_run0 0 0 0 7 (85399659460456) true).map Grid.toRows)
private def box30328_1_gram159_right : Option (Grid 12) := box30328_1_gram159_rightRows.map Grid.ofRows
private theorem box30328_1_gram159_right_eq : splitChild? row30328Orientation.signs box30328_1_gram159_run0 0 0 0 7 (85399659460456) true = box30328_1_gram159_right := by decide +kernel

private def box30328_1_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram159_left.bind (run row30328Orientation.signs 2 0x72a07120))).map Grid.toRows)
private def box30328_1_gram160_run0 : Option (Grid 12) := box30328_1_gram160_run0Rows.map Grid.ofRows
private theorem box30328_1_gram160_run0_eq : (box30328_1_gram159_left.bind (run row30328Orientation.signs 2 0x72a07120)) = box30328_1_gram160_run0 := by decide +kernel

private theorem box30328_1_gram160_run : box30328_1_gram159_left.bind (run row30328Orientation.signs 2 0x72a07120) = box30328_1_gram160_run0 :=
  box30328_1_gram160_run0_eq

private def box30328_1_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram160_run0 0 0 5 7 (-134823739128203) false).map Grid.toRows)
private def box30328_1_gram160_left : Option (Grid 12) := box30328_1_gram160_leftRows.map Grid.ofRows
private theorem box30328_1_gram160_left_eq : splitChild? row30328Orientation.signs box30328_1_gram160_run0 0 0 5 7 (-134823739128203) false = box30328_1_gram160_left := by decide +kernel

private def box30328_1_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram160_run0 0 0 5 7 (-134823739128203) true).map Grid.toRows)
private def box30328_1_gram160_right : Option (Grid 12) := box30328_1_gram160_rightRows.map Grid.ofRows
private theorem box30328_1_gram160_right_eq : splitChild? row30328Orientation.signs box30328_1_gram160_run0 0 0 5 7 (-134823739128203) true = box30328_1_gram160_right := by decide +kernel

private def box30328_1_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram160_left.bind (run row30328Orientation.signs 32 0x61a9a672a1729172617271b072a0a670a270b170217072b571a597a2a0726072b052b271b071a051a1b071b02170721092a672b571a5a672a172a072b052b271b0717120721072b571a5a1b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_1_gram161_run0 : Option (Grid 12) := box30328_1_gram161_run0Rows.map Grid.ofRows
private theorem box30328_1_gram161_run0_eq : (box30328_1_gram160_left.bind (run row30328Orientation.signs 32 0x61a9a672a1729172617271b072a0a670a270b170217072b571a597a2a0726072b052b271b071a051a1b071b02170721092a672b571a5a672a172a072b052b271b0717120721072b571a5a1b5b2a5b0a5ba75)) = box30328_1_gram161_run0 := by decide +kernel

private def box30328_1_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram161_run0.bind (run row30328Orientation.signs 9 0x61a9a672a1729172617271b072a0a670a270))).map Grid.toRows)
private def box30328_1_gram161_run32 : Option (Grid 12) := box30328_1_gram161_run32Rows.map Grid.ofRows
private theorem box30328_1_gram161_run32_eq : (box30328_1_gram161_run0.bind (run row30328Orientation.signs 9 0x61a9a672a1729172617271b072a0a670a270)) = box30328_1_gram161_run32 := by decide +kernel

private theorem box30328_1_gram161_run : box30328_1_gram160_left.bind (run row30328Orientation.signs 41 0x61a9a672a1729172617271b072a0a670a270b170217072b571a597a2a0726072b052b271b071a051a1b071b02170721092a672b571a5a672a172a072b052b271b0717120721072b571a5a1b5b2a5b0a5ba75) = box30328_1_gram161_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x61a9a672a1729172617271b072a0a670a270b170217072b571a597a2a0726072b052b271b071a051a1b071b02170721092a672b571a5a672a172a072b052b271b0717120721072b571a5a1b5b2a5b0a5ba75 box30328_1_gram161_run0_eq (box30328_1_gram161_run32_eq)

def box30328_1_gram161 : Tree 12 := .close 41 0x61a9a672a1729172617271b072a0a670a270b170217072b571a597a2a0726072b052b271b071a051a1b071b02170721092a672b571a5a672a172a072b052b271b0717120721072b571a5a1b5b2a5b0a5ba75
private theorem box30328_1_gram161_checked : box30328_1_gram161.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram160_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram161_run (by decide +kernel)

private def box30328_1_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram160_right.bind (run row30328Orientation.signs 16 0x21707250715072b571a5a172b271712072b571a5a172b2717120721072b571a5))).map Grid.toRows)
private def box30328_1_gram162_run0 : Option (Grid 12) := box30328_1_gram162_run0Rows.map Grid.ofRows
private theorem box30328_1_gram162_run0_eq : (box30328_1_gram160_right.bind (run row30328Orientation.signs 16 0x21707250715072b571a5a172b271712072b571a5a172b2717120721072b571a5)) = box30328_1_gram162_run0 := by decide +kernel

private theorem box30328_1_gram162_run : box30328_1_gram160_right.bind (run row30328Orientation.signs 16 0x21707250715072b571a5a172b271712072b571a5a172b2717120721072b571a5) = box30328_1_gram162_run0 :=
  box30328_1_gram162_run0_eq

def box30328_1_gram162 : Tree 12 := .close 16 0x21707250715072b571a5a172b271712072b571a5a172b2717120721072b571a5
private theorem box30328_1_gram162_checked : box30328_1_gram162.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram160_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram162_run (by decide +kernel)

def box30328_1_gram160 : Tree 12 := .split 2 0x72a07120 5 7 (-134823739128203) box30328_1_gram161 box30328_1_gram162
private theorem box30328_1_gram160_checked : box30328_1_gram160.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram159_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram160_run box30328_1_gram160_left_eq box30328_1_gram160_right_eq box30328_1_gram161_checked box30328_1_gram162_checked

private def box30328_1_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram159_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_1_gram163_run0 : Option (Grid 12) := box30328_1_gram163_run0Rows.map Grid.ofRows
private theorem box30328_1_gram163_run0_eq : (box30328_1_gram159_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_1_gram163_run0 := by decide +kernel

private theorem box30328_1_gram163_run : box30328_1_gram159_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_1_gram163_run0 :=
  box30328_1_gram163_run0_eq

private def box30328_1_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram163_run0 0 0 5 7 (-134823739128203) false).map Grid.toRows)
private def box30328_1_gram163_left : Option (Grid 12) := box30328_1_gram163_leftRows.map Grid.ofRows
private theorem box30328_1_gram163_left_eq : splitChild? row30328Orientation.signs box30328_1_gram163_run0 0 0 5 7 (-134823739128203) false = box30328_1_gram163_left := by decide +kernel

private def box30328_1_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram163_run0 0 0 5 7 (-134823739128203) true).map Grid.toRows)
private def box30328_1_gram163_right : Option (Grid 12) := box30328_1_gram163_rightRows.map Grid.ofRows
private theorem box30328_1_gram163_right_eq : splitChild? row30328Orientation.signs box30328_1_gram163_run0 0 0 5 7 (-134823739128203) true = box30328_1_gram163_right := by decide +kernel

private def box30328_1_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram163_left.bind (run row30328Orientation.signs 32 0x6072b052b071a051a1b03170713072b571a5a1723172a072b2a072a03270713072b571a5a051a1b0b2a03172a072b052b071a051a1b0b2a072a03270713072b571a53172a072b052b071a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b56372b052b2a032707130312072b5a0b5b052b2a0327072b5a0b5b052b2a072a0a0b5b0a5ba75))).map Grid.toRows)
private def box30328_1_gram164_run0 : Option (Grid 12) := box30328_1_gram164_run0Rows.map Grid.ofRows
private theorem box30328_1_gram164_run0_eq : (box30328_1_gram163_left.bind (run row30328Orientation.signs 32 0x6072b052b071a051a1b03170713072b571a5a1723172a072b2a072a03270713072b571a5a051a1b0b2a03172a072b052b071a051a1b0b2a072a03270713072b571a53172a072b052b071a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b56372b052b2a032707130312072b5a0b5b052b2a0327072b5a0b5b052b2a072a0a0b5b0a5ba75)) = box30328_1_gram164_run0 := by decide +kernel

private def box30328_1_gram164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram164_run0.bind (run row30328Orientation.signs 32 0x6072b052b071a051a1b03170713072b571a5a1723172a072b2a072a03270713072b571a5a051a1b0b2a03172a072b052b071a051a1b0b2a072a03270713072b571a53172a072b052b071a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052))).map Grid.toRows)
private def box30328_1_gram164_run32 : Option (Grid 12) := box30328_1_gram164_run32Rows.map Grid.ofRows
private theorem box30328_1_gram164_run32_eq : (box30328_1_gram164_run0.bind (run row30328Orientation.signs 32 0x6072b052b071a051a1b03170713072b571a5a1723172a072b2a072a03270713072b571a5a051a1b0b2a03172a072b052b071a051a1b0b2a072a03270713072b571a53172a072b052b071a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052)) = box30328_1_gram164_run32 := by decide +kernel

private def box30328_1_gram164_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram164_run32.bind (run row30328Orientation.signs 29 0x6072b052b071a051a1b03170713072b571a5a1723172a072b2a072a03270713072b571a5a051a1b0b2a03172a072b052b071a051a1b0b2a072a0))).map Grid.toRows)
private def box30328_1_gram164_run64 : Option (Grid 12) := box30328_1_gram164_run64Rows.map Grid.ofRows
private theorem box30328_1_gram164_run64_eq : (box30328_1_gram164_run32.bind (run row30328Orientation.signs 29 0x6072b052b071a051a1b03170713072b571a5a1723172a072b2a072a03270713072b571a5a051a1b0b2a03172a072b052b071a051a1b0b2a072a0)) = box30328_1_gram164_run64 := by decide +kernel

private theorem box30328_1_gram164_run : box30328_1_gram163_left.bind (run row30328Orientation.signs 93 0x6072b052b071a051a1b03170713072b571a5a1723172a072b2a072a03270713072b571a5a051a1b0b2a03172a072b052b071a051a1b0b2a072a03270713072b571a53172a072b052b071a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b56372b052b2a032707130312072b5a0b5b052b2a0327072b5a0b5b052b2a072a0a0b5b0a5ba75) = box30328_1_gram164_run64 :=
  run_from_eq row30328Orientation.signs 32 61 0x6072b052b071a051a1b03170713072b571a5a1723172a072b2a072a03270713072b571a5a051a1b0b2a03172a072b052b071a051a1b0b2a072a03270713072b571a53172a072b052b071a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b56372b052b2a032707130312072b5a0b5b052b2a0327072b5a0b5b052b2a072a0a0b5b0a5ba75 box30328_1_gram164_run0_eq (run_from_eq row30328Orientation.signs 32 29 0x6072b052b071a051a1b03170713072b571a5a1723172a072b2a072a03270713072b571a5a051a1b0b2a03172a072b052b071a051a1b0b2a072a03270713072b571a53172a072b052b071a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052 box30328_1_gram164_run32_eq (box30328_1_gram164_run64_eq))

private def box30328_1_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram164_run64 0 0 0 5 (168530021169949) false).map Grid.toRows)
private def box30328_1_gram164_left : Option (Grid 12) := box30328_1_gram164_leftRows.map Grid.ofRows
private theorem box30328_1_gram164_left_eq : splitChild? row30328Orientation.signs box30328_1_gram164_run64 0 0 0 5 (168530021169949) false = box30328_1_gram164_left := by decide +kernel

private def box30328_1_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram164_run64 0 0 0 5 (168530021169949) true).map Grid.toRows)
private def box30328_1_gram164_right : Option (Grid 12) := box30328_1_gram164_rightRows.map Grid.ofRows
private theorem box30328_1_gram164_right_eq : splitChild? row30328Orientation.signs box30328_1_gram164_run64 0 0 0 5 (168530021169949) true = box30328_1_gram164_right := by decide +kernel

private def box30328_1_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram164_left.bind (run row30328Orientation.signs 19 0x8762873272a032a082b6a2538253a372a051a1b0867072103210827380738753215053103210))).map Grid.toRows)
private def box30328_1_gram165_run0 : Option (Grid 12) := box30328_1_gram165_run0Rows.map Grid.ofRows
private theorem box30328_1_gram165_run0_eq : (box30328_1_gram164_left.bind (run row30328Orientation.signs 19 0x8762873272a032a082b6a2538253a372a051a1b0867072103210827380738753215053103210)) = box30328_1_gram165_run0 := by decide +kernel

private theorem box30328_1_gram165_run : box30328_1_gram164_left.bind (run row30328Orientation.signs 19 0x8762873272a032a082b6a2538253a372a051a1b0867072103210827380738753215053103210) = box30328_1_gram165_run0 :=
  box30328_1_gram165_run0_eq

def box30328_1_gram165 : Tree 12 := .close 19 0x8762873272a032a082b6a2538253a372a051a1b0867072103210827380738753215053103210
private theorem box30328_1_gram165_checked : box30328_1_gram165.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram164_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram165_run (by decide +kernel)

private def box30328_1_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram164_right.bind (run row30328Orientation.signs 32 0x8562853232a082b66583a2538253a372a051a1b072a0867063706520321063b88673827380738753a253a372a0726072b052b271a051a1b072a063702150b31053103210))).map Grid.toRows)
private def box30328_1_gram166_run0 : Option (Grid 12) := box30328_1_gram166_run0Rows.map Grid.ofRows
private theorem box30328_1_gram166_run0_eq : (box30328_1_gram164_right.bind (run row30328Orientation.signs 32 0x8562853232a082b66583a2538253a372a051a1b072a0867063706520321063b88673827380738753a253a372a0726072b052b271a051a1b072a063702150b31053103210)) = box30328_1_gram166_run0 := by decide +kernel

private def box30328_1_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram166_run0.bind (run row30328Orientation.signs 2 0x85628532))).map Grid.toRows)
private def box30328_1_gram166_run32 : Option (Grid 12) := box30328_1_gram166_run32Rows.map Grid.ofRows
private theorem box30328_1_gram166_run32_eq : (box30328_1_gram166_run0.bind (run row30328Orientation.signs 2 0x85628532)) = box30328_1_gram166_run32 := by decide +kernel

private theorem box30328_1_gram166_run : box30328_1_gram164_right.bind (run row30328Orientation.signs 34 0x8562853232a082b66583a2538253a372a051a1b072a0867063706520321063b88673827380738753a253a372a0726072b052b271a051a1b072a063702150b31053103210) = box30328_1_gram166_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x8562853232a082b66583a2538253a372a051a1b072a0867063706520321063b88673827380738753a253a372a0726072b052b271a051a1b072a063702150b31053103210 box30328_1_gram166_run0_eq (box30328_1_gram166_run32_eq)

def box30328_1_gram166 : Tree 12 := .close 34 0x8562853232a082b66583a2538253a372a051a1b072a0867063706520321063b88673827380738753a253a372a0726072b052b271a051a1b072a063702150b31053103210
private theorem box30328_1_gram166_checked : box30328_1_gram166.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram164_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram166_run (by decide +kernel)

def box30328_1_gram164 : Tree 12 := .split 93 0x6072b052b071a051a1b03170713072b571a5a1723172a072b2a072a03270713072b571a5a051a1b0b2a03172a072b052b071a051a1b0b2a072a03270713072b571a53172a072b052b071a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a03270713072b5a0b571a5b0a53172b052a051a1b0b2a072a072b5a0b571a5b0a5b052a051a1b0b2a0a0b56372b052b2a032707130312072b5a0b5b052b2a0327072b5a0b5b052b2a072a0a0b5b0a5ba75 0 5 (168530021169949) box30328_1_gram165 box30328_1_gram166
private theorem box30328_1_gram164_checked : box30328_1_gram164.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram163_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram164_run box30328_1_gram164_left_eq box30328_1_gram164_right_eq box30328_1_gram165_checked box30328_1_gram166_checked

private def box30328_1_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram163_right.bind (run row30328Orientation.signs 8 0x6372327072b5b2a772a065b7a0b5ba75))).map Grid.toRows)
private def box30328_1_gram167_run0 : Option (Grid 12) := box30328_1_gram167_run0Rows.map Grid.ofRows
private theorem box30328_1_gram167_run0_eq : (box30328_1_gram163_right.bind (run row30328Orientation.signs 8 0x6372327072b5b2a772a065b7a0b5ba75)) = box30328_1_gram167_run0 := by decide +kernel

private theorem box30328_1_gram167_run : box30328_1_gram163_right.bind (run row30328Orientation.signs 8 0x6372327072b5b2a772a065b7a0b5ba75) = box30328_1_gram167_run0 :=
  box30328_1_gram167_run0_eq

private def box30328_1_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram167_run0 0 0 0 5 (168530021169949) false).map Grid.toRows)
private def box30328_1_gram167_left : Option (Grid 12) := box30328_1_gram167_leftRows.map Grid.ofRows
private theorem box30328_1_gram167_left_eq : splitChild? row30328Orientation.signs box30328_1_gram167_run0 0 0 0 5 (168530021169949) false = box30328_1_gram167_left := by decide +kernel

private def box30328_1_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram167_run0 0 0 0 5 (168530021169949) true).map Grid.toRows)
private def box30328_1_gram167_right : Option (Grid 12) := box30328_1_gram167_rightRows.map Grid.ofRows
private theorem box30328_1_gram167_right_eq : splitChild? row30328Orientation.signs box30328_1_gram167_run0 0 0 0 5 (168530021169949) true = box30328_1_gram167_right := by decide +kernel

private def box30328_1_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram167_left.bind (run row30328Orientation.signs 29 0x873232a0a0b782b6a2b572b58675b27587656572a372b052b271a05171207210a2b572b571a5a172b27132707120721072b571a5a152b2512150))).map Grid.toRows)
private def box30328_1_gram168_run0 : Option (Grid 12) := box30328_1_gram168_run0Rows.map Grid.ofRows
private theorem box30328_1_gram168_run0_eq : (box30328_1_gram167_left.bind (run row30328Orientation.signs 29 0x873232a0a0b782b6a2b572b58675b27587656572a372b052b271a05171207210a2b572b571a5a172b27132707120721072b571a5a152b2512150)) = box30328_1_gram168_run0 := by decide +kernel

private theorem box30328_1_gram168_run : box30328_1_gram167_left.bind (run row30328Orientation.signs 29 0x873232a0a0b782b6a2b572b58675b27587656572a372b052b271a05171207210a2b572b571a5a172b27132707120721072b571a5a152b2512150) = box30328_1_gram168_run0 :=
  box30328_1_gram168_run0_eq

def box30328_1_gram168 : Tree 12 := .close 29 0x873232a0a0b782b6a2b572b58675b27587656572a372b052b271a05171207210a2b572b571a5a172b27132707120721072b571a5a152b2512150
private theorem box30328_1_gram168_checked : box30328_1_gram168.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram167_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram168_run (by decide +kernel)

private def box30328_1_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram167_right.bind (run row30328Orientation.signs 32 0x652060b880b665838073865365726072b071637071305310721063b8b3a571a5867587656572a372a17231726072b052b2713270652071205310721072b571a5a17231726052b27132707120721072b571a5a152b2512150))).map Grid.toRows)
private def box30328_1_gram169_run0 : Option (Grid 12) := box30328_1_gram169_run0Rows.map Grid.ofRows
private theorem box30328_1_gram169_run0_eq : (box30328_1_gram167_right.bind (run row30328Orientation.signs 32 0x652060b880b665838073865365726072b071637071305310721063b8b3a571a5867587656572a372a17231726072b052b2713270652071205310721072b571a5a17231726052b27132707120721072b571a5a152b2512150)) = box30328_1_gram169_run0 := by decide +kernel

private def box30328_1_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram169_run0.bind (run row30328Orientation.signs 12 0x652060b880b665838073865365726072b071637071305310))).map Grid.toRows)
private def box30328_1_gram169_run32 : Option (Grid 12) := box30328_1_gram169_run32Rows.map Grid.ofRows
private theorem box30328_1_gram169_run32_eq : (box30328_1_gram169_run0.bind (run row30328Orientation.signs 12 0x652060b880b665838073865365726072b071637071305310)) = box30328_1_gram169_run32 := by decide +kernel

private theorem box30328_1_gram169_run : box30328_1_gram167_right.bind (run row30328Orientation.signs 44 0x652060b880b665838073865365726072b071637071305310721063b8b3a571a5867587656572a372a17231726072b052b2713270652071205310721072b571a5a17231726052b27132707120721072b571a5a152b2512150) = box30328_1_gram169_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x652060b880b665838073865365726072b071637071305310721063b8b3a571a5867587656572a372a17231726072b052b2713270652071205310721072b571a5a17231726052b27132707120721072b571a5a152b2512150 box30328_1_gram169_run0_eq (box30328_1_gram169_run32_eq)

def box30328_1_gram169 : Tree 12 := .close 44 0x652060b880b665838073865365726072b071637071305310721063b8b3a571a5867587656572a372a17231726072b052b2713270652071205310721072b571a5a17231726052b27132707120721072b571a5a152b2512150
private theorem box30328_1_gram169_checked : box30328_1_gram169.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram167_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram169_run (by decide +kernel)

def box30328_1_gram167 : Tree 12 := .split 8 0x6372327072b5b2a772a065b7a0b5ba75 0 5 (168530021169949) box30328_1_gram168 box30328_1_gram169
private theorem box30328_1_gram167_checked : box30328_1_gram167.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram163_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram167_run box30328_1_gram167_left_eq box30328_1_gram167_right_eq box30328_1_gram168_checked box30328_1_gram169_checked

def box30328_1_gram163 : Tree 12 := .split 1 0xa073 5 7 (-134823739128203) box30328_1_gram164 box30328_1_gram167
private theorem box30328_1_gram163_checked : box30328_1_gram163.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram159_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram163_run box30328_1_gram163_left_eq box30328_1_gram163_right_eq box30328_1_gram164_checked box30328_1_gram167_checked

def box30328_1_gram159 : Tree 12 := .split 6 0xa05172b5a152b052b2512150 0 7 (85399659460456) box30328_1_gram160 box30328_1_gram163
theorem box30328_1_gram159_checked : box30328_1_gram159.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram158_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram159_run box30328_1_gram159_left_eq box30328_1_gram159_right_eq box30328_1_gram160_checked box30328_1_gram163_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
