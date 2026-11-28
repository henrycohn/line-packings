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
private theorem box30328_1_gram127_run : box30328_1_gram126_left.bind (run row30328Orientation.signs 0 0x0) = box30328_1_gram126_left :=
  run_from_zero row30328Orientation.signs 0 box30328_1_gram126_left

private def box30328_1_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram126_left 0 0 5 7 (-157934932433951) false).map Grid.toRows)
private def box30328_1_gram127_left : Option (Grid 12) := box30328_1_gram127_leftRows.map Grid.ofRows
private theorem box30328_1_gram127_left_eq : splitChild? row30328Orientation.signs box30328_1_gram126_left 0 0 5 7 (-157934932433951) false = box30328_1_gram127_left := by decide +kernel

private def box30328_1_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram126_left 0 0 5 7 (-157934932433951) true).map Grid.toRows)
private def box30328_1_gram127_right : Option (Grid 12) := box30328_1_gram127_rightRows.map Grid.ofRows
private theorem box30328_1_gram127_right_eq : splitChild? row30328Orientation.signs box30328_1_gram126_left 0 0 5 7 (-157934932433951) true = box30328_1_gram127_right := by decide +kernel

private def box30328_1_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram127_left.bind (run row30328Orientation.signs 6 0x6120607272b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_1_gram128_run0 : Option (Grid 12) := box30328_1_gram128_run0Rows.map Grid.ofRows
private theorem box30328_1_gram128_run0_eq : (box30328_1_gram127_left.bind (run row30328Orientation.signs 6 0x6120607272b5a1b5b2a5ba75)) = box30328_1_gram128_run0 := by decide +kernel

private theorem box30328_1_gram128_run : box30328_1_gram127_left.bind (run row30328Orientation.signs 6 0x6120607272b5a1b5b2a5ba75) = box30328_1_gram128_run0 :=
  box30328_1_gram128_run0_eq

private def box30328_1_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram128_run0 0 0 0 5 (180405787128448) false).map Grid.toRows)
private def box30328_1_gram128_left : Option (Grid 12) := box30328_1_gram128_leftRows.map Grid.ofRows
private theorem box30328_1_gram128_left_eq : splitChild? row30328Orientation.signs box30328_1_gram128_run0 0 0 0 5 (180405787128448) false = box30328_1_gram128_left := by decide +kernel

private def box30328_1_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram128_run0 0 0 0 5 (180405787128448) true).map Grid.toRows)
private def box30328_1_gram128_right : Option (Grid 12) := box30328_1_gram128_rightRows.map Grid.ofRows
private theorem box30328_1_gram128_right_eq : splitChild? row30328Orientation.signs box30328_1_gram128_run0 0 0 0 5 (180405787128448) true = box30328_1_gram128_right := by decide +kernel

private def box30328_1_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram128_left.bind (run row30328Orientation.signs 32 0x641064a961a940a990a79176907697a2a67291726172a0726072a2b1a0b1a451a6b076b0a1b071b097a0b2a072a0ba70a270b17021ba61a992a671a590a270a2a6729172a0726072b052b271b071a051ba21a1b071b072a0ba70a670712092a672b571a5b0a597a2a0726072b052b271a051a1b072a0a670712092a672b571a5b0a5a0726072b052b271a051a1b072a0712072b5a072b052b271a051a1b072a0712072b5a072b052b271a05172a0712072b5a0b571a5b0a5a1b2b052b2a1a05140512150))).map Grid.toRows)
private def box30328_1_gram129_run0 : Option (Grid 12) := box30328_1_gram129_run0Rows.map Grid.ofRows
private theorem box30328_1_gram129_run0_eq : (box30328_1_gram128_left.bind (run row30328Orientation.signs 32 0x641064a961a940a990a79176907697a2a67291726172a0726072a2b1a0b1a451a6b076b0a1b071b097a0b2a072a0ba70a270b17021ba61a992a671a590a270a2a6729172a0726072b052b271b071a051ba21a1b071b072a0ba70a670712092a672b571a5b0a597a2a0726072b052b271a051a1b072a0a670712092a672b571a5b0a5a0726072b052b271a051a1b072a0712072b5a072b052b271a051a1b072a0712072b5a072b052b271a05172a0712072b5a0b571a5b0a5a1b2b052b2a1a05140512150)) = box30328_1_gram129_run0 := by decide +kernel

private def box30328_1_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram129_run0.bind (run row30328Orientation.signs 32 0x641064a961a940a990a79176907697a2a67291726172a0726072a2b1a0b1a451a6b076b0a1b071b097a0b2a072a0ba70a270b17021ba61a992a671a590a270a2a6729172a0726072b052b271b071a051ba21a1b071b072a0ba70a670712092a672b571a5b0a597a2a0726072b052b271a051a1b072a0a670712092a672b571a5b0a5a072))).map Grid.toRows)
private def box30328_1_gram129_run32 : Option (Grid 12) := box30328_1_gram129_run32Rows.map Grid.ofRows
private theorem box30328_1_gram129_run32_eq : (box30328_1_gram129_run0.bind (run row30328Orientation.signs 32 0x641064a961a940a990a79176907697a2a67291726172a0726072a2b1a0b1a451a6b076b0a1b071b097a0b2a072a0ba70a270b17021ba61a992a671a590a270a2a6729172a0726072b052b271b071a051ba21a1b071b072a0ba70a670712092a672b571a5b0a597a2a0726072b052b271a051a1b072a0a670712092a672b571a5b0a5a072)) = box30328_1_gram129_run32 := by decide +kernel

private def box30328_1_gram129_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram129_run32.bind (run row30328Orientation.signs 32 0x641064a961a940a990a79176907697a2a67291726172a0726072a2b1a0b1a451a6b076b0a1b071b097a0b2a072a0ba70a270b17021ba61a992a671a590a270a2a6729172))).map Grid.toRows)
private def box30328_1_gram129_run64 : Option (Grid 12) := box30328_1_gram129_run64Rows.map Grid.ofRows
private theorem box30328_1_gram129_run64_eq : (box30328_1_gram129_run32.bind (run row30328Orientation.signs 32 0x641064a961a940a990a79176907697a2a67291726172a0726072a2b1a0b1a451a6b076b0a1b071b097a0b2a072a0ba70a270b17021ba61a992a671a590a270a2a6729172)) = box30328_1_gram129_run64 := by decide +kernel

private def box30328_1_gram129_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram129_run64.bind (run row30328Orientation.signs 2 0x641064a9))).map Grid.toRows)
private def box30328_1_gram129_run96 : Option (Grid 12) := box30328_1_gram129_run96Rows.map Grid.ofRows
private theorem box30328_1_gram129_run96_eq : (box30328_1_gram129_run64.bind (run row30328Orientation.signs 2 0x641064a9)) = box30328_1_gram129_run96 := by decide +kernel

private theorem box30328_1_gram129_run : box30328_1_gram128_left.bind (run row30328Orientation.signs 98 0x641064a961a940a990a79176907697a2a67291726172a0726072a2b1a0b1a451a6b076b0a1b071b097a0b2a072a0ba70a270b17021ba61a992a671a590a270a2a6729172a0726072b052b271b071a051ba21a1b071b072a0ba70a670712092a672b571a5b0a597a2a0726072b052b271a051a1b072a0a670712092a672b571a5b0a5a0726072b052b271a051a1b072a0712072b5a072b052b271a051a1b072a0712072b5a072b052b271a05172a0712072b5a0b571a5b0a5a1b2b052b2a1a05140512150) = box30328_1_gram129_run96 :=
  run_from_eq row30328Orientation.signs 32 66 0x641064a961a940a990a79176907697a2a67291726172a0726072a2b1a0b1a451a6b076b0a1b071b097a0b2a072a0ba70a270b17021ba61a992a671a590a270a2a6729172a0726072b052b271b071a051ba21a1b071b072a0ba70a670712092a672b571a5b0a597a2a0726072b052b271a051a1b072a0a670712092a672b571a5b0a5a0726072b052b271a051a1b072a0712072b5a072b052b271a051a1b072a0712072b5a072b052b271a05172a0712072b5a0b571a5b0a5a1b2b052b2a1a05140512150 box30328_1_gram129_run0_eq (run_from_eq row30328Orientation.signs 32 34 0x641064a961a940a990a79176907697a2a67291726172a0726072a2b1a0b1a451a6b076b0a1b071b097a0b2a072a0ba70a270b17021ba61a992a671a590a270a2a6729172a0726072b052b271b071a051ba21a1b071b072a0ba70a670712092a672b571a5b0a597a2a0726072b052b271a051a1b072a0a670712092a672b571a5b0a5a072 box30328_1_gram129_run32_eq (run_from_eq row30328Orientation.signs 32 2 0x641064a961a940a990a79176907697a2a67291726172a0726072a2b1a0b1a451a6b076b0a1b071b097a0b2a072a0ba70a270b17021ba61a992a671a590a270a2a6729172 box30328_1_gram129_run64_eq (box30328_1_gram129_run96_eq)))

def box30328_1_gram129 : Tree 12 := .close 98 0x641064a961a940a990a79176907697a2a67291726172a0726072a2b1a0b1a451a6b076b0a1b071b097a0b2a072a0ba70a270b17021ba61a992a671a590a270a2a6729172a0726072b052b271b071a051ba21a1b071b072a0ba70a670712092a672b571a5b0a597a2a0726072b052b271a051a1b072a0a670712092a672b571a5b0a5a0726072b052b271a051a1b072a0712072b5a072b052b271a051a1b072a0712072b5a072b052b271a05172a0712072b5a0b571a5b0a5a1b2b052b2a1a05140512150
private theorem box30328_1_gram129_checked : box30328_1_gram129.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram128_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram129_run (by decide +kernel)

private def box30328_1_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram128_right.bind (run row30328Orientation.signs 16 0xa05192a672b5a0b571a5b0a5a1b2a672b2a1a05172b5a1b2b052b2a1ba212150))).map Grid.toRows)
private def box30328_1_gram130_run0 : Option (Grid 12) := box30328_1_gram130_run0Rows.map Grid.ofRows
private theorem box30328_1_gram130_run0_eq : (box30328_1_gram128_right.bind (run row30328Orientation.signs 16 0xa05192a672b5a0b571a5b0a5a1b2a672b2a1a05172b5a1b2b052b2a1ba212150)) = box30328_1_gram130_run0 := by decide +kernel

private theorem box30328_1_gram130_run : box30328_1_gram128_right.bind (run row30328Orientation.signs 16 0xa05192a672b5a0b571a5b0a5a1b2a672b2a1a05172b5a1b2b052b2a1ba212150) = box30328_1_gram130_run0 :=
  box30328_1_gram130_run0_eq

private def box30328_1_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram130_run0 0 0 0 7 (37896595626460) false).map Grid.toRows)
private def box30328_1_gram130_left : Option (Grid 12) := box30328_1_gram130_leftRows.map Grid.ofRows
private theorem box30328_1_gram130_left_eq : splitChild? row30328Orientation.signs box30328_1_gram130_run0 0 0 0 7 (37896595626460) false = box30328_1_gram130_left := by decide +kernel

private def box30328_1_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram130_run0 0 0 0 7 (37896595626460) true).map Grid.toRows)
private def box30328_1_gram130_right : Option (Grid 12) := box30328_1_gram130_rightRows.map Grid.ofRows
private theorem box30328_1_gram130_right_eq : splitChild? row30328Orientation.signs box30328_1_gram130_run0 0 0 0 7 (37896595626460) true = box30328_1_gram130_right := by decide +kernel

private def box30328_1_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram130_left.bind (run row30328Orientation.signs 32 0x10b7b1a271a2b0a2a2b172b1b271a051a1b071b072a0ba70b170217072b571a2a072b052b271b071a051a1b072a0ba7021707120b0a772b571a5a072b052b271a051a1b072a0712072b571a5b0a5a072b052b271a051a1b0712072b571a2a072b052b27172a07120))).map Grid.toRows)
private def box30328_1_gram131_run0 : Option (Grid 12) := box30328_1_gram131_run0Rows.map Grid.ofRows
private theorem box30328_1_gram131_run0_eq : (box30328_1_gram130_left.bind (run row30328Orientation.signs 32 0x10b7b1a271a2b0a2a2b172b1b271a051a1b071b072a0ba70b170217072b571a2a072b052b271b071a051a1b072a0ba7021707120b0a772b571a5a072b052b271a051a1b072a0712072b571a5b0a5a072b052b271a051a1b0712072b571a2a072b052b27172a07120)) = box30328_1_gram131_run0 := by decide +kernel

private def box30328_1_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram131_run0.bind (run row30328Orientation.signs 20 0x10b7b1a271a2b0a2a2b172b1b271a051a1b071b072a0ba70b170217072b571a2a072b052b271b071))).map Grid.toRows)
private def box30328_1_gram131_run32 : Option (Grid 12) := box30328_1_gram131_run32Rows.map Grid.ofRows
private theorem box30328_1_gram131_run32_eq : (box30328_1_gram131_run0.bind (run row30328Orientation.signs 20 0x10b7b1a271a2b0a2a2b172b1b271a051a1b071b072a0ba70b170217072b571a2a072b052b271b071)) = box30328_1_gram131_run32 := by decide +kernel

private theorem box30328_1_gram131_run : box30328_1_gram130_left.bind (run row30328Orientation.signs 52 0x10b7b1a271a2b0a2a2b172b1b271a051a1b071b072a0ba70b170217072b571a2a072b052b271b071a051a1b072a0ba7021707120b0a772b571a5a072b052b271a051a1b072a0712072b571a5b0a5a072b052b271a051a1b0712072b571a2a072b052b27172a07120) = box30328_1_gram131_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x10b7b1a271a2b0a2a2b172b1b271a051a1b071b072a0ba70b170217072b571a2a072b052b271b071a051a1b072a0ba7021707120b0a772b571a5a072b052b271a051a1b072a0712072b571a5b0a5a072b052b271a051a1b0712072b571a2a072b052b27172a07120 box30328_1_gram131_run0_eq (box30328_1_gram131_run32_eq)

def box30328_1_gram131 : Tree 12 := .close 52 0x10b7b1a271a2b0a2a2b172b1b271a051a1b071b072a0ba70b170217072b571a2a072b052b271b071a051a1b072a0ba7021707120b0a772b571a5a072b052b271a051a1b072a0712072b571a5b0a5a072b052b271a051a1b0712072b571a2a072b052b27172a07120
private theorem box30328_1_gram131_checked : box30328_1_gram131.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram130_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram131_run (by decide +kernel)

private theorem box30328_1_gram132_run : box30328_1_gram130_right.bind (run row30328Orientation.signs 0 0x0) = box30328_1_gram130_right :=
  run_from_zero row30328Orientation.signs 0 box30328_1_gram130_right

private def box30328_1_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram130_right 0 0 5 7 (-181046125739699) false).map Grid.toRows)
private def box30328_1_gram132_left : Option (Grid 12) := box30328_1_gram132_leftRows.map Grid.ofRows
private theorem box30328_1_gram132_left_eq : splitChild? row30328Orientation.signs box30328_1_gram130_right 0 0 5 7 (-181046125739699) false = box30328_1_gram132_left := by decide +kernel

private def box30328_1_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram130_right 0 0 5 7 (-181046125739699) true).map Grid.toRows)
private def box30328_1_gram132_right : Option (Grid 12) := box30328_1_gram132_rightRows.map Grid.ofRows
private theorem box30328_1_gram132_right_eq : splitChild? row30328Orientation.signs box30328_1_gram130_right 0 0 5 7 (-181046125739699) true = box30328_1_gram132_right := by decide +kernel

private def box30328_1_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram132_left.bind (run row30328Orientation.signs 32 0x726176b072a061a9a0b571a2b0a2a672a172917261726072a2b172b1a0b1b271b071a6b0a1b071b0721021ba92a671a597a2b1a2b0a2a672a172a0726072a2b1a0b1b271b071ba21a1b07120721021ba72b5a0b571a5b0a5ba75a172b05272b1b27172507150))).map Grid.toRows)
private def box30328_1_gram133_run0 : Option (Grid 12) := box30328_1_gram133_run0Rows.map Grid.ofRows
private theorem box30328_1_gram133_run0_eq : (box30328_1_gram132_left.bind (run row30328Orientation.signs 32 0x726176b072a061a9a0b571a2b0a2a672a172917261726072a2b172b1a0b1b271b071a6b0a1b071b0721021ba92a671a597a2b1a2b0a2a672a172a0726072a2b1a0b1b271b071ba21a1b07120721021ba72b5a0b571a5b0a5ba75a172b05272b1b27172507150)) = box30328_1_gram133_run0 := by decide +kernel

private def box30328_1_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram133_run0.bind (run row30328Orientation.signs 19 0x726176b072a061a9a0b571a2b0a2a672a172917261726072a2b172b1a0b1b271b071a6b0a1b0))).map Grid.toRows)
private def box30328_1_gram133_run32 : Option (Grid 12) := box30328_1_gram133_run32Rows.map Grid.ofRows
private theorem box30328_1_gram133_run32_eq : (box30328_1_gram133_run0.bind (run row30328Orientation.signs 19 0x726176b072a061a9a0b571a2b0a2a672a172917261726072a2b172b1a0b1b271b071a6b0a1b0)) = box30328_1_gram133_run32 := by decide +kernel

private theorem box30328_1_gram133_run : box30328_1_gram132_left.bind (run row30328Orientation.signs 51 0x726176b072a061a9a0b571a2b0a2a672a172917261726072a2b172b1a0b1b271b071a6b0a1b071b0721021ba92a671a597a2b1a2b0a2a672a172a0726072a2b1a0b1b271b071ba21a1b07120721021ba72b5a0b571a5b0a5ba75a172b05272b1b27172507150) = box30328_1_gram133_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x726176b072a061a9a0b571a2b0a2a672a172917261726072a2b172b1a0b1b271b071a6b0a1b071b0721021ba92a671a597a2b1a2b0a2a672a172a0726072a2b1a0b1b271b071ba21a1b07120721021ba72b5a0b571a5b0a5ba75a172b05272b1b27172507150 box30328_1_gram133_run0_eq (box30328_1_gram133_run32_eq)

def box30328_1_gram133 : Tree 12 := .close 51 0x726176b072a061a9a0b571a2b0a2a672a172917261726072a2b172b1a0b1b271b071a6b0a1b071b0721021ba92a671a597a2b1a2b0a2a672a172a0726072a2b1a0b1b271b071ba21a1b07120721021ba72b5a0b571a5b0a5ba75a172b05272b1b27172507150
private theorem box30328_1_gram133_checked : box30328_1_gram133.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram132_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram133_run (by decide +kernel)

private def box30328_1_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram132_right.bind (run row30328Orientation.signs 32 0x907697a260729062927160717261762121707160721021ba61a99276a2b597a271a2a672a1729172617260727152a2b1b2717251ba21a1b02170712021ba92a672b571a597a2a672a172a072b052b271b071a051ba217120721021ba72b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_1_gram134_run0 : Option (Grid 12) := box30328_1_gram134_run0Rows.map Grid.ofRows
private theorem box30328_1_gram134_run0_eq : (box30328_1_gram132_right.bind (run row30328Orientation.signs 32 0x907697a260729062927160717261762121707160721021ba61a99276a2b597a271a2a672a1729172617260727152a2b1b2717251ba21a1b02170712021ba92a672b571a597a2a672a172a072b052b271b071a051ba217120721021ba72b5a1b5b2a571a5ba75)) = box30328_1_gram134_run0 := by decide +kernel

private def box30328_1_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram134_run0.bind (run row30328Orientation.signs 19 0x907697a260729062927160717261762121707160721021ba61a99276a2b597a271a2a672a172))).map Grid.toRows)
private def box30328_1_gram134_run32 : Option (Grid 12) := box30328_1_gram134_run32Rows.map Grid.ofRows
private theorem box30328_1_gram134_run32_eq : (box30328_1_gram134_run0.bind (run row30328Orientation.signs 19 0x907697a260729062927160717261762121707160721021ba61a99276a2b597a271a2a672a172)) = box30328_1_gram134_run32 := by decide +kernel

private theorem box30328_1_gram134_run : box30328_1_gram132_right.bind (run row30328Orientation.signs 51 0x907697a260729062927160717261762121707160721021ba61a99276a2b597a271a2a672a1729172617260727152a2b1b2717251ba21a1b02170712021ba92a672b571a597a2a672a172a072b052b271b071a051ba217120721021ba72b5a1b5b2a571a5ba75) = box30328_1_gram134_run32 :=
  run_from_eq row30328Orientation.signs 32 19 0x907697a260729062927160717261762121707160721021ba61a99276a2b597a271a2a672a1729172617260727152a2b1b2717251ba21a1b02170712021ba92a672b571a597a2a672a172a072b052b271b071a051ba217120721021ba72b5a1b5b2a571a5ba75 box30328_1_gram134_run0_eq (box30328_1_gram134_run32_eq)

def box30328_1_gram134 : Tree 12 := .close 51 0x907697a260729062927160717261762121707160721021ba61a99276a2b597a271a2a672a1729172617260727152a2b1b2717251ba21a1b02170712021ba92a672b571a597a2a672a172a072b052b271b071a051ba217120721021ba72b5a1b5b2a571a5ba75
private theorem box30328_1_gram134_checked : box30328_1_gram134.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram132_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram134_run (by decide +kernel)

def box30328_1_gram132 : Tree 12 := .split 0 0x0 5 7 (-181046125739699) box30328_1_gram133 box30328_1_gram134
private theorem box30328_1_gram132_checked : box30328_1_gram132.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram130_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram132_run box30328_1_gram132_left_eq box30328_1_gram132_right_eq box30328_1_gram133_checked box30328_1_gram134_checked

def box30328_1_gram130 : Tree 12 := .split 16 0xa05192a672b5a0b571a5b0a5a1b2a672b2a1a05172b5a1b2b052b2a1ba212150 0 7 (37896595626460) box30328_1_gram131 box30328_1_gram132
private theorem box30328_1_gram130_checked : box30328_1_gram130.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram128_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram130_run box30328_1_gram130_left_eq box30328_1_gram130_right_eq box30328_1_gram131_checked box30328_1_gram132_checked

def box30328_1_gram128 : Tree 12 := .split 6 0x6120607272b5a1b5b2a5ba75 0 5 (180405787128448) box30328_1_gram129 box30328_1_gram130
private theorem box30328_1_gram128_checked : box30328_1_gram128.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram127_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram128_run box30328_1_gram128_left_eq box30328_1_gram128_right_eq box30328_1_gram129_checked box30328_1_gram130_checked

private def box30328_1_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram127_right.bind (run row30328Orientation.signs 2 0x72a5ba75))).map Grid.toRows)
private def box30328_1_gram135_run0 : Option (Grid 12) := box30328_1_gram135_run0Rows.map Grid.ofRows
private theorem box30328_1_gram135_run0_eq : (box30328_1_gram127_right.bind (run row30328Orientation.signs 2 0x72a5ba75)) = box30328_1_gram135_run0 := by decide +kernel

private theorem box30328_1_gram135_run : box30328_1_gram127_right.bind (run row30328Orientation.signs 2 0x72a5ba75) = box30328_1_gram135_run0 :=
  box30328_1_gram135_run0_eq

private def box30328_1_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram135_run0 0 0 0 5 (180405787128448) false).map Grid.toRows)
private def box30328_1_gram135_left : Option (Grid 12) := box30328_1_gram135_leftRows.map Grid.ofRows
private theorem box30328_1_gram135_left_eq : splitChild? row30328Orientation.signs box30328_1_gram135_run0 0 0 0 5 (180405787128448) false = box30328_1_gram135_left := by decide +kernel

private def box30328_1_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram135_run0 0 0 0 5 (180405787128448) true).map Grid.toRows)
private def box30328_1_gram135_right : Option (Grid 12) := box30328_1_gram135_rightRows.map Grid.ofRows
private theorem box30328_1_gram135_right_eq : splitChild? row30328Orientation.signs box30328_1_gram135_run0 0 0 0 5 (180405787128448) true = box30328_1_gram135_right := by decide +kernel

private def box30328_1_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram135_left.bind (run row30328Orientation.signs 26 0xb1707150751070b571a5a172b052b271b07171207210b0a772b571a5a172b271a05172a0a1b7a051712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_1_gram136_run0 : Option (Grid 12) := box30328_1_gram136_run0Rows.map Grid.ofRows
private theorem box30328_1_gram136_run0_eq : (box30328_1_gram135_left.bind (run row30328Orientation.signs 26 0xb1707150751070b571a5a172b052b271b07171207210b0a772b571a5a172b271a05172a0a1b7a051712072b571a5a152b2512150)) = box30328_1_gram136_run0 := by decide +kernel

private theorem box30328_1_gram136_run : box30328_1_gram135_left.bind (run row30328Orientation.signs 26 0xb1707150751070b571a5a172b052b271b07171207210b0a772b571a5a172b271a05172a0a1b7a051712072b571a5a152b2512150) = box30328_1_gram136_run0 :=
  box30328_1_gram136_run0_eq

def box30328_1_gram136 : Tree 12 := .close 26 0xb1707150751070b571a5a172b052b271b07171207210b0a772b571a5a172b271a05172a0a1b7a051712072b571a5a152b2512150
private theorem box30328_1_gram136_checked : box30328_1_gram136.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram135_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram136_run (by decide +kernel)

private def box30328_1_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram135_right.bind (run row30328Orientation.signs 8 0x72a0a051612072b571a5a152b2512150))).map Grid.toRows)
private def box30328_1_gram137_run0 : Option (Grid 12) := box30328_1_gram137_run0Rows.map Grid.ofRows
private theorem box30328_1_gram137_run0_eq : (box30328_1_gram135_right.bind (run row30328Orientation.signs 8 0x72a0a051612072b571a5a152b2512150)) = box30328_1_gram137_run0 := by decide +kernel

private theorem box30328_1_gram137_run : box30328_1_gram135_right.bind (run row30328Orientation.signs 8 0x72a0a051612072b571a5a152b2512150) = box30328_1_gram137_run0 :=
  box30328_1_gram137_run0_eq

private def box30328_1_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram137_run0 0 0 0 7 (37896595626460) false).map Grid.toRows)
private def box30328_1_gram137_left : Option (Grid 12) := box30328_1_gram137_leftRows.map Grid.ofRows
private theorem box30328_1_gram137_left_eq : splitChild? row30328Orientation.signs box30328_1_gram137_run0 0 0 0 7 (37896595626460) false = box30328_1_gram137_left := by decide +kernel

private def box30328_1_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram137_run0 0 0 0 7 (37896595626460) true).map Grid.toRows)
private def box30328_1_gram137_right : Option (Grid 12) := box30328_1_gram137_rightRows.map Grid.ofRows
private theorem box30328_1_gram137_right_eq : splitChild? row30328Orientation.signs box30328_1_gram137_run0 0 0 0 7 (37896595626460) true = box30328_1_gram137_right := by decide +kernel

private def box30328_1_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram137_left.bind (run row30328Orientation.signs 18 0x10a5a07272b1502171b0217071207210b0a772b571a5a172b052b271ba2172a021707120))).map Grid.toRows)
private def box30328_1_gram138_run0 : Option (Grid 12) := box30328_1_gram138_run0Rows.map Grid.ofRows
private theorem box30328_1_gram138_run0_eq : (box30328_1_gram137_left.bind (run row30328Orientation.signs 18 0x10a5a07272b1502171b0217071207210b0a772b571a5a172b052b271ba2172a021707120)) = box30328_1_gram138_run0 := by decide +kernel

private theorem box30328_1_gram138_run : box30328_1_gram137_left.bind (run row30328Orientation.signs 18 0x10a5a07272b1502171b0217071207210b0a772b571a5a172b052b271ba2172a021707120) = box30328_1_gram138_run0 :=
  box30328_1_gram138_run0_eq

def box30328_1_gram138 : Tree 12 := .close 18 0x10a5a07272b1502171b0217071207210b0a772b571a5a172b052b271ba2172a021707120
private theorem box30328_1_gram138_checked : box30328_1_gram138.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram137_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram138_run (by decide +kernel)

private theorem box30328_1_gram139_run : box30328_1_gram137_right.bind (run row30328Orientation.signs 0 0x0) = box30328_1_gram137_right :=
  run_from_zero row30328Orientation.signs 0 box30328_1_gram137_right

private def box30328_1_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram137_right 0 0 5 7 (-134823739128203) false).map Grid.toRows)
private def box30328_1_gram139_left : Option (Grid 12) := box30328_1_gram139_leftRows.map Grid.ofRows
private theorem box30328_1_gram139_left_eq : splitChild? row30328Orientation.signs box30328_1_gram137_right 0 0 5 7 (-134823739128203) false = box30328_1_gram139_left := by decide +kernel

private def box30328_1_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram137_right 0 0 5 7 (-134823739128203) true).map Grid.toRows)
private def box30328_1_gram139_right : Option (Grid 12) := box30328_1_gram139_rightRows.map Grid.ofRows
private theorem box30328_1_gram139_right_eq : splitChild? row30328Orientation.signs box30328_1_gram137_right 0 0 5 7 (-134823739128203) true = box30328_1_gram139_right := by decide +kernel

private def box30328_1_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram139_left.bind (run row30328Orientation.signs 32 0x61a9a672a17291726172a2b1b2717251a1b071b0217072b571a597a2a172a072b052b271b071a051a1b072a02170712092a672b571a5a1b2a672a072b052b2a1b0717251a051217072b571a5a1b2b2a12170712072b571a5b0a5ba75))).map Grid.toRows)
private def box30328_1_gram140_run0 : Option (Grid 12) := box30328_1_gram140_run0Rows.map Grid.ofRows
private theorem box30328_1_gram140_run0_eq : (box30328_1_gram139_left.bind (run row30328Orientation.signs 32 0x61a9a672a17291726172a2b1b2717251a1b071b0217072b571a597a2a172a072b052b271b071a051a1b072a02170712092a672b571a5a1b2a672a072b052b2a1b0717251a051217072b571a5a1b2b2a12170712072b571a5b0a5ba75)) = box30328_1_gram140_run0 := by decide +kernel

private def box30328_1_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram140_run0.bind (run row30328Orientation.signs 14 0x61a9a672a17291726172a2b1b2717251a1b071b0217072b571a597a2))).map Grid.toRows)
private def box30328_1_gram140_run32 : Option (Grid 12) := box30328_1_gram140_run32Rows.map Grid.ofRows
private theorem box30328_1_gram140_run32_eq : (box30328_1_gram140_run0.bind (run row30328Orientation.signs 14 0x61a9a672a17291726172a2b1b2717251a1b071b0217072b571a597a2)) = box30328_1_gram140_run32 := by decide +kernel

private theorem box30328_1_gram140_run : box30328_1_gram139_left.bind (run row30328Orientation.signs 46 0x61a9a672a17291726172a2b1b2717251a1b071b0217072b571a597a2a172a072b052b271b071a051a1b072a02170712092a672b571a5a1b2a672a072b052b2a1b0717251a051217072b571a5a1b2b2a12170712072b571a5b0a5ba75) = box30328_1_gram140_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x61a9a672a17291726172a2b1b2717251a1b071b0217072b571a597a2a172a072b052b271b071a051a1b072a02170712092a672b571a5a1b2a672a072b052b2a1b0717251a051217072b571a5a1b2b2a12170712072b571a5b0a5ba75 box30328_1_gram140_run0_eq (box30328_1_gram140_run32_eq)

def box30328_1_gram140 : Tree 12 := .close 46 0x61a9a672a17291726172a2b1b2717251a1b071b0217072b571a597a2a172a072b052b271b071a051a1b072a02170712092a672b571a5a1b2a672a072b052b2a1b0717251a051217072b571a5a1b2b2a12170712072b571a5b0a5ba75
private theorem box30328_1_gram140_checked : box30328_1_gram140.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram139_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram140_run (by decide +kernel)

private def box30328_1_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram139_right.bind (run row30328Orientation.signs 17 0x5021217072507150712072b571a5a152b251217072b571a5a152b251217072b571a5))).map Grid.toRows)
private def box30328_1_gram141_run0 : Option (Grid 12) := box30328_1_gram141_run0Rows.map Grid.ofRows
private theorem box30328_1_gram141_run0_eq : (box30328_1_gram139_right.bind (run row30328Orientation.signs 17 0x5021217072507150712072b571a5a152b251217072b571a5a152b251217072b571a5)) = box30328_1_gram141_run0 := by decide +kernel

private theorem box30328_1_gram141_run : box30328_1_gram139_right.bind (run row30328Orientation.signs 17 0x5021217072507150712072b571a5a152b251217072b571a5a152b251217072b571a5) = box30328_1_gram141_run0 :=
  box30328_1_gram141_run0_eq

def box30328_1_gram141 : Tree 12 := .close 17 0x5021217072507150712072b571a5a152b251217072b571a5a152b251217072b571a5
private theorem box30328_1_gram141_checked : box30328_1_gram141.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram139_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram141_run (by decide +kernel)

def box30328_1_gram139 : Tree 12 := .split 0 0x0 5 7 (-134823739128203) box30328_1_gram140 box30328_1_gram141
private theorem box30328_1_gram139_checked : box30328_1_gram139.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram137_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram139_run box30328_1_gram139_left_eq box30328_1_gram139_right_eq box30328_1_gram140_checked box30328_1_gram141_checked

def box30328_1_gram137 : Tree 12 := .split 8 0x72a0a051612072b571a5a152b2512150 0 7 (37896595626460) box30328_1_gram138 box30328_1_gram139
private theorem box30328_1_gram137_checked : box30328_1_gram137.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram135_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram137_run box30328_1_gram137_left_eq box30328_1_gram137_right_eq box30328_1_gram138_checked box30328_1_gram139_checked

def box30328_1_gram135 : Tree 12 := .split 2 0x72a5ba75 0 5 (180405787128448) box30328_1_gram136 box30328_1_gram137
private theorem box30328_1_gram135_checked : box30328_1_gram135.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram127_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram135_run box30328_1_gram135_left_eq box30328_1_gram135_right_eq box30328_1_gram136_checked box30328_1_gram137_checked

def box30328_1_gram127 : Tree 12 := .split 0 0x0 5 7 (-157934932433951) box30328_1_gram128 box30328_1_gram135
theorem box30328_1_gram127_checked : box30328_1_gram127.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram126_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram127_run box30328_1_gram127_left_eq box30328_1_gram127_right_eq box30328_1_gram128_checked box30328_1_gram135_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
