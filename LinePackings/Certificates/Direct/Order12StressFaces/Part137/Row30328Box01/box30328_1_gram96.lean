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
private def box30328_1_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram95_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_1_gram96_run0 : Option (Grid 12) := box30328_1_gram96_run0Rows.map Grid.ofRows
private theorem box30328_1_gram96_run0_eq : (box30328_1_gram95_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_1_gram96_run0 := by decide +kernel

private theorem box30328_1_gram96_run : box30328_1_gram95_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_1_gram96_run0 :=
  box30328_1_gram96_run0_eq

private def box30328_1_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram96_run0 0 0 0 5 (132902723294452) false).map Grid.toRows)
private def box30328_1_gram96_left : Option (Grid 12) := box30328_1_gram96_leftRows.map Grid.ofRows
private theorem box30328_1_gram96_left_eq : splitChild? row30328Orientation.signs box30328_1_gram96_run0 0 0 0 5 (132902723294452) false = box30328_1_gram96_left := by decide +kernel

private def box30328_1_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram96_run0 0 0 0 5 (132902723294452) true).map Grid.toRows)
private def box30328_1_gram96_right : Option (Grid 12) := box30328_1_gram96_rightRows.map Grid.ofRows
private theorem box30328_1_gram96_right_eq : splitChild? row30328Orientation.signs box30328_1_gram96_run0 0 0 0 5 (132902723294452) true = box30328_1_gram96_right := by decide +kernel

private def box30328_1_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram96_left.bind (run row30328Orientation.signs 6 0x31204210a0b5b052a0512150))).map Grid.toRows)
private def box30328_1_gram97_run0 : Option (Grid 12) := box30328_1_gram97_run0Rows.map Grid.ofRows
private theorem box30328_1_gram97_run0_eq : (box30328_1_gram96_left.bind (run row30328Orientation.signs 6 0x31204210a0b5b052a0512150)) = box30328_1_gram97_run0 := by decide +kernel

private theorem box30328_1_gram97_run : box30328_1_gram96_left.bind (run row30328Orientation.signs 6 0x31204210a0b5b052a0512150) = box30328_1_gram97_run0 :=
  box30328_1_gram97_run0_eq

private def box30328_1_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram97_run0 0 0 0 7 (85399659460456) false).map Grid.toRows)
private def box30328_1_gram97_left : Option (Grid 12) := box30328_1_gram97_leftRows.map Grid.ofRows
private theorem box30328_1_gram97_left_eq : splitChild? row30328Orientation.signs box30328_1_gram97_run0 0 0 0 7 (85399659460456) false = box30328_1_gram97_left := by decide +kernel

private def box30328_1_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram97_run0 0 0 0 7 (85399659460456) true).map Grid.toRows)
private def box30328_1_gram97_right : Option (Grid 12) := box30328_1_gram97_rightRows.map Grid.ofRows
private theorem box30328_1_gram97_right_eq : splitChild? row30328Orientation.signs box30328_1_gram97_run0 0 0 0 7 (85399659460456) true = box30328_1_gram97_right := by decide +kernel

private def box30328_1_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram97_left.bind (run row30328Orientation.signs 32 0x7196718681768194918487b3865397a2987263729172617276b065b097a0b3a072a032a0a27061a953b781b792b682b690b682b572b571a58675876587b390a2a672a3729172a07260726052b071a6b075b065b0a1b071b0b9a097a0b3a0b2a072a032a0ba70a270ba5090a792a690a2a672a372a0726072b071a05171b072a032a0a670a370b170712092a672b571a5b073b3a2a672a372a172a0726072b052b271a05172a0ba703270a120712072b571a5b0a5a172a072b052b271a05172a0a120712072b571a5a072b271a05172a0a120a07272a07120))).map Grid.toRows)
private def box30328_1_gram98_run0 : Option (Grid 12) := box30328_1_gram98_run0Rows.map Grid.ofRows
private theorem box30328_1_gram98_run0_eq : (box30328_1_gram97_left.bind (run row30328Orientation.signs 32 0x7196718681768194918487b3865397a2987263729172617276b065b097a0b3a072a032a0a27061a953b781b792b682b690b682b572b571a58675876587b390a2a672a3729172a07260726052b071a6b075b065b0a1b071b0b9a097a0b3a0b2a072a032a0ba70a270ba5090a792a690a2a672a372a0726072b071a05171b072a032a0a670a370b170712092a672b571a5b073b3a2a672a372a172a0726072b052b271a05172a0ba703270a120712072b571a5b0a5a172a072b052b271a05172a0a120712072b571a5a072b271a05172a0a120a07272a07120)) = box30328_1_gram98_run0 := by decide +kernel

private def box30328_1_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram98_run0.bind (run row30328Orientation.signs 32 0x7196718681768194918487b3865397a2987263729172617276b065b097a0b3a072a032a0a27061a953b781b792b682b690b682b572b571a58675876587b390a2a672a3729172a07260726052b071a6b075b065b0a1b071b0b9a097a0b3a0b2a072a032a0ba70a270ba5090a792a690a2a672a372a0726072b071a05171b072a032a0a670a370b170712092a672b571a5b073b3a2a672a372))).map Grid.toRows)
private def box30328_1_gram98_run32 : Option (Grid 12) := box30328_1_gram98_run32Rows.map Grid.ofRows
private theorem box30328_1_gram98_run32_eq : (box30328_1_gram98_run0.bind (run row30328Orientation.signs 32 0x7196718681768194918487b3865397a2987263729172617276b065b097a0b3a072a032a0a27061a953b781b792b682b690b682b572b571a58675876587b390a2a672a3729172a07260726052b071a6b075b065b0a1b071b0b9a097a0b3a0b2a072a032a0ba70a270ba5090a792a690a2a672a372a0726072b071a05171b072a032a0a670a370b170712092a672b571a5b073b3a2a672a372)) = box30328_1_gram98_run32 := by decide +kernel

private def box30328_1_gram98_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram98_run32.bind (run row30328Orientation.signs 32 0x7196718681768194918487b3865397a2987263729172617276b065b097a0b3a072a032a0a27061a953b781b792b682b690b682b572b571a58675876587b390a2a672a3729172a07260726052b071a6b075b065b0a1b071b0))).map Grid.toRows)
private def box30328_1_gram98_run64 : Option (Grid 12) := box30328_1_gram98_run64Rows.map Grid.ofRows
private theorem box30328_1_gram98_run64_eq : (box30328_1_gram98_run32.bind (run row30328Orientation.signs 32 0x7196718681768194918487b3865397a2987263729172617276b065b097a0b3a072a032a0a27061a953b781b792b682b690b682b572b571a58675876587b390a2a672a3729172a07260726052b071a6b075b065b0a1b071b0)) = box30328_1_gram98_run64 := by decide +kernel

private def box30328_1_gram98_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram98_run64.bind (run row30328Orientation.signs 12 0x7196718681768194918487b3865397a29872637291726172))).map Grid.toRows)
private def box30328_1_gram98_run96 : Option (Grid 12) := box30328_1_gram98_run96Rows.map Grid.ofRows
private theorem box30328_1_gram98_run96_eq : (box30328_1_gram98_run64.bind (run row30328Orientation.signs 12 0x7196718681768194918487b3865397a29872637291726172)) = box30328_1_gram98_run96 := by decide +kernel

private theorem box30328_1_gram98_run : box30328_1_gram97_left.bind (run row30328Orientation.signs 108 0x7196718681768194918487b3865397a2987263729172617276b065b097a0b3a072a032a0a27061a953b781b792b682b690b682b572b571a58675876587b390a2a672a3729172a07260726052b071a6b075b065b0a1b071b0b9a097a0b3a0b2a072a032a0ba70a270ba5090a792a690a2a672a372a0726072b071a05171b072a032a0a670a370b170712092a672b571a5b073b3a2a672a372a172a0726072b052b271a05172a0ba703270a120712072b571a5b0a5a172a072b052b271a05172a0a120712072b571a5a072b271a05172a0a120a07272a07120) = box30328_1_gram98_run96 :=
  run_from_eq row30328Orientation.signs 32 76 0x7196718681768194918487b3865397a2987263729172617276b065b097a0b3a072a032a0a27061a953b781b792b682b690b682b572b571a58675876587b390a2a672a3729172a07260726052b071a6b075b065b0a1b071b0b9a097a0b3a0b2a072a032a0ba70a270ba5090a792a690a2a672a372a0726072b071a05171b072a032a0a670a370b170712092a672b571a5b073b3a2a672a372a172a0726072b052b271a05172a0ba703270a120712072b571a5b0a5a172a072b052b271a05172a0a120712072b571a5a072b271a05172a0a120a07272a07120 box30328_1_gram98_run0_eq (run_from_eq row30328Orientation.signs 32 44 0x7196718681768194918487b3865397a2987263729172617276b065b097a0b3a072a032a0a27061a953b781b792b682b690b682b572b571a58675876587b390a2a672a3729172a07260726052b071a6b075b065b0a1b071b0b9a097a0b3a0b2a072a032a0ba70a270ba5090a792a690a2a672a372a0726072b071a05171b072a032a0a670a370b170712092a672b571a5b073b3a2a672a372 box30328_1_gram98_run32_eq (run_from_eq row30328Orientation.signs 32 12 0x7196718681768194918487b3865397a2987263729172617276b065b097a0b3a072a032a0a27061a953b781b792b682b690b682b572b571a58675876587b390a2a672a3729172a07260726052b071a6b075b065b0a1b071b0 box30328_1_gram98_run64_eq (box30328_1_gram98_run96_eq)))

def box30328_1_gram98 : Tree 12 := .close 108 0x7196718681768194918487b3865397a2987263729172617276b065b097a0b3a072a032a0a27061a953b781b792b682b690b682b572b571a58675876587b390a2a672a3729172a07260726052b071a6b075b065b0a1b071b0b9a097a0b3a0b2a072a032a0ba70a270ba5090a792a690a2a672a372a0726072b071a05171b072a032a0a670a370b170712092a672b571a5b073b3a2a672a372a172a0726072b052b271a05172a0ba703270a120712072b571a5b0a5a172a072b052b271a05172a0a120712072b571a5a072b271a05172a0a120a07272a07120
private theorem box30328_1_gram98_checked : box30328_1_gram98.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram97_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram98_run (by decide +kernel)

private def box30328_1_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram97_right.bind (run row30328Orientation.signs 2 0x72a08073))).map Grid.toRows)
private def box30328_1_gram99_run0 : Option (Grid 12) := box30328_1_gram99_run0Rows.map Grid.ofRows
private theorem box30328_1_gram99_run0_eq : (box30328_1_gram97_right.bind (run row30328Orientation.signs 2 0x72a08073)) = box30328_1_gram99_run0 := by decide +kernel

private theorem box30328_1_gram99_run : box30328_1_gram97_right.bind (run row30328Orientation.signs 2 0x72a08073) = box30328_1_gram99_run0 :=
  box30328_1_gram99_run0_eq

private def box30328_1_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram99_run0 0 0 5 7 (-181046125739699) false).map Grid.toRows)
private def box30328_1_gram99_left : Option (Grid 12) := box30328_1_gram99_leftRows.map Grid.ofRows
private theorem box30328_1_gram99_left_eq : splitChild? row30328Orientation.signs box30328_1_gram99_run0 0 0 5 7 (-181046125739699) false = box30328_1_gram99_left := by decide +kernel

private def box30328_1_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram99_run0 0 0 5 7 (-181046125739699) true).map Grid.toRows)
private def box30328_1_gram99_right : Option (Grid 12) := box30328_1_gram99_rightRows.map Grid.ofRows
private theorem box30328_1_gram99_right_eq : splitChild? row30328Orientation.signs box30328_1_gram99_run0 0 0 5 7 (-181046125739699) true = box30328_1_gram99_right := by decide +kernel

private def box30328_1_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram99_left.bind (run row30328Orientation.signs 32 0x421042a940a990a3a072a4329341403172a042a943b8927691769076b483a25397a243a290a2a37291726172a0726072a43272a042a99276a25397a2a372a43272a092a642969376a253a672a3726372a072a6b072a03210a072607271b072a0b370317043b853b731b772b5b073b052a051b370b250b31031b792a671a5b073a172a072b052b27171b0b3a072a0a37071a5b073b3a2a672a372a072b052a051327072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_1_gram100_run0 : Option (Grid 12) := box30328_1_gram100_run0Rows.map Grid.ofRows
private theorem box30328_1_gram100_run0_eq : (box30328_1_gram99_left.bind (run row30328Orientation.signs 32 0x421042a940a990a3a072a4329341403172a042a943b8927691769076b483a25397a243a290a2a37291726172a0726072a43272a042a99276a25397a2a372a43272a092a642969376a253a672a3726372a072a6b072a03210a072607271b072a0b370317043b853b731b772b5b073b052a051b370b250b31031b792a671a5b073a172a072b052b27171b0b3a072a0a37071a5b073b3a2a672a372a072b052a051327072b5a1b5b2a5ba75)) = box30328_1_gram100_run0 := by decide +kernel

private def box30328_1_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram100_run0.bind (run row30328Orientation.signs 32 0x421042a940a990a3a072a4329341403172a042a943b8927691769076b483a25397a243a290a2a37291726172a0726072a43272a042a99276a25397a2a372a43272a092a642969376a253a672a3726372a072a6b072a03210a072607271b072a0b370317043b853b731b7))).map Grid.toRows)
private def box30328_1_gram100_run32 : Option (Grid 12) := box30328_1_gram100_run32Rows.map Grid.ofRows
private theorem box30328_1_gram100_run32_eq : (box30328_1_gram100_run0.bind (run row30328Orientation.signs 32 0x421042a940a990a3a072a4329341403172a042a943b8927691769076b483a25397a243a290a2a37291726172a0726072a43272a042a99276a25397a2a372a43272a092a642969376a253a672a3726372a072a6b072a03210a072607271b072a0b370317043b853b731b7)) = box30328_1_gram100_run32 := by decide +kernel

private def box30328_1_gram100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram100_run32.bind (run row30328Orientation.signs 21 0x421042a940a990a3a072a4329341403172a042a943b8927691769076b483a25397a243a290a2a3729172))).map Grid.toRows)
private def box30328_1_gram100_run64 : Option (Grid 12) := box30328_1_gram100_run64Rows.map Grid.ofRows
private theorem box30328_1_gram100_run64_eq : (box30328_1_gram100_run32.bind (run row30328Orientation.signs 21 0x421042a940a990a3a072a4329341403172a042a943b8927691769076b483a25397a243a290a2a3729172)) = box30328_1_gram100_run64 := by decide +kernel

private theorem box30328_1_gram100_run : box30328_1_gram99_left.bind (run row30328Orientation.signs 85 0x421042a940a990a3a072a4329341403172a042a943b8927691769076b483a25397a243a290a2a37291726172a0726072a43272a042a99276a25397a2a372a43272a092a642969376a253a672a3726372a072a6b072a03210a072607271b072a0b370317043b853b731b772b5b073b052a051b370b250b31031b792a671a5b073a172a072b052b27171b0b3a072a0a37071a5b073b3a2a672a372a072b052a051327072b5a1b5b2a5ba75) = box30328_1_gram100_run64 :=
  run_from_eq row30328Orientation.signs 32 53 0x421042a940a990a3a072a4329341403172a042a943b8927691769076b483a25397a243a290a2a37291726172a0726072a43272a042a99276a25397a2a372a43272a092a642969376a253a672a3726372a072a6b072a03210a072607271b072a0b370317043b853b731b772b5b073b052a051b370b250b31031b792a671a5b073a172a072b052b27171b0b3a072a0a37071a5b073b3a2a672a372a072b052a051327072b5a1b5b2a5ba75 box30328_1_gram100_run0_eq (run_from_eq row30328Orientation.signs 32 21 0x421042a940a990a3a072a4329341403172a042a943b8927691769076b483a25397a243a290a2a37291726172a0726072a43272a042a99276a25397a2a372a43272a092a642969376a253a672a3726372a072a6b072a03210a072607271b072a0b370317043b853b731b7 box30328_1_gram100_run32_eq (box30328_1_gram100_run64_eq))

def box30328_1_gram100 : Tree 12 := .close 85 0x421042a940a990a3a072a4329341403172a042a943b8927691769076b483a25397a243a290a2a37291726172a0726072a43272a042a99276a25397a2a372a43272a092a642969376a253a672a3726372a072a6b072a03210a072607271b072a0b370317043b853b731b772b5b073b052a051b370b250b31031b792a671a5b073a172a072b052b27171b0b3a072a0a37071a5b073b3a2a672a372a072b052a051327072b5a1b5b2a5ba75
private theorem box30328_1_gram100_checked : box30328_1_gram100.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram99_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram100_run (by decide +kernel)

private def box30328_1_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram99_right.bind (run row30328Orientation.signs 32 0x8762873282b6867587a3a85382536572a37265b065a072a0a67082305320321053b7a8b5a072607231707120b310721031b772b571a5b073a172b052a051a1b071b0b3a0b2a072a0b073b3a2a372a072b052a0513270712072b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_1_gram101_run0 : Option (Grid 12) := box30328_1_gram101_run0Rows.map Grid.ofRows
private theorem box30328_1_gram101_run0_eq : (box30328_1_gram99_right.bind (run row30328Orientation.signs 32 0x8762873282b6867587a3a85382536572a37265b065a072a0a67082305320321053b7a8b5a072607231707120b310721031b772b571a5b073a172b052a051a1b071b0b3a0b2a072a0b073b3a2a372a072b052a0513270712072b5a1b5b2a571a5ba75)) = box30328_1_gram101_run0 := by decide +kernel

private def box30328_1_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram101_run0.bind (run row30328Orientation.signs 17 0x8762873282b6867587a3a85382536572a37265b065a072a0a67082305320321053b7))).map Grid.toRows)
private def box30328_1_gram101_run32 : Option (Grid 12) := box30328_1_gram101_run32Rows.map Grid.ofRows
private theorem box30328_1_gram101_run32_eq : (box30328_1_gram101_run0.bind (run row30328Orientation.signs 17 0x8762873282b6867587a3a85382536572a37265b065a072a0a67082305320321053b7)) = box30328_1_gram101_run32 := by decide +kernel

private theorem box30328_1_gram101_run : box30328_1_gram99_right.bind (run row30328Orientation.signs 49 0x8762873282b6867587a3a85382536572a37265b065a072a0a67082305320321053b7a8b5a072607231707120b310721031b772b571a5b073a172b052a051a1b071b0b3a0b2a072a0b073b3a2a372a072b052a0513270712072b5a1b5b2a571a5ba75) = box30328_1_gram101_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x8762873282b6867587a3a85382536572a37265b065a072a0a67082305320321053b7a8b5a072607231707120b310721031b772b571a5b073a172b052a051a1b071b0b3a0b2a072a0b073b3a2a372a072b052a0513270712072b5a1b5b2a571a5ba75 box30328_1_gram101_run0_eq (box30328_1_gram101_run32_eq)

def box30328_1_gram101 : Tree 12 := .close 49 0x8762873282b6867587a3a85382536572a37265b065a072a0a67082305320321053b7a8b5a072607231707120b310721031b772b571a5b073a172b052a051a1b071b0b3a0b2a072a0b073b3a2a372a072b052a0513270712072b5a1b5b2a571a5ba75
private theorem box30328_1_gram101_checked : box30328_1_gram101.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram99_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram101_run (by decide +kernel)

def box30328_1_gram99 : Tree 12 := .split 2 0x72a08073 5 7 (-181046125739699) box30328_1_gram100 box30328_1_gram101
private theorem box30328_1_gram99_checked : box30328_1_gram99.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram97_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram99_run box30328_1_gram99_left_eq box30328_1_gram99_right_eq box30328_1_gram100_checked box30328_1_gram101_checked

def box30328_1_gram97 : Tree 12 := .split 6 0x31204210a0b5b052a0512150 0 7 (85399659460456) box30328_1_gram98 box30328_1_gram99
private theorem box30328_1_gram97_checked : box30328_1_gram97.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram96_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram97_run box30328_1_gram97_left_eq box30328_1_gram97_right_eq box30328_1_gram98_checked box30328_1_gram99_checked

private def box30328_1_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram96_right.bind (run row30328Orientation.signs 6 0x61204210b052a05140512150))).map Grid.toRows)
private def box30328_1_gram102_run0 : Option (Grid 12) := box30328_1_gram102_run0Rows.map Grid.ofRows
private theorem box30328_1_gram102_run0_eq : (box30328_1_gram96_right.bind (run row30328Orientation.signs 6 0x61204210b052a05140512150)) = box30328_1_gram102_run0 := by decide +kernel

private theorem box30328_1_gram102_run : box30328_1_gram96_right.bind (run row30328Orientation.signs 6 0x61204210b052a05140512150) = box30328_1_gram102_run0 :=
  box30328_1_gram102_run0_eq

private def box30328_1_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram102_run0 0 0 0 7 (85399659460456) false).map Grid.toRows)
private def box30328_1_gram102_left : Option (Grid 12) := box30328_1_gram102_leftRows.map Grid.ofRows
private theorem box30328_1_gram102_left_eq : splitChild? row30328Orientation.signs box30328_1_gram102_run0 0 0 0 7 (85399659460456) false = box30328_1_gram102_left := by decide +kernel

private def box30328_1_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram102_run0 0 0 0 7 (85399659460456) true).map Grid.toRows)
private def box30328_1_gram102_right : Option (Grid 12) := box30328_1_gram102_rightRows.map Grid.ofRows
private theorem box30328_1_gram102_right_eq : splitChild? row30328Orientation.signs box30328_1_gram102_run0 0 0 0 7 (85399659460456) true = box30328_1_gram102_right := by decide +kernel

private def box30328_1_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram102_left.bind (run row30328Orientation.signs 2 0x92a6a672))).map Grid.toRows)
private def box30328_1_gram103_run0 : Option (Grid 12) := box30328_1_gram103_run0Rows.map Grid.ofRows
private theorem box30328_1_gram103_run0_eq : (box30328_1_gram102_left.bind (run row30328Orientation.signs 2 0x92a6a672)) = box30328_1_gram103_run0 := by decide +kernel

private theorem box30328_1_gram103_run : box30328_1_gram102_left.bind (run row30328Orientation.signs 2 0x92a6a672) = box30328_1_gram103_run0 :=
  box30328_1_gram103_run0_eq

private def box30328_1_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram103_run0 0 0 5 7 (-181046125739699) false).map Grid.toRows)
private def box30328_1_gram103_left : Option (Grid 12) := box30328_1_gram103_leftRows.map Grid.ofRows
private theorem box30328_1_gram103_left_eq : splitChild? row30328Orientation.signs box30328_1_gram103_run0 0 0 5 7 (-181046125739699) false = box30328_1_gram103_left := by decide +kernel

private def box30328_1_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram103_run0 0 0 5 7 (-181046125739699) true).map Grid.toRows)
private def box30328_1_gram103_right : Option (Grid 12) := box30328_1_gram103_rightRows.map Grid.ofRows
private theorem box30328_1_gram103_right_eq : splitChild? row30328Orientation.signs box30328_1_gram103_run0 0 0 5 7 (-181046125739699) true = box30328_1_gram103_right := by decide +kernel

private def box30328_1_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram103_left.bind (run row30328Orientation.signs 32 0x40a990a7907697a26072a4329271976176b071b097a072a032a0a27061a943b890a742969276907697a290a2a672a37291726172a0726072b052b071a051a6b076b0a1b071b097a0b2a072a032a0ba70b370a270b17092a672b590a2a672a372a0726072b052b271b071a051a1b071b0b3a072a032a0ba70a670a37092a672b571a5b0a5a672a172a0726072b052b271a051a1b071b072a0712072b5a0b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_1_gram104_run0 : Option (Grid 12) := box30328_1_gram104_run0Rows.map Grid.ofRows
private theorem box30328_1_gram104_run0_eq : (box30328_1_gram103_left.bind (run row30328Orientation.signs 32 0x40a990a7907697a26072a4329271976176b071b097a072a032a0a27061a943b890a742969276907697a290a2a672a37291726172a0726072b052b071a051a6b076b0a1b071b097a0b2a072a032a0ba70b370a270b17092a672b590a2a672a372a0726072b052b271b071a051a1b071b0b3a072a032a0ba70a670a37092a672b571a5b0a5a672a172a0726072b052b271a051a1b071b072a0712072b5a0b5b2a571a5b0a5ba75)) = box30328_1_gram104_run0 := by decide +kernel

private def box30328_1_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram104_run0.bind (run row30328Orientation.signs 32 0x40a990a7907697a26072a4329271976176b071b097a072a032a0a27061a943b890a742969276907697a290a2a672a37291726172a0726072b052b071a051a6b076b0a1b071b097a0b2a072a032a0ba70b370a270b17092a672b590a2a672a372a0726072b052))).map Grid.toRows)
private def box30328_1_gram104_run32 : Option (Grid 12) := box30328_1_gram104_run32Rows.map Grid.ofRows
private theorem box30328_1_gram104_run32_eq : (box30328_1_gram104_run0.bind (run row30328Orientation.signs 32 0x40a990a7907697a26072a4329271976176b071b097a072a032a0a27061a943b890a742969276907697a290a2a672a37291726172a0726072b052b071a051a6b076b0a1b071b097a0b2a072a032a0ba70b370a270b17092a672b590a2a672a372a0726072b052)) = box30328_1_gram104_run32 := by decide +kernel

private def box30328_1_gram104_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram104_run32.bind (run row30328Orientation.signs 19 0x40a990a7907697a26072a4329271976176b071b097a072a032a0a27061a943b890a742969276))).map Grid.toRows)
private def box30328_1_gram104_run64 : Option (Grid 12) := box30328_1_gram104_run64Rows.map Grid.ofRows
private theorem box30328_1_gram104_run64_eq : (box30328_1_gram104_run32.bind (run row30328Orientation.signs 19 0x40a990a7907697a26072a4329271976176b071b097a072a032a0a27061a943b890a742969276)) = box30328_1_gram104_run64 := by decide +kernel

private theorem box30328_1_gram104_run : box30328_1_gram103_left.bind (run row30328Orientation.signs 83 0x40a990a7907697a26072a4329271976176b071b097a072a032a0a27061a943b890a742969276907697a290a2a672a37291726172a0726072b052b071a051a6b076b0a1b071b097a0b2a072a032a0ba70b370a270b17092a672b590a2a672a372a0726072b052b271b071a051a1b071b0b3a072a032a0ba70a670a37092a672b571a5b0a5a672a172a0726072b052b271a051a1b071b072a0712072b5a0b5b2a571a5b0a5ba75) = box30328_1_gram104_run64 :=
  run_from_eq row30328Orientation.signs 32 51 0x40a990a7907697a26072a4329271976176b071b097a072a032a0a27061a943b890a742969276907697a290a2a672a37291726172a0726072b052b071a051a6b076b0a1b071b097a0b2a072a032a0ba70b370a270b17092a672b590a2a672a372a0726072b052b271b071a051a1b071b0b3a072a032a0ba70a670a37092a672b571a5b0a5a672a172a0726072b052b271a051a1b071b072a0712072b5a0b5b2a571a5b0a5ba75 box30328_1_gram104_run0_eq (run_from_eq row30328Orientation.signs 32 19 0x40a990a7907697a26072a4329271976176b071b097a072a032a0a27061a943b890a742969276907697a290a2a672a37291726172a0726072b052b071a051a6b076b0a1b071b097a0b2a072a032a0ba70b370a270b17092a672b590a2a672a372a0726072b052 box30328_1_gram104_run32_eq (box30328_1_gram104_run64_eq))

def box30328_1_gram104 : Tree 12 := .close 83 0x40a990a7907697a26072a4329271976176b071b097a072a032a0a27061a943b890a742969276907697a290a2a672a37291726172a0726072b052b071a051a6b076b0a1b071b097a0b2a072a032a0ba70b370a270b17092a672b590a2a672a372a0726072b052b271b071a051a1b071b0b3a072a032a0ba70a670a37092a672b571a5b0a5a672a172a0726072b052b271a051a1b071b072a0712072b5a0b5b2a571a5b0a5ba75
private theorem box30328_1_gram104_checked : box30328_1_gram104.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram103_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram104_run (by decide +kernel)

private def box30328_1_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram103_right.bind (run row30328Orientation.signs 32 0x726176b072a0a270217061a9a672a17291726172a0726072b05270b1b271b071a051a6b0a1b071b072a0ba70a270b170217092a672b571a597a2a672a172a0726072b052b271b071a051a1b072a07120a0b7b0a772b5b2a571a5ba75))).map Grid.toRows)
private def box30328_1_gram105_run0 : Option (Grid 12) := box30328_1_gram105_run0Rows.map Grid.ofRows
private theorem box30328_1_gram105_run0_eq : (box30328_1_gram103_right.bind (run row30328Orientation.signs 32 0x726176b072a0a270217061a9a672a17291726172a0726072b05270b1b271b071a051a6b0a1b071b072a0ba70a270b170217092a672b571a597a2a672a172a0726072b052b271b071a051a1b072a07120a0b7b0a772b5b2a571a5ba75)) = box30328_1_gram105_run0 := by decide +kernel

private def box30328_1_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram105_run0.bind (run row30328Orientation.signs 14 0x726176b072a0a270217061a9a672a17291726172a0726072b05270b1))).map Grid.toRows)
private def box30328_1_gram105_run32 : Option (Grid 12) := box30328_1_gram105_run32Rows.map Grid.ofRows
private theorem box30328_1_gram105_run32_eq : (box30328_1_gram105_run0.bind (run row30328Orientation.signs 14 0x726176b072a0a270217061a9a672a17291726172a0726072b05270b1)) = box30328_1_gram105_run32 := by decide +kernel

private theorem box30328_1_gram105_run : box30328_1_gram103_right.bind (run row30328Orientation.signs 46 0x726176b072a0a270217061a9a672a17291726172a0726072b05270b1b271b071a051a6b0a1b071b072a0ba70a270b170217092a672b571a597a2a672a172a0726072b052b271b071a051a1b072a07120a0b7b0a772b5b2a571a5ba75) = box30328_1_gram105_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x726176b072a0a270217061a9a672a17291726172a0726072b05270b1b271b071a051a6b0a1b071b072a0ba70a270b170217092a672b571a597a2a672a172a0726072b052b271b071a051a1b072a07120a0b7b0a772b5b2a571a5ba75 box30328_1_gram105_run0_eq (box30328_1_gram105_run32_eq)

def box30328_1_gram105 : Tree 12 := .close 46 0x726176b072a0a270217061a9a672a17291726172a0726072b05270b1b271b071a051a6b0a1b071b072a0ba70a270b170217092a672b571a597a2a672a172a0726072b052b271b071a051a1b072a07120a0b7b0a772b5b2a571a5ba75
private theorem box30328_1_gram105_checked : box30328_1_gram105.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram103_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram105_run (by decide +kernel)

def box30328_1_gram103 : Tree 12 := .split 2 0x92a6a672 5 7 (-181046125739699) box30328_1_gram104 box30328_1_gram105
private theorem box30328_1_gram103_checked : box30328_1_gram103.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram102_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram103_run box30328_1_gram103_left_eq box30328_1_gram103_right_eq box30328_1_gram104_checked box30328_1_gram105_checked

private theorem box30328_1_gram106_run : box30328_1_gram102_right.bind (run row30328Orientation.signs 0 0x0) = box30328_1_gram102_right :=
  run_from_zero row30328Orientation.signs 0 box30328_1_gram102_right

private def box30328_1_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram102_right 0 0 5 7 (-181046125739699) false).map Grid.toRows)
private def box30328_1_gram106_left : Option (Grid 12) := box30328_1_gram106_leftRows.map Grid.ofRows
private theorem box30328_1_gram106_left_eq : splitChild? row30328Orientation.signs box30328_1_gram102_right 0 0 5 7 (-181046125739699) false = box30328_1_gram106_left := by decide +kernel

private def box30328_1_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram102_right 0 0 5 7 (-181046125739699) true).map Grid.toRows)
private def box30328_1_gram106_right : Option (Grid 12) := box30328_1_gram106_rightRows.map Grid.ofRows
private theorem box30328_1_gram106_right_eq : splitChild? row30328Orientation.signs box30328_1_gram102_right 0 0 5 7 (-181046125739699) true = box30328_1_gram106_right := by decide +kernel

private def box30328_1_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram106_left.bind (run row30328Orientation.signs 32 0x64a943b84296a0b5b483a25343a2a372b052a432a051a6b0a1b0b2a072a032a0b37064a953b792a64296a0b5a253a672a3726072b052a432a051a6b0a1b0b2a072a032a0b37064a953b792a64296a0b5a253a672a3726072b052a432b2a072a032a0b37064a953b792a64296a0b5a253a672a372b052a432a051a6b0a1b0b2a072a032a0b37064a94296a43264a94296a253a3726072a43272a032a064a953b792a64296a0b5a372b052a432a051a6b0a1b0b2a072a032a0b37043b892a64296a0b5a672a3726072b052a051a6b0a1b0b2a072a032a0b37092a6a0b5b073a672a3726072b052a051a6b0a1b061b0b3a0b2a072a032a072b5a0b571a5b073a3726072b052a051a1b0b3a0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0a0b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_1_gram107_run0 : Option (Grid 12) := box30328_1_gram107_run0Rows.map Grid.ofRows
private theorem box30328_1_gram107_run0_eq : (box30328_1_gram106_left.bind (run row30328Orientation.signs 32 0x64a943b84296a0b5b483a25343a2a372b052a432a051a6b0a1b0b2a072a032a0b37064a953b792a64296a0b5a253a672a3726072b052a432a051a6b0a1b0b2a072a032a0b37064a953b792a64296a0b5a253a672a3726072b052a432b2a072a032a0b37064a953b792a64296a0b5a253a672a372b052a432a051a6b0a1b0b2a072a032a0b37064a94296a43264a94296a253a3726072a43272a032a064a953b792a64296a0b5a372b052a432a051a6b0a1b0b2a072a032a0b37043b892a64296a0b5a672a3726072b052a051a6b0a1b0b2a072a032a0b37092a6a0b5b073a672a3726072b052a051a6b0a1b061b0b3a0b2a072a032a072b5a0b571a5b073a3726072b052a051a1b0b3a0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0a0b5b2a5b0a5ba75)) = box30328_1_gram107_run0 := by decide +kernel

private def box30328_1_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram107_run0.bind (run row30328Orientation.signs 32 0x64a943b84296a0b5b483a25343a2a372b052a432a051a6b0a1b0b2a072a032a0b37064a953b792a64296a0b5a253a672a3726072b052a432a051a6b0a1b0b2a072a032a0b37064a953b792a64296a0b5a253a672a3726072b052a432b2a072a032a0b37064a953b792a64296a0b5a253a672a372b052a432a051a6b0a1b0b2a072a032a0b37064a94296a43264a94296a253a3726072a43272a032a064a953b792a64296a0b5a372b052a432a051a6b0a1b0b2a072a032a0b37043b892a64296a0b5a672a3726072b052a051a6b0a1b0b2a072a032a0b37092a6a0b5b073a672a3726072b052))).map Grid.toRows)
private def box30328_1_gram107_run32 : Option (Grid 12) := box30328_1_gram107_run32Rows.map Grid.ofRows
private theorem box30328_1_gram107_run32_eq : (box30328_1_gram107_run0.bind (run row30328Orientation.signs 32 0x64a943b84296a0b5b483a25343a2a372b052a432a051a6b0a1b0b2a072a032a0b37064a953b792a64296a0b5a253a672a3726072b052a432a051a6b0a1b0b2a072a032a0b37064a953b792a64296a0b5a253a672a3726072b052a432b2a072a032a0b37064a953b792a64296a0b5a253a672a372b052a432a051a6b0a1b0b2a072a032a0b37064a94296a43264a94296a253a3726072a43272a032a064a953b792a64296a0b5a372b052a432a051a6b0a1b0b2a072a032a0b37043b892a64296a0b5a672a3726072b052a051a6b0a1b0b2a072a032a0b37092a6a0b5b073a672a3726072b052)) = box30328_1_gram107_run32 := by decide +kernel

private def box30328_1_gram107_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram107_run32.bind (run row30328Orientation.signs 32 0x64a943b84296a0b5b483a25343a2a372b052a432a051a6b0a1b0b2a072a032a0b37064a953b792a64296a0b5a253a672a3726072b052a432a051a6b0a1b0b2a072a032a0b37064a953b792a64296a0b5a253a672a3726072b052a432b2a072a032a0b37064a953b792a64296a0b5a253a672a372b052a432a051a6b0a1b0b2a072a032a0b37064a94296a43264a94296a253a3726072a43272a032a064a953b792a64296a0b5))).map Grid.toRows)
private def box30328_1_gram107_run64 : Option (Grid 12) := box30328_1_gram107_run64Rows.map Grid.ofRows
private theorem box30328_1_gram107_run64_eq : (box30328_1_gram107_run32.bind (run row30328Orientation.signs 32 0x64a943b84296a0b5b483a25343a2a372b052a432a051a6b0a1b0b2a072a032a0b37064a953b792a64296a0b5a253a672a3726072b052a432a051a6b0a1b0b2a072a032a0b37064a953b792a64296a0b5a253a672a3726072b052a432b2a072a032a0b37064a953b792a64296a0b5a253a672a372b052a432a051a6b0a1b0b2a072a032a0b37064a94296a43264a94296a253a3726072a43272a032a064a953b792a64296a0b5)) = box30328_1_gram107_run64 := by decide +kernel

private def box30328_1_gram107_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram107_run64.bind (run row30328Orientation.signs 32 0x64a943b84296a0b5b483a25343a2a372b052a432a051a6b0a1b0b2a072a032a0b37064a953b792a64296a0b5a253a672a3726072b052a432a051a6b0a1b0b2a072a032a0b37064a953b792a64296a0b5a253a672a3726072b052a432b2a072a032a0b37064a9))).map Grid.toRows)
private def box30328_1_gram107_run96 : Option (Grid 12) := box30328_1_gram107_run96Rows.map Grid.ofRows
private theorem box30328_1_gram107_run96_eq : (box30328_1_gram107_run64.bind (run row30328Orientation.signs 32 0x64a943b84296a0b5b483a25343a2a372b052a432a051a6b0a1b0b2a072a032a0b37064a953b792a64296a0b5a253a672a3726072b052a432a051a6b0a1b0b2a072a032a0b37064a953b792a64296a0b5a253a672a3726072b052a432b2a072a032a0b37064a9)) = box30328_1_gram107_run96 := by decide +kernel

private def box30328_1_gram107_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram107_run96.bind (run row30328Orientation.signs 19 0x64a943b84296a0b5b483a25343a2a372b052a432a051a6b0a1b0b2a072a032a0b37064a953b7))).map Grid.toRows)
private def box30328_1_gram107_run128 : Option (Grid 12) := box30328_1_gram107_run128Rows.map Grid.ofRows
private theorem box30328_1_gram107_run128_eq : (box30328_1_gram107_run96.bind (run row30328Orientation.signs 19 0x64a943b84296a0b5b483a25343a2a372b052a432a051a6b0a1b0b2a072a032a0b37064a953b7)) = box30328_1_gram107_run128 := by decide +kernel

private theorem box30328_1_gram107_run : box30328_1_gram106_left.bind (run row30328Orientation.signs 147 0x64a943b84296a0b5b483a25343a2a372b052a432a051a6b0a1b0b2a072a032a0b37064a953b792a64296a0b5a253a672a3726072b052a432a051a6b0a1b0b2a072a032a0b37064a953b792a64296a0b5a253a672a3726072b052a432b2a072a032a0b37064a953b792a64296a0b5a253a672a372b052a432a051a6b0a1b0b2a072a032a0b37064a94296a43264a94296a253a3726072a43272a032a064a953b792a64296a0b5a372b052a432a051a6b0a1b0b2a072a032a0b37043b892a64296a0b5a672a3726072b052a051a6b0a1b0b2a072a032a0b37092a6a0b5b073a672a3726072b052a051a6b0a1b061b0b3a0b2a072a032a072b5a0b571a5b073a3726072b052a051a1b0b3a0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0a0b5b2a5b0a5ba75) = box30328_1_gram107_run128 :=
  run_from_eq row30328Orientation.signs 32 115 0x64a943b84296a0b5b483a25343a2a372b052a432a051a6b0a1b0b2a072a032a0b37064a953b792a64296a0b5a253a672a3726072b052a432a051a6b0a1b0b2a072a032a0b37064a953b792a64296a0b5a253a672a3726072b052a432b2a072a032a0b37064a953b792a64296a0b5a253a672a372b052a432a051a6b0a1b0b2a072a032a0b37064a94296a43264a94296a253a3726072a43272a032a064a953b792a64296a0b5a372b052a432a051a6b0a1b0b2a072a032a0b37043b892a64296a0b5a672a3726072b052a051a6b0a1b0b2a072a032a0b37092a6a0b5b073a672a3726072b052a051a6b0a1b061b0b3a0b2a072a032a072b5a0b571a5b073a3726072b052a051a1b0b3a0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0a0b5b2a5b0a5ba75 box30328_1_gram107_run0_eq (run_from_eq row30328Orientation.signs 32 83 0x64a943b84296a0b5b483a25343a2a372b052a432a051a6b0a1b0b2a072a032a0b37064a953b792a64296a0b5a253a672a3726072b052a432a051a6b0a1b0b2a072a032a0b37064a953b792a64296a0b5a253a672a3726072b052a432b2a072a032a0b37064a953b792a64296a0b5a253a672a372b052a432a051a6b0a1b0b2a072a032a0b37064a94296a43264a94296a253a3726072a43272a032a064a953b792a64296a0b5a372b052a432a051a6b0a1b0b2a072a032a0b37043b892a64296a0b5a672a3726072b052a051a6b0a1b0b2a072a032a0b37092a6a0b5b073a672a3726072b052 box30328_1_gram107_run32_eq (run_from_eq row30328Orientation.signs 32 51 0x64a943b84296a0b5b483a25343a2a372b052a432a051a6b0a1b0b2a072a032a0b37064a953b792a64296a0b5a253a672a3726072b052a432a051a6b0a1b0b2a072a032a0b37064a953b792a64296a0b5a253a672a3726072b052a432b2a072a032a0b37064a953b792a64296a0b5a253a672a372b052a432a051a6b0a1b0b2a072a032a0b37064a94296a43264a94296a253a3726072a43272a032a064a953b792a64296a0b5 box30328_1_gram107_run64_eq (run_from_eq row30328Orientation.signs 32 19 0x64a943b84296a0b5b483a25343a2a372b052a432a051a6b0a1b0b2a072a032a0b37064a953b792a64296a0b5a253a672a3726072b052a432a051a6b0a1b0b2a072a032a0b37064a953b792a64296a0b5a253a672a3726072b052a432b2a072a032a0b37064a9 box30328_1_gram107_run96_eq (box30328_1_gram107_run128_eq))))

private def box30328_1_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram107_run128 0 0 0 5 (144778489252951) false).map Grid.toRows)
private def box30328_1_gram107_left : Option (Grid 12) := box30328_1_gram107_leftRows.map Grid.ofRows
private theorem box30328_1_gram107_left_eq : splitChild? row30328Orientation.signs box30328_1_gram107_run128 0 0 0 5 (144778489252951) false = box30328_1_gram107_left := by decide +kernel

private def box30328_1_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_1_gram107_run128 0 0 0 5 (144778489252951) true).map Grid.toRows)
private def box30328_1_gram107_right : Option (Grid 12) := box30328_1_gram107_rightRows.map Grid.ofRows
private theorem box30328_1_gram107_right_eq : splitChild? row30328Orientation.signs box30328_1_gram107_run128 0 0 0 5 (144778489252951) true = box30328_1_gram107_right := by decide +kernel

private def box30328_1_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram107_left.bind (run row30328Orientation.signs 26 0x74a2a4727462743242a1a1b072a032a0421064a943b842b640a6a0b5b483a25374a243a2a372b052a432a05172a032a0b3702150))).map Grid.toRows)
private def box30328_1_gram108_run0 : Option (Grid 12) := box30328_1_gram108_run0Rows.map Grid.ofRows
private theorem box30328_1_gram108_run0_eq : (box30328_1_gram107_left.bind (run row30328Orientation.signs 26 0x74a2a4727462743242a1a1b072a032a0421064a943b842b640a6a0b5b483a25374a243a2a372b052a432a05172a032a0b3702150)) = box30328_1_gram108_run0 := by decide +kernel

private theorem box30328_1_gram108_run : box30328_1_gram107_left.bind (run row30328Orientation.signs 26 0x74a2a4727462743242a1a1b072a032a0421064a943b842b640a6a0b5b483a25374a243a2a372b052a432a05172a032a0b3702150) = box30328_1_gram108_run0 :=
  box30328_1_gram108_run0_eq

def box30328_1_gram108 : Tree 12 := .close 26 0x74a2a4727462743242a1a1b072a032a0421064a943b842b640a6a0b5b483a25374a243a2a372b052a432a05172a032a0b3702150
private theorem box30328_1_gram108_checked : box30328_1_gram108.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram107_left = true :=
  Tree.checkToFrom_close_eq box30328_1_gram108_run (by decide +kernel)

private def box30328_1_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram107_right.bind (run row30328Orientation.signs 20 0xb46242b1b471746171b074607430421064a942b640b6b0a5b48343a261726052a432405165b02150))).map Grid.toRows)
private def box30328_1_gram109_run0 : Option (Grid 12) := box30328_1_gram109_run0Rows.map Grid.ofRows
private theorem box30328_1_gram109_run0_eq : (box30328_1_gram107_right.bind (run row30328Orientation.signs 20 0xb46242b1b471746171b074607430421064a942b640b6b0a5b48343a261726052a432405165b02150)) = box30328_1_gram109_run0 := by decide +kernel

private theorem box30328_1_gram109_run : box30328_1_gram107_right.bind (run row30328Orientation.signs 20 0xb46242b1b471746171b074607430421064a942b640b6b0a5b48343a261726052a432405165b02150) = box30328_1_gram109_run0 :=
  box30328_1_gram109_run0_eq

def box30328_1_gram109 : Tree 12 := .close 20 0xb46242b1b471746171b074607430421064a942b640b6b0a5b48343a261726052a432405165b02150
private theorem box30328_1_gram109_checked : box30328_1_gram109.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram107_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram109_run (by decide +kernel)

def box30328_1_gram107 : Tree 12 := .split 147 0x64a943b84296a0b5b483a25343a2a372b052a432a051a6b0a1b0b2a072a032a0b37064a953b792a64296a0b5a253a672a3726072b052a432a051a6b0a1b0b2a072a032a0b37064a953b792a64296a0b5a253a672a3726072b052a432b2a072a032a0b37064a953b792a64296a0b5a253a672a372b052a432a051a6b0a1b0b2a072a032a0b37064a94296a43264a94296a253a3726072a43272a032a064a953b792a64296a0b5a372b052a432a051a6b0a1b0b2a072a032a0b37043b892a64296a0b5a672a3726072b052a051a6b0a1b0b2a072a032a0b37092a6a0b5b073a672a3726072b052a051a6b0a1b061b0b3a0b2a072a032a072b5a0b571a5b073a3726072b052a051a1b0b3a0b2a072a032a0a37072b5a0b5b0a5b052a051a1b0a0b5b2a5b0a5ba75 0 5 (144778489252951) box30328_1_gram108 box30328_1_gram109
private theorem box30328_1_gram107_checked : box30328_1_gram107.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram106_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram107_run box30328_1_gram107_left_eq box30328_1_gram107_right_eq box30328_1_gram108_checked box30328_1_gram109_checked

private def box30328_1_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram106_right.bind (run row30328Orientation.signs 32 0xa241a421421042a940a6927697a2a172a072a43272a032a064a942a992a6a253a672a372a432a6b032a043b853b7a372a0726072b071a051a1b071b072a032a0b370b31031b7429672b571a5b3a2a372a072b052b271b071a051a1b071b072a0327072b571a5b0a5a072b052a051a1b0b2a072a092a6a0b5b0a5b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_1_gram110_run0 : Option (Grid 12) := box30328_1_gram110_run0Rows.map Grid.ofRows
private theorem box30328_1_gram110_run0_eq : (box30328_1_gram106_right.bind (run row30328Orientation.signs 32 0xa241a421421042a940a6927697a2a172a072a43272a032a064a942a992a6a253a672a372a432a6b032a043b853b7a372a0726072b071a051a1b071b072a032a0b370b31031b7429672b571a5b3a2a372a072b052b271b071a051a1b071b072a0327072b571a5b0a5a072b052a051a1b0b2a072a092a6a0b5b0a5b052a05172b5a1b5b2a5ba75)) = box30328_1_gram110_run0 := by decide +kernel

private def box30328_1_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram110_run0.bind (run row30328Orientation.signs 32 0xa241a421421042a940a6927697a2a172a072a43272a032a064a942a992a6a253a672a372a432a6b032a043b853b7a372a0726072b071a051a1b071b072a032a0b370b31031b7))).map Grid.toRows)
private def box30328_1_gram110_run32 : Option (Grid 12) := box30328_1_gram110_run32Rows.map Grid.ofRows
private theorem box30328_1_gram110_run32_eq : (box30328_1_gram110_run0.bind (run row30328Orientation.signs 32 0xa241a421421042a940a6927697a2a172a072a43272a032a064a942a992a6a253a672a372a432a6b032a043b853b7a372a0726072b071a051a1b071b072a032a0b370b31031b7)) = box30328_1_gram110_run32 := by decide +kernel

private def box30328_1_gram110_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_1_gram110_run32.bind (run row30328Orientation.signs 3 0xa241a4214210))).map Grid.toRows)
private def box30328_1_gram110_run64 : Option (Grid 12) := box30328_1_gram110_run64Rows.map Grid.ofRows
private theorem box30328_1_gram110_run64_eq : (box30328_1_gram110_run32.bind (run row30328Orientation.signs 3 0xa241a4214210)) = box30328_1_gram110_run64 := by decide +kernel

private theorem box30328_1_gram110_run : box30328_1_gram106_right.bind (run row30328Orientation.signs 67 0xa241a421421042a940a6927697a2a172a072a43272a032a064a942a992a6a253a672a372a432a6b032a043b853b7a372a0726072b071a051a1b071b072a032a0b370b31031b7429672b571a5b3a2a372a072b052b271b071a051a1b071b072a0327072b571a5b0a5a072b052a051a1b0b2a072a092a6a0b5b0a5b052a05172b5a1b5b2a5ba75) = box30328_1_gram110_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0xa241a421421042a940a6927697a2a172a072a43272a032a064a942a992a6a253a672a372a432a6b032a043b853b7a372a0726072b071a051a1b071b072a032a0b370b31031b7429672b571a5b3a2a372a072b052b271b071a051a1b071b072a0327072b571a5b0a5a072b052a051a1b0b2a072a092a6a0b5b0a5b052a05172b5a1b5b2a5ba75 box30328_1_gram110_run0_eq (run_from_eq row30328Orientation.signs 32 3 0xa241a421421042a940a6927697a2a172a072a43272a032a064a942a992a6a253a672a372a432a6b032a043b853b7a372a0726072b071a051a1b071b072a032a0b370b31031b7 box30328_1_gram110_run32_eq (box30328_1_gram110_run64_eq))

def box30328_1_gram110 : Tree 12 := .close 67 0xa241a421421042a940a6927697a2a172a072a43272a032a064a942a992a6a253a672a372a432a6b032a043b853b7a372a0726072b071a051a1b071b072a032a0b370b31031b7429672b571a5b3a2a372a072b052b271b071a051a1b071b072a0327072b571a5b0a5a072b052a051a1b0b2a072a092a6a0b5b0a5b052a05172b5a1b5b2a5ba75
private theorem box30328_1_gram110_checked : box30328_1_gram110.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram106_right = true :=
  Tree.checkToFrom_close_eq box30328_1_gram110_run (by decide +kernel)

def box30328_1_gram106 : Tree 12 := .split 0 0x0 5 7 (-181046125739699) box30328_1_gram107 box30328_1_gram110
private theorem box30328_1_gram106_checked : box30328_1_gram106.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram102_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram106_run box30328_1_gram106_left_eq box30328_1_gram106_right_eq box30328_1_gram107_checked box30328_1_gram110_checked

def box30328_1_gram102 : Tree 12 := .split 6 0x61204210b052a05140512150 0 7 (85399659460456) box30328_1_gram103 box30328_1_gram106
private theorem box30328_1_gram102_checked : box30328_1_gram102.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram96_right = true :=
  Tree.checkToFrom_split_eq box30328_1_gram102_run box30328_1_gram102_left_eq box30328_1_gram102_right_eq box30328_1_gram103_checked box30328_1_gram106_checked

def box30328_1_gram96 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (132902723294452) box30328_1_gram97 box30328_1_gram102
theorem box30328_1_gram96_checked : box30328_1_gram96.checkToFrom row30328Orientation.signs (fun _ => false) box30328_1_gram95_left = true :=
  Tree.checkToFrom_split_eq box30328_1_gram96_run box30328_1_gram96_left_eq box30328_1_gram96_right_eq box30328_1_gram97_checked box30328_1_gram102_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
