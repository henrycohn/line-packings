module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box10.Bounds

/-! # Gram checks for row 30328 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_10_gram86_run : box30328_10_gram85_left.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram85_left :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram85_left

private def box30328_10_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram85_left 0 0 5 7 (-161311345794201) false).map Grid.toRows)
private def box30328_10_gram86_left : Option (Grid 12) := box30328_10_gram86_leftRows.map Grid.ofRows
private theorem box30328_10_gram86_left_eq : splitChild? row30328Orientation.signs box30328_10_gram85_left 0 0 5 7 (-161311345794201) false = box30328_10_gram86_left := by decide +kernel

private def box30328_10_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram85_left 0 0 5 7 (-161311345794201) true).map Grid.toRows)
private def box30328_10_gram86_right : Option (Grid 12) := box30328_10_gram86_rightRows.map Grid.ofRows
private theorem box30328_10_gram86_right_eq : splitChild? row30328Orientation.signs box30328_10_gram85_left 0 0 5 7 (-161311345794201) true = box30328_10_gram86_right := by decide +kernel

private def box30328_10_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram86_left.bind (run row30328Orientation.signs 32 0xa04343a240a2a492a372a07232a0a270421021ba42a940a990a79276907672b597a2a372a451a051405176b0a1b072a032a0ba70a370a270b17075ba50a7927697a290a270a2a0726072b052b271b071a051a1b071b072a0ba70a2702170712092a672b571a5b0a570a2a672a072b052b271a051a1b072a0ba70a67072b571a5b0a5a0726072b052b271a051a1b072a0ba702170712072b5b2a571a5b0a5a072a05172a0ba70a120a072b052a05172a072b5a1b5b2a5a07272a0ba70a072b052a05172b5a1b5b2a5ba70b0a5a072b052a05172b5a1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_10_gram87_run0 : Option (Grid 12) := box30328_10_gram87_run0Rows.map Grid.ofRows
private theorem box30328_10_gram87_run0_eq : (box30328_10_gram86_left.bind (run row30328Orientation.signs 32 0xa04343a240a2a492a372a07232a0a270421021ba42a940a990a79276907672b597a2a372a451a051405176b0a1b072a032a0ba70a370a270b17075ba50a7927697a290a270a2a0726072b052b271b071a051a1b071b072a0ba70a2702170712092a672b571a5b0a570a2a672a072b052b271a051a1b072a0ba70a67072b571a5b0a5a0726072b052b271a051a1b072a0ba702170712072b5b2a571a5b0a5a072a05172a0ba70a120a072b052a05172a072b5a1b5b2a5a07272a0ba70a072b052a05172b5a1b5b2a5ba70b0a5a072b052a05172b5a1b5b2a572a5ba75)) = box30328_10_gram87_run0 := by decide +kernel

private def box30328_10_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram87_run0.bind (run row30328Orientation.signs 32 0xa04343a240a2a492a372a07232a0a270421021ba42a940a990a79276907672b597a2a372a451a051405176b0a1b072a032a0ba70a370a270b17075ba50a7927697a290a270a2a0726072b052b271b071a051a1b071b072a0ba70a2702170712092a672b571a5b0a570a2a672a072b052b271a051a1b072a0ba70a67072b571a5b0a5a0726072b052b271a051a1b072a0ba702170712072b5b2a571a5))).map Grid.toRows)
private def box30328_10_gram87_run32 : Option (Grid 12) := box30328_10_gram87_run32Rows.map Grid.ofRows
private theorem box30328_10_gram87_run32_eq : (box30328_10_gram87_run0.bind (run row30328Orientation.signs 32 0xa04343a240a2a492a372a07232a0a270421021ba42a940a990a79276907672b597a2a372a451a051405176b0a1b072a032a0ba70a370a270b17075ba50a7927697a290a270a2a0726072b052b271b071a051a1b071b072a0ba70a2702170712092a672b571a5b0a570a2a672a072b052b271a051a1b072a0ba70a67072b571a5b0a5a0726072b052b271a051a1b072a0ba702170712072b5b2a571a5)) = box30328_10_gram87_run32 := by decide +kernel

private def box30328_10_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram87_run32.bind (run row30328Orientation.signs 32 0xa04343a240a2a492a372a07232a0a270421021ba42a940a990a79276907672b597a2a372a451a051405176b0a1b072a032a0ba70a370a270b17075ba50a7927697a290a270a2a0726072b052b271b071a051a1b071b072a0ba70a270))).map Grid.toRows)
private def box30328_10_gram87_run64 : Option (Grid 12) := box30328_10_gram87_run64Rows.map Grid.ofRows
private theorem box30328_10_gram87_run64_eq : (box30328_10_gram87_run32.bind (run row30328Orientation.signs 32 0xa04343a240a2a492a372a07232a0a270421021ba42a940a990a79276907672b597a2a372a451a051405176b0a1b072a032a0ba70a370a270b17075ba50a7927697a290a270a2a0726072b052b271b071a051a1b071b072a0ba70a270)) = box30328_10_gram87_run64 := by decide +kernel

private def box30328_10_gram87_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram87_run64.bind (run row30328Orientation.signs 14 0xa04343a240a2a492a372a07232a0a270421021ba42a940a990a79276))).map Grid.toRows)
private def box30328_10_gram87_run96 : Option (Grid 12) := box30328_10_gram87_run96Rows.map Grid.ofRows
private theorem box30328_10_gram87_run96_eq : (box30328_10_gram87_run64.bind (run row30328Orientation.signs 14 0xa04343a240a2a492a372a07232a0a270421021ba42a940a990a79276)) = box30328_10_gram87_run96 := by decide +kernel

private theorem box30328_10_gram87_run : box30328_10_gram86_left.bind (run row30328Orientation.signs 110 0xa04343a240a2a492a372a07232a0a270421021ba42a940a990a79276907672b597a2a372a451a051405176b0a1b072a032a0ba70a370a270b17075ba50a7927697a290a270a2a0726072b052b271b071a051a1b071b072a0ba70a2702170712092a672b571a5b0a570a2a672a072b052b271a051a1b072a0ba70a67072b571a5b0a5a0726072b052b271a051a1b072a0ba702170712072b5b2a571a5b0a5a072a05172a0ba70a120a072b052a05172a072b5a1b5b2a5a07272a0ba70a072b052a05172b5a1b5b2a5ba70b0a5a072b052a05172b5a1b5b2a572a5ba75) = box30328_10_gram87_run96 :=
  run_from_eq row30328Orientation.signs 32 78 0xa04343a240a2a492a372a07232a0a270421021ba42a940a990a79276907672b597a2a372a451a051405176b0a1b072a032a0ba70a370a270b17075ba50a7927697a290a270a2a0726072b052b271b071a051a1b071b072a0ba70a2702170712092a672b571a5b0a570a2a672a072b052b271a051a1b072a0ba70a67072b571a5b0a5a0726072b052b271a051a1b072a0ba702170712072b5b2a571a5b0a5a072a05172a0ba70a120a072b052a05172a072b5a1b5b2a5a07272a0ba70a072b052a05172b5a1b5b2a5ba70b0a5a072b052a05172b5a1b5b2a572a5ba75 box30328_10_gram87_run0_eq (run_from_eq row30328Orientation.signs 32 46 0xa04343a240a2a492a372a07232a0a270421021ba42a940a990a79276907672b597a2a372a451a051405176b0a1b072a032a0ba70a370a270b17075ba50a7927697a290a270a2a0726072b052b271b071a051a1b071b072a0ba70a2702170712092a672b571a5b0a570a2a672a072b052b271a051a1b072a0ba70a67072b571a5b0a5a0726072b052b271a051a1b072a0ba702170712072b5b2a571a5 box30328_10_gram87_run32_eq (run_from_eq row30328Orientation.signs 32 14 0xa04343a240a2a492a372a07232a0a270421021ba42a940a990a79276907672b597a2a372a451a051405176b0a1b072a032a0ba70a370a270b17075ba50a7927697a290a270a2a0726072b052b271b071a051a1b071b072a0ba70a270 box30328_10_gram87_run64_eq (box30328_10_gram87_run96_eq)))

def box30328_10_gram87 : Tree 12 := .close 110 0xa04343a240a2a492a372a07232a0a270421021ba42a940a990a79276907672b597a2a372a451a051405176b0a1b072a032a0ba70a370a270b17075ba50a7927697a290a270a2a0726072b052b271b071a051a1b071b072a0ba70a2702170712092a672b571a5b0a570a2a672a072b052b271a051a1b072a0ba70a67072b571a5b0a5a0726072b052b271a051a1b072a0ba702170712072b5b2a571a5b0a5a072a05172a0ba70a120a072b052a05172a072b5a1b5b2a5a07272a0ba70a072b052a05172b5a1b5b2a5ba70b0a5a072b052a05172b5a1b5b2a572a5ba75
private theorem box30328_10_gram87_checked : box30328_10_gram87.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram86_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram87_run (by decide +kernel)

private def box30328_10_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram86_right.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_10_gram88_run0 : Option (Grid 12) := box30328_10_gram88_run0Rows.map Grid.ofRows
private theorem box30328_10_gram88_run0_eq : (box30328_10_gram86_right.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_10_gram88_run0 := by decide +kernel

private theorem box30328_10_gram88_run : box30328_10_gram86_right.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_10_gram88_run0 :=
  box30328_10_gram88_run0_eq

private def box30328_10_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram88_run0 0 0 0 5 (135756195730783) false).map Grid.toRows)
private def box30328_10_gram88_left : Option (Grid 12) := box30328_10_gram88_leftRows.map Grid.ofRows
private theorem box30328_10_gram88_left_eq : splitChild? row30328Orientation.signs box30328_10_gram88_run0 0 0 0 5 (135756195730783) false = box30328_10_gram88_left := by decide +kernel

private def box30328_10_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram88_run0 0 0 0 5 (135756195730783) true).map Grid.toRows)
private def box30328_10_gram88_right : Option (Grid 12) := box30328_10_gram88_rightRows.map Grid.ofRows
private theorem box30328_10_gram88_right_eq : splitChild? row30328Orientation.signs box30328_10_gram88_run0 0 0 0 5 (135756195730783) true = box30328_10_gram88_right := by decide +kernel

private def box30328_10_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram88_left.bind (run row30328Orientation.signs 10 0xa210a0b7a0b5b075b052b210b0a7b052a0512150))).map Grid.toRows)
private def box30328_10_gram89_run0 : Option (Grid 12) := box30328_10_gram89_run0Rows.map Grid.ofRows
private theorem box30328_10_gram89_run0_eq : (box30328_10_gram88_left.bind (run row30328Orientation.signs 10 0xa210a0b7a0b5b075b052b210b0a7b052a0512150)) = box30328_10_gram89_run0 := by decide +kernel

private theorem box30328_10_gram89_run : box30328_10_gram88_left.bind (run row30328Orientation.signs 10 0xa210a0b7a0b5b075b052b210b0a7b052a0512150) = box30328_10_gram89_run0 :=
  box30328_10_gram89_run0_eq

def box30328_10_gram89 : Tree 12 := .close 10 0xa210a0b7a0b5b075b052b210b0a7b052a0512150
private theorem box30328_10_gram89_checked : box30328_10_gram89.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram88_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram89_run (by decide +kernel)

private def box30328_10_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram88_right.bind (run row30328Orientation.signs 12 0x72a0a07272a0712072b5a0b571a5a152b052b251a0512150))).map Grid.toRows)
private def box30328_10_gram90_run0 : Option (Grid 12) := box30328_10_gram90_run0Rows.map Grid.ofRows
private theorem box30328_10_gram90_run0_eq : (box30328_10_gram88_right.bind (run row30328Orientation.signs 12 0x72a0a07272a0712072b5a0b571a5a152b052b251a0512150)) = box30328_10_gram90_run0 := by decide +kernel

private theorem box30328_10_gram90_run : box30328_10_gram88_right.bind (run row30328Orientation.signs 12 0x72a0a07272a0712072b5a0b571a5a152b052b251a0512150) = box30328_10_gram90_run0 :=
  box30328_10_gram90_run0_eq

private def box30328_10_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram90_run0 0 0 0 7 (42338082536305) false).map Grid.toRows)
private def box30328_10_gram90_left : Option (Grid 12) := box30328_10_gram90_leftRows.map Grid.ofRows
private theorem box30328_10_gram90_left_eq : splitChild? row30328Orientation.signs box30328_10_gram90_run0 0 0 0 7 (42338082536305) false = box30328_10_gram90_left := by decide +kernel

private def box30328_10_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram90_run0 0 0 0 7 (42338082536305) true).map Grid.toRows)
private def box30328_10_gram90_right : Option (Grid 12) := box30328_10_gram90_rightRows.map Grid.ofRows
private theorem box30328_10_gram90_right_eq : splitChild? row30328Orientation.signs box30328_10_gram90_run0 0 0 0 7 (42338082536305) true = box30328_10_gram90_right := by decide +kernel

private def box30328_10_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram90_left.bind (run row30328Orientation.signs 9 0x10b7b0a771a5b075a172b052b27171207210))).map Grid.toRows)
private def box30328_10_gram91_run0 : Option (Grid 12) := box30328_10_gram91_run0Rows.map Grid.ofRows
private theorem box30328_10_gram91_run0_eq : (box30328_10_gram90_left.bind (run row30328Orientation.signs 9 0x10b7b0a771a5b075a172b052b27171207210)) = box30328_10_gram91_run0 := by decide +kernel

private theorem box30328_10_gram91_run : box30328_10_gram90_left.bind (run row30328Orientation.signs 9 0x10b7b0a771a5b075a172b052b27171207210) = box30328_10_gram91_run0 :=
  box30328_10_gram91_run0_eq

def box30328_10_gram91 : Tree 12 := .close 9 0x10b7b0a771a5b075a172b052b27171207210
private theorem box30328_10_gram91_checked : box30328_10_gram91.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram90_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram91_run (by decide +kernel)

private theorem box30328_10_gram92_run : box30328_10_gram90_right.bind (run row30328Orientation.signs 0 0x0) = box30328_10_gram90_right :=
  run_from_zero row30328Orientation.signs 0 box30328_10_gram90_right

private def box30328_10_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram90_right 0 0 5 7 (-139057128377980) false).map Grid.toRows)
private def box30328_10_gram92_left : Option (Grid 12) := box30328_10_gram92_leftRows.map Grid.ofRows
private theorem box30328_10_gram92_left_eq : splitChild? row30328Orientation.signs box30328_10_gram90_right 0 0 5 7 (-139057128377980) false = box30328_10_gram92_left := by decide +kernel

private def box30328_10_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_10_gram90_right 0 0 5 7 (-139057128377980) true).map Grid.toRows)
private def box30328_10_gram92_right : Option (Grid 12) := box30328_10_gram92_rightRows.map Grid.ofRows
private theorem box30328_10_gram92_right_eq : splitChild? row30328Orientation.signs box30328_10_gram90_right 0 0 5 7 (-139057128377980) true = box30328_10_gram92_right := by decide +kernel

private def box30328_10_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram92_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_10_gram93_run0 : Option (Grid 12) := box30328_10_gram93_run0Rows.map Grid.ofRows
private theorem box30328_10_gram93_run0_eq : (box30328_10_gram92_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75)) = box30328_10_gram93_run0 := by decide +kernel

private theorem box30328_10_gram93_run : box30328_10_gram92_left.bind (run row30328Orientation.signs 8 0xa075a072a051725072b5a1b5b2a5ba75) = box30328_10_gram93_run0 :=
  box30328_10_gram93_run0_eq

def box30328_10_gram93 : Tree 12 := .close 8 0xa075a072a051725072b5a1b5b2a5ba75
private theorem box30328_10_gram93_checked : box30328_10_gram93.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram92_left = true :=
  Tree.checkToFrom_close_eq box30328_10_gram93_run (by decide +kernel)

private def box30328_10_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_10_gram92_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_10_gram94_run0 : Option (Grid 12) := box30328_10_gram94_run0Rows.map Grid.ofRows
private theorem box30328_10_gram94_run0_eq : (box30328_10_gram92_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75)) = box30328_10_gram94_run0 := by decide +kernel

private theorem box30328_10_gram94_run : box30328_10_gram92_right.bind (run row30328Orientation.signs 7 0x51707150712072b5b2a571a5ba75) = box30328_10_gram94_run0 :=
  box30328_10_gram94_run0_eq

def box30328_10_gram94 : Tree 12 := .close 7 0x51707150712072b5b2a571a5ba75
private theorem box30328_10_gram94_checked : box30328_10_gram94.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram92_right = true :=
  Tree.checkToFrom_close_eq box30328_10_gram94_run (by decide +kernel)

def box30328_10_gram92 : Tree 12 := .split 0 0x0 5 7 (-139057128377980) box30328_10_gram93 box30328_10_gram94
private theorem box30328_10_gram92_checked : box30328_10_gram92.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram90_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram92_run box30328_10_gram92_left_eq box30328_10_gram92_right_eq box30328_10_gram93_checked box30328_10_gram94_checked

def box30328_10_gram90 : Tree 12 := .split 12 0x72a0a07272a0712072b5a0b571a5a152b052b251a0512150 0 7 (42338082536305) box30328_10_gram91 box30328_10_gram92
private theorem box30328_10_gram90_checked : box30328_10_gram90.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram88_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram90_run box30328_10_gram90_left_eq box30328_10_gram90_right_eq box30328_10_gram91_checked box30328_10_gram92_checked

def box30328_10_gram88 : Tree 12 := .split 2 0xa1b5ba75 0 5 (135756195730783) box30328_10_gram89 box30328_10_gram90
private theorem box30328_10_gram88_checked : box30328_10_gram88.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram86_right = true :=
  Tree.checkToFrom_split_eq box30328_10_gram88_run box30328_10_gram88_left_eq box30328_10_gram88_right_eq box30328_10_gram89_checked box30328_10_gram90_checked

def box30328_10_gram86 : Tree 12 := .split 0 0x0 5 7 (-161311345794201) box30328_10_gram87 box30328_10_gram88
theorem box30328_10_gram86_checked : box30328_10_gram86.checkToFrom row30328Orientation.signs (fun _ => false) box30328_10_gram85_left = true :=
  Tree.checkToFrom_split_eq box30328_10_gram86_run box30328_10_gram86_left_eq box30328_10_gram86_right_eq box30328_10_gram87_checked box30328_10_gram88_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
