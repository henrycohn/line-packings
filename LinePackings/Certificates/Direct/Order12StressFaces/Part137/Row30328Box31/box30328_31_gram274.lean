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
private def box30328_31_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram273_left.bind (run row30328Orientation.signs 5 0xa0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_31_gram274_run0 : Option (Grid 12) := box30328_31_gram274_run0Rows.map Grid.ofRows
private theorem box30328_31_gram274_run0_eq : (box30328_31_gram273_left.bind (run row30328Orientation.signs 5 0xa0b5b0a5b052a0512150)) = box30328_31_gram274_run0 := by decide +kernel

private theorem box30328_31_gram274_run : box30328_31_gram273_left.bind (run row30328Orientation.signs 5 0xa0b5b0a5b052a0512150) = box30328_31_gram274_run0 :=
  box30328_31_gram274_run0_eq

private def box30328_31_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram274_run0 0 0 0 7 (52835198318171) false).map Grid.toRows)
private def box30328_31_gram274_left : Option (Grid 12) := box30328_31_gram274_leftRows.map Grid.ofRows
private theorem box30328_31_gram274_left_eq : splitChild? row30328Orientation.signs box30328_31_gram274_run0 0 0 0 7 (52835198318171) false = box30328_31_gram274_left := by decide +kernel

private def box30328_31_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram274_run0 0 0 0 7 (52835198318171) true).map Grid.toRows)
private def box30328_31_gram274_right : Option (Grid 12) := box30328_31_gram274_rightRows.map Grid.ofRows
private theorem box30328_31_gram274_right_eq : splitChild? row30328Orientation.signs box30328_31_gram274_run0 0 0 0 7 (52835198318171) true = box30328_31_gram274_right := by decide +kernel

private def box30328_31_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram274_left.bind (run row30328Orientation.signs 32 0x7064748343a270a2a492a46174614061a051405174b0a1b071b061b032a0a370a270b1706410421064a942a961a940a990a750a792a690a69176907672b571a570a5876597a2a672657291726172a07260726052b071a451a0514051a6b076b075b065b0a1b097a072a0ba70a270b17050a792a672b570b571a590a2a672a0726072b052b071a05171b075a0b2a072a0a670a270b170217092a672b571a5b0a5a672a172a0726072b052b271a05172a0ba70a120712072b5b2a571a5a172a072b052b271ba7071207210))).map Grid.toRows)
private def box30328_31_gram275_run0 : Option (Grid 12) := box30328_31_gram275_run0Rows.map Grid.ofRows
private theorem box30328_31_gram275_run0_eq : (box30328_31_gram274_left.bind (run row30328Orientation.signs 32 0x7064748343a270a2a492a46174614061a051405174b0a1b071b061b032a0a370a270b1706410421064a942a961a940a990a750a792a690a69176907672b571a570a5876597a2a672657291726172a07260726052b071a451a0514051a6b076b075b065b0a1b097a072a0ba70a270b17050a792a672b570b571a590a2a672a0726072b052b071a05171b075a0b2a072a0a670a270b170217092a672b571a5b0a5a672a172a0726072b052b271a05172a0ba70a120712072b5b2a571a5a172a072b052b271ba7071207210)) = box30328_31_gram275_run0 := by decide +kernel

private def box30328_31_gram275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram275_run0.bind (run row30328Orientation.signs 32 0x7064748343a270a2a492a46174614061a051405174b0a1b071b061b032a0a370a270b1706410421064a942a961a940a990a750a792a690a69176907672b571a570a5876597a2a672657291726172a07260726052b071a451a0514051a6b076b075b065b0a1b097a072a0ba70a270b17050a792a672b570b571a590a2a672a0726072b052b071a05171b0))).map Grid.toRows)
private def box30328_31_gram275_run32 : Option (Grid 12) := box30328_31_gram275_run32Rows.map Grid.ofRows
private theorem box30328_31_gram275_run32_eq : (box30328_31_gram275_run0.bind (run row30328Orientation.signs 32 0x7064748343a270a2a492a46174614061a051405174b0a1b071b061b032a0a370a270b1706410421064a942a961a940a990a750a792a690a69176907672b571a570a5876597a2a672657291726172a07260726052b071a451a0514051a6b076b075b065b0a1b097a072a0ba70a270b17050a792a672b570b571a590a2a672a0726072b052b071a05171b0)) = box30328_31_gram275_run32 := by decide +kernel

private def box30328_31_gram275_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram275_run32.bind (run row30328Orientation.signs 32 0x7064748343a270a2a492a46174614061a051405174b0a1b071b061b032a0a370a270b1706410421064a942a961a940a990a750a792a690a69176907672b571a570a5876597a2a6726572))).map Grid.toRows)
private def box30328_31_gram275_run64 : Option (Grid 12) := box30328_31_gram275_run64Rows.map Grid.ofRows
private theorem box30328_31_gram275_run64_eq : (box30328_31_gram275_run32.bind (run row30328Orientation.signs 32 0x7064748343a270a2a492a46174614061a051405174b0a1b071b061b032a0a370a270b1706410421064a942a961a940a990a750a792a690a69176907672b571a570a5876597a2a6726572)) = box30328_31_gram275_run64 := by decide +kernel

private def box30328_31_gram275_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram275_run64.bind (run row30328Orientation.signs 5 0x7064748343a270a2a492))).map Grid.toRows)
private def box30328_31_gram275_run96 : Option (Grid 12) := box30328_31_gram275_run96Rows.map Grid.ofRows
private theorem box30328_31_gram275_run96_eq : (box30328_31_gram275_run64.bind (run row30328Orientation.signs 5 0x7064748343a270a2a492)) = box30328_31_gram275_run96 := by decide +kernel

private theorem box30328_31_gram275_run : box30328_31_gram274_left.bind (run row30328Orientation.signs 101 0x7064748343a270a2a492a46174614061a051405174b0a1b071b061b032a0a370a270b1706410421064a942a961a940a990a750a792a690a69176907672b571a570a5876597a2a672657291726172a07260726052b071a451a0514051a6b076b075b065b0a1b097a072a0ba70a270b17050a792a672b570b571a590a2a672a0726072b052b071a05171b075a0b2a072a0a670a270b170217092a672b571a5b0a5a672a172a0726072b052b271a05172a0ba70a120712072b5b2a571a5a172a072b052b271ba7071207210) = box30328_31_gram275_run96 :=
  run_from_eq row30328Orientation.signs 32 69 0x7064748343a270a2a492a46174614061a051405174b0a1b071b061b032a0a370a270b1706410421064a942a961a940a990a750a792a690a69176907672b571a570a5876597a2a672657291726172a07260726052b071a451a0514051a6b076b075b065b0a1b097a072a0ba70a270b17050a792a672b570b571a590a2a672a0726072b052b071a05171b075a0b2a072a0a670a270b170217092a672b571a5b0a5a672a172a0726072b052b271a05172a0ba70a120712072b5b2a571a5a172a072b052b271ba7071207210 box30328_31_gram275_run0_eq (run_from_eq row30328Orientation.signs 32 37 0x7064748343a270a2a492a46174614061a051405174b0a1b071b061b032a0a370a270b1706410421064a942a961a940a990a750a792a690a69176907672b571a570a5876597a2a672657291726172a07260726052b071a451a0514051a6b076b075b065b0a1b097a072a0ba70a270b17050a792a672b570b571a590a2a672a0726072b052b071a05171b0 box30328_31_gram275_run32_eq (run_from_eq row30328Orientation.signs 32 5 0x7064748343a270a2a492a46174614061a051405174b0a1b071b061b032a0a370a270b1706410421064a942a961a940a990a750a792a690a69176907672b571a570a5876597a2a6726572 box30328_31_gram275_run64_eq (box30328_31_gram275_run96_eq)))

def box30328_31_gram275 : Tree 12 := .close 101 0x7064748343a270a2a492a46174614061a051405174b0a1b071b061b032a0a370a270b1706410421064a942a961a940a990a750a792a690a69176907672b571a570a5876597a2a672657291726172a07260726052b071a451a0514051a6b076b075b065b0a1b097a072a0ba70a270b17050a792a672b570b571a590a2a672a0726072b052b071a05171b075a0b2a072a0a670a270b170217092a672b571a5b0a5a672a172a0726072b052b271a05172a0ba70a120712072b5b2a571a5a172a072b052b271ba7071207210
private theorem box30328_31_gram275_checked : box30328_31_gram275.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram274_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram275_run (by decide +kernel)

private theorem box30328_31_gram276_run : box30328_31_gram274_right.bind (run row30328Orientation.signs 0 0x0) = box30328_31_gram274_right :=
  run_from_zero row30328Orientation.signs 0 box30328_31_gram274_right

private def box30328_31_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram274_right 0 0 5 7 (-190008291879914) false).map Grid.toRows)
private def box30328_31_gram276_left : Option (Grid 12) := box30328_31_gram276_leftRows.map Grid.ofRows
private theorem box30328_31_gram276_left_eq : splitChild? row30328Orientation.signs box30328_31_gram274_right 0 0 5 7 (-190008291879914) false = box30328_31_gram276_left := by decide +kernel

private def box30328_31_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram274_right 0 0 5 7 (-190008291879914) true).map Grid.toRows)
private def box30328_31_gram276_right : Option (Grid 12) := box30328_31_gram276_rightRows.map Grid.ofRows
private theorem box30328_31_gram276_right_eq : splitChild? row30328Orientation.signs box30328_31_gram274_right 0 0 5 7 (-190008291879914) true = box30328_31_gram276_right := by decide +kernel

private def box30328_31_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram276_left.bind (run row30328Orientation.signs 15 0x71a5a17272b5b27171b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_31_gram277_run0 : Option (Grid 12) := box30328_31_gram277_run0Rows.map Grid.ofRows
private theorem box30328_31_gram277_run0_eq : (box30328_31_gram276_left.bind (run row30328Orientation.signs 15 0x71a5a17272b5b27171b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75)) = box30328_31_gram277_run0 := by decide +kernel

private theorem box30328_31_gram277_run : box30328_31_gram276_left.bind (run row30328Orientation.signs 15 0x71a5a17272b5b27171b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75) = box30328_31_gram277_run0 :=
  box30328_31_gram277_run0_eq

private def box30328_31_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram277_run0 0 0 0 5 (131267027983804) false).map Grid.toRows)
private def box30328_31_gram277_left : Option (Grid 12) := box30328_31_gram277_leftRows.map Grid.ofRows
private theorem box30328_31_gram277_left_eq : splitChild? row30328Orientation.signs box30328_31_gram277_run0 0 0 0 5 (131267027983804) false = box30328_31_gram277_left := by decide +kernel

private def box30328_31_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram277_run0 0 0 0 5 (131267027983804) true).map Grid.toRows)
private def box30328_31_gram277_right : Option (Grid 12) := box30328_31_gram277_rightRows.map Grid.ofRows
private theorem box30328_31_gram277_right_eq : splitChild? row30328Orientation.signs box30328_31_gram277_run0 0 0 0 5 (131267027983804) true = box30328_31_gram277_right := by decide +kernel

private def box30328_31_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram277_left.bind (run row30328Orientation.signs 15 0x92a66052a6b065b0a8b5a672a0726072b071ba707120b0524251a0512150))).map Grid.toRows)
private def box30328_31_gram278_run0 : Option (Grid 12) := box30328_31_gram278_run0Rows.map Grid.ofRows
private theorem box30328_31_gram278_run0_eq : (box30328_31_gram277_left.bind (run row30328Orientation.signs 15 0x92a66052a6b065b0a8b5a672a0726072b071ba707120b0524251a0512150)) = box30328_31_gram278_run0 := by decide +kernel

private theorem box30328_31_gram278_run : box30328_31_gram277_left.bind (run row30328Orientation.signs 15 0x92a66052a6b065b0a8b5a672a0726072b071ba707120b0524251a0512150) = box30328_31_gram278_run0 :=
  box30328_31_gram278_run0_eq

private def box30328_31_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram278_run0 0 0 0 7 (64039745413261) false).map Grid.toRows)
private def box30328_31_gram278_left : Option (Grid 12) := box30328_31_gram278_leftRows.map Grid.ofRows
private theorem box30328_31_gram278_left_eq : splitChild? row30328Orientation.signs box30328_31_gram278_run0 0 0 0 7 (64039745413261) false = box30328_31_gram278_left := by decide +kernel

private def box30328_31_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram278_run0 0 0 0 7 (64039745413261) true).map Grid.toRows)
private def box30328_31_gram278_right : Option (Grid 12) := box30328_31_gram278_rightRows.map Grid.ofRows
private theorem box30328_31_gram278_right_eq : splitChild? row30328Orientation.signs box30328_31_gram278_run0 0 0 0 7 (64039745413261) true = box30328_31_gram278_right := by decide +kernel

private def box30328_31_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram278_left.bind (run row30328Orientation.signs 32 0x80434382436142314031317071204310321064a942a940a963b843b882b680b690a69276907672b571a58653637261726052a451a6b076b065b097a075a0b37063703170a1205310b21053b731b7b3a290a2a672a3726372a0726072b071b2a0ba70b370a370a2703270b1703170217071207210))).map Grid.toRows)
private def box30328_31_gram279_run0 : Option (Grid 12) := box30328_31_gram279_run0Rows.map Grid.ofRows
private theorem box30328_31_gram279_run0_eq : (box30328_31_gram278_left.bind (run row30328Orientation.signs 32 0x80434382436142314031317071204310321064a942a940a963b843b882b680b690a69276907672b571a58653637261726052a451a6b076b065b097a075a0b37063703170a1205310b21053b731b7b3a290a2a672a3726372a0726072b071b2a0ba70b370a370a2703270b1703170217071207210)) = box30328_31_gram279_run0 := by decide +kernel

private def box30328_31_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram279_run0.bind (run row30328Orientation.signs 26 0x80434382436142314031317071204310321064a942a940a963b843b882b680b690a69276907672b571a58653637261726052a451))).map Grid.toRows)
private def box30328_31_gram279_run32 : Option (Grid 12) := box30328_31_gram279_run32Rows.map Grid.ofRows
private theorem box30328_31_gram279_run32_eq : (box30328_31_gram279_run0.bind (run row30328Orientation.signs 26 0x80434382436142314031317071204310321064a942a940a963b843b882b680b690a69276907672b571a58653637261726052a451)) = box30328_31_gram279_run32 := by decide +kernel

private theorem box30328_31_gram279_run : box30328_31_gram278_left.bind (run row30328Orientation.signs 58 0x80434382436142314031317071204310321064a942a940a963b843b882b680b690a69276907672b571a58653637261726052a451a6b076b065b097a075a0b37063703170a1205310b21053b731b7b3a290a2a672a3726372a0726072b071b2a0ba70b370a370a2703270b1703170217071207210) = box30328_31_gram279_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x80434382436142314031317071204310321064a942a940a963b843b882b680b690a69276907672b571a58653637261726052a451a6b076b065b097a075a0b37063703170a1205310b21053b731b7b3a290a2a672a3726372a0726072b071b2a0ba70b370a370a2703270b1703170217071207210 box30328_31_gram279_run0_eq (box30328_31_gram279_run32_eq)

def box30328_31_gram279 : Tree 12 := .close 58 0x80434382436142314031317071204310321064a942a940a963b843b882b680b690a69276907672b571a58653637261726052a451a6b076b065b097a075a0b37063703170a1205310b21053b731b7b3a290a2a672a3726372a0726072b071b2a0ba70b370a370a2703270b1703170217071207210
private theorem box30328_31_gram279_checked : box30328_31_gram279.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram278_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram279_run (by decide +kernel)

private def box30328_31_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram278_right.bind (run row30328Orientation.signs 2 0xb3a0a370))).map Grid.toRows)
private def box30328_31_gram280_run0 : Option (Grid 12) := box30328_31_gram280_run0Rows.map Grid.ofRows
private theorem box30328_31_gram280_run0_eq : (box30328_31_gram278_right.bind (run row30328Orientation.signs 2 0xb3a0a370)) = box30328_31_gram280_run0 := by decide +kernel

private theorem box30328_31_gram280_run : box30328_31_gram278_right.bind (run row30328Orientation.signs 2 0xb3a0a370) = box30328_31_gram280_run0 :=
  box30328_31_gram280_run0_eq

private def box30328_31_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram280_run0 0 0 5 7 (-199853574764677) false).map Grid.toRows)
private def box30328_31_gram280_left : Option (Grid 12) := box30328_31_gram280_leftRows.map Grid.ofRows
private theorem box30328_31_gram280_left_eq : splitChild? row30328Orientation.signs box30328_31_gram280_run0 0 0 5 7 (-199853574764677) false = box30328_31_gram280_left := by decide +kernel

private def box30328_31_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram280_run0 0 0 5 7 (-199853574764677) true).map Grid.toRows)
private def box30328_31_gram280_right : Option (Grid 12) := box30328_31_gram280_rightRows.map Grid.ofRows
private theorem box30328_31_gram280_right_eq : splitChild? row30328Orientation.signs box30328_31_gram280_run0 0 0 5 7 (-199853574764677) true = box30328_31_gram280_right := by decide +kernel

private def box30328_31_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram280_left.bind (run row30328Orientation.signs 32 0x807387b064a98052a832a432427163b882b67483865361728732a6b065b063b882b686536372607263b8a85386538253423176b063b843b853b782b68653a37263726072605276b065b0b370b4105310b2103210a6726572a0726072b071a270b17031707120721031b772b571a5ba75))).map Grid.toRows)
private def box30328_31_gram281_run0 : Option (Grid 12) := box30328_31_gram281_run0Rows.map Grid.ofRows
private theorem box30328_31_gram281_run0_eq : (box30328_31_gram280_left.bind (run row30328Orientation.signs 32 0x807387b064a98052a832a432427163b882b67483865361728732a6b065b063b882b686536372607263b8a85386538253423176b063b843b853b782b68653a37263726072605276b065b0b370b4105310b2103210a6726572a0726072b071a270b17031707120721031b772b571a5ba75)) = box30328_31_gram281_run0 := by decide +kernel

private def box30328_31_gram281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram281_run0.bind (run row30328Orientation.signs 24 0x807387b064a98052a832a432427163b882b67483865361728732a6b065b063b882b686536372607263b8a85386538253))).map Grid.toRows)
private def box30328_31_gram281_run32 : Option (Grid 12) := box30328_31_gram281_run32Rows.map Grid.ofRows
private theorem box30328_31_gram281_run32_eq : (box30328_31_gram281_run0.bind (run row30328Orientation.signs 24 0x807387b064a98052a832a432427163b882b67483865361728732a6b065b063b882b686536372607263b8a85386538253)) = box30328_31_gram281_run32 := by decide +kernel

private theorem box30328_31_gram281_run : box30328_31_gram280_left.bind (run row30328Orientation.signs 56 0x807387b064a98052a832a432427163b882b67483865361728732a6b065b063b882b686536372607263b8a85386538253423176b063b843b853b782b68653a37263726072605276b065b0b370b4105310b2103210a6726572a0726072b071a270b17031707120721031b772b571a5ba75) = box30328_31_gram281_run32 :=
  run_from_eq row30328Orientation.signs 32 24 0x807387b064a98052a832a432427163b882b67483865361728732a6b065b063b882b686536372607263b8a85386538253423176b063b843b853b782b68653a37263726072605276b065b0b370b4105310b2103210a6726572a0726072b071a270b17031707120721031b772b571a5ba75 box30328_31_gram281_run0_eq (box30328_31_gram281_run32_eq)

private def box30328_31_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram281_run32 0 0 0 7 (69642018960806) false).map Grid.toRows)
private def box30328_31_gram281_left : Option (Grid 12) := box30328_31_gram281_leftRows.map Grid.ofRows
private theorem box30328_31_gram281_left_eq : splitChild? row30328Orientation.signs box30328_31_gram281_run32 0 0 0 7 (69642018960806) false = box30328_31_gram281_left := by decide +kernel

private def box30328_31_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram281_run32 0 0 0 7 (69642018960806) true).map Grid.toRows)
private def box30328_31_gram281_right : Option (Grid 12) := box30328_31_gram281_rightRows.map Grid.ofRows
private theorem box30328_31_gram281_right_eq : splitChild? row30328Orientation.signs box30328_31_gram281_run32 0 0 0 7 (69642018960806) true = box30328_31_gram281_right := by decide +kernel

private def box30328_31_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram281_left.bind (run row30328Orientation.signs 27 0x764176b074b0b4a0a460746064a9a496a482a6726172a0726072a8324271b071643142314031a6b076b0ba70a270b170317071207210))).map Grid.toRows)
private def box30328_31_gram282_run0 : Option (Grid 12) := box30328_31_gram282_run0Rows.map Grid.ofRows
private theorem box30328_31_gram282_run0_eq : (box30328_31_gram281_left.bind (run row30328Orientation.signs 27 0x764176b074b0b4a0a460746064a9a496a482a6726172a0726072a8324271b071643142314031a6b076b0ba70a270b170317071207210)) = box30328_31_gram282_run0 := by decide +kernel

private theorem box30328_31_gram282_run : box30328_31_gram281_left.bind (run row30328Orientation.signs 27 0x764176b074b0b4a0a460746064a9a496a482a6726172a0726072a8324271b071643142314031a6b076b0ba70a270b170317071207210) = box30328_31_gram282_run0 :=
  box30328_31_gram282_run0_eq

def box30328_31_gram282 : Tree 12 := .close 27 0x764176b074b0b4a0a460746064a9a496a482a6726172a0726072a8324271b071643142314031a6b076b0ba70a270b170317071207210
private theorem box30328_31_gram282_checked : box30328_31_gram282.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram281_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram282_run (by decide +kernel)

private def box30328_31_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram281_right.bind (run row30328Orientation.signs 32 0x326464a342a34263a6436372a43264324271436176b074b0748064a963b8748386534382a37263726172805260528732653242314031a6b076b0a480321063b843b853b782b6807386536072403187b076b0b37063703170))).map Grid.toRows)
private def box30328_31_gram283_run0 : Option (Grid 12) := box30328_31_gram283_run0Rows.map Grid.ofRows
private theorem box30328_31_gram283_run0_eq : (box30328_31_gram281_right.bind (run row30328Orientation.signs 32 0x326464a342a34263a6436372a43264324271436176b074b0748064a963b8748386534382a37263726172805260528732653242314031a6b076b0a480321063b843b853b782b6807386536072403187b076b0b37063703170)) = box30328_31_gram283_run0 := by decide +kernel

private def box30328_31_gram283_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram283_run0.bind (run row30328Orientation.signs 12 0x326464a342a34263a6436372a43264324271436176b074b0))).map Grid.toRows)
private def box30328_31_gram283_run32 : Option (Grid 12) := box30328_31_gram283_run32Rows.map Grid.ofRows
private theorem box30328_31_gram283_run32_eq : (box30328_31_gram283_run0.bind (run row30328Orientation.signs 12 0x326464a342a34263a6436372a43264324271436176b074b0)) = box30328_31_gram283_run32 := by decide +kernel

private theorem box30328_31_gram283_run : box30328_31_gram281_right.bind (run row30328Orientation.signs 44 0x326464a342a34263a6436372a43264324271436176b074b0748064a963b8748386534382a37263726172805260528732653242314031a6b076b0a480321063b843b853b782b6807386536072403187b076b0b37063703170) = box30328_31_gram283_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x326464a342a34263a6436372a43264324271436176b074b0748064a963b8748386534382a37263726172805260528732653242314031a6b076b0a480321063b843b853b782b6807386536072403187b076b0b37063703170 box30328_31_gram283_run0_eq (box30328_31_gram283_run32_eq)

def box30328_31_gram283 : Tree 12 := .close 44 0x326464a342a34263a6436372a43264324271436176b074b0748064a963b8748386534382a37263726172805260528732653242314031a6b076b0a480321063b843b853b782b6807386536072403187b076b0b37063703170
private theorem box30328_31_gram283_checked : box30328_31_gram283.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram281_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram283_run (by decide +kernel)

def box30328_31_gram281 : Tree 12 := .split 56 0x807387b064a98052a832a432427163b882b67483865361728732a6b065b063b882b686536372607263b8a85386538253423176b063b843b853b782b68653a37263726072605276b065b0b370b4105310b2103210a6726572a0726072b071a270b17031707120721031b772b571a5ba75 0 7 (69642018960806) box30328_31_gram282 box30328_31_gram283
private theorem box30328_31_gram281_checked : box30328_31_gram281.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram280_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram281_run box30328_31_gram281_left_eq box30328_31_gram281_right_eq box30328_31_gram282_checked box30328_31_gram283_checked

private def box30328_31_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram280_right.bind (run row30328Orientation.signs 4 0xb0a7ba75b075a075))).map Grid.toRows)
private def box30328_31_gram284_run0 : Option (Grid 12) := box30328_31_gram284_run0Rows.map Grid.ofRows
private theorem box30328_31_gram284_run0_eq : (box30328_31_gram280_right.bind (run row30328Orientation.signs 4 0xb0a7ba75b075a075)) = box30328_31_gram284_run0 := by decide +kernel

private theorem box30328_31_gram284_run : box30328_31_gram280_right.bind (run row30328Orientation.signs 4 0xb0a7ba75b075a075) = box30328_31_gram284_run0 :=
  box30328_31_gram284_run0_eq

def box30328_31_gram284 : Tree 12 := .close 4 0xb0a7ba75b075a075
private theorem box30328_31_gram284_checked : box30328_31_gram284.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram280_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram284_run (by decide +kernel)

def box30328_31_gram280 : Tree 12 := .split 2 0xb3a0a370 5 7 (-199853574764677) box30328_31_gram281 box30328_31_gram284
private theorem box30328_31_gram280_checked : box30328_31_gram280.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram278_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram280_run box30328_31_gram280_left_eq box30328_31_gram280_right_eq box30328_31_gram281_checked box30328_31_gram284_checked

def box30328_31_gram278 : Tree 12 := .split 15 0x92a66052a6b065b0a8b5a672a0726072b071ba707120b0524251a0512150 0 7 (64039745413261) box30328_31_gram279 box30328_31_gram280
private theorem box30328_31_gram278_checked : box30328_31_gram278.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram277_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram278_run box30328_31_gram278_left_eq box30328_31_gram278_right_eq box30328_31_gram279_checked box30328_31_gram280_checked

private def box30328_31_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram277_right.bind (run row30328Orientation.signs 19 0x92a6a6b0a0726072b07171b072a0ba50a8b5a672a072b07171b072a0ba70b0524251a0512150))).map Grid.toRows)
private def box30328_31_gram285_run0 : Option (Grid 12) := box30328_31_gram285_run0Rows.map Grid.ofRows
private theorem box30328_31_gram285_run0_eq : (box30328_31_gram277_right.bind (run row30328Orientation.signs 19 0x92a6a6b0a0726072b07171b072a0ba50a8b5a672a072b07171b072a0ba70b0524251a0512150)) = box30328_31_gram285_run0 := by decide +kernel

private theorem box30328_31_gram285_run : box30328_31_gram277_right.bind (run row30328Orientation.signs 19 0x92a6a6b0a0726072b07171b072a0ba50a8b5a672a072b07171b072a0ba70b0524251a0512150) = box30328_31_gram285_run0 :=
  box30328_31_gram285_run0_eq

private def box30328_31_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram285_run0 0 0 0 7 (64039745413261) false).map Grid.toRows)
private def box30328_31_gram285_left : Option (Grid 12) := box30328_31_gram285_leftRows.map Grid.ofRows
private theorem box30328_31_gram285_left_eq : splitChild? row30328Orientation.signs box30328_31_gram285_run0 0 0 0 7 (64039745413261) false = box30328_31_gram285_left := by decide +kernel

private def box30328_31_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram285_run0 0 0 0 7 (64039745413261) true).map Grid.toRows)
private def box30328_31_gram285_right : Option (Grid 12) := box30328_31_gram285_rightRows.map Grid.ofRows
private theorem box30328_31_gram285_right_eq : splitChild? row30328Orientation.signs box30328_31_gram285_run0 0 0 0 7 (64039745413261) true = box30328_31_gram285_right := by decide +kernel

private def box30328_31_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram285_left.bind (run row30328Orientation.signs 32 0x43717461436163416431637064a961a963b843b8b496749691848653439298729372917261728732a45193416431423187b0a6b076b0a1b0b9a097a093a031708130321061a963b843b882b680b692769176907687b38653a672637291726172a07260726052b071a6b076b065b0a1b071b097a053a0b2a072a032a0b370a37063703170b31053b731b790a26372a0726072b07176b071b0b3a072a0ba70b370a370a2703270b170))).map Grid.toRows)
private def box30328_31_gram286_run0 : Option (Grid 12) := box30328_31_gram286_run0Rows.map Grid.ofRows
private theorem box30328_31_gram286_run0_eq : (box30328_31_gram285_left.bind (run row30328Orientation.signs 32 0x43717461436163416431637064a961a963b843b8b496749691848653439298729372917261728732a45193416431423187b0a6b076b0a1b0b9a097a093a031708130321061a963b843b882b680b692769176907687b38653a672637291726172a07260726052b071a6b076b065b0a1b071b097a053a0b2a072a032a0b370a37063703170b31053b731b790a26372a0726072b07176b071b0b3a072a0ba70b370a370a2703270b170)) = box30328_31_gram286_run0 := by decide +kernel

private def box30328_31_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram286_run0.bind (run row30328Orientation.signs 32 0x43717461436163416431637064a961a963b843b8b496749691848653439298729372917261728732a45193416431423187b0a6b076b0a1b0b9a097a093a031708130321061a963b843b882b680b692769176907687b38653a672637291726172a07260726052b071))).map Grid.toRows)
private def box30328_31_gram286_run32 : Option (Grid 12) := box30328_31_gram286_run32Rows.map Grid.ofRows
private theorem box30328_31_gram286_run32_eq : (box30328_31_gram286_run0.bind (run row30328Orientation.signs 32 0x43717461436163416431637064a961a963b843b8b496749691848653439298729372917261728732a45193416431423187b0a6b076b0a1b0b9a097a093a031708130321061a963b843b882b680b692769176907687b38653a672637291726172a07260726052b071)) = box30328_31_gram286_run32 := by decide +kernel

private def box30328_31_gram286_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram286_run32.bind (run row30328Orientation.signs 20 0x43717461436163416431637064a961a963b843b8b496749691848653439298729372917261728732))).map Grid.toRows)
private def box30328_31_gram286_run64 : Option (Grid 12) := box30328_31_gram286_run64Rows.map Grid.ofRows
private theorem box30328_31_gram286_run64_eq : (box30328_31_gram286_run32.bind (run row30328Orientation.signs 20 0x43717461436163416431637064a961a963b843b8b496749691848653439298729372917261728732)) = box30328_31_gram286_run64 := by decide +kernel

private theorem box30328_31_gram286_run : box30328_31_gram285_left.bind (run row30328Orientation.signs 84 0x43717461436163416431637064a961a963b843b8b496749691848653439298729372917261728732a45193416431423187b0a6b076b0a1b0b9a097a093a031708130321061a963b843b882b680b692769176907687b38653a672637291726172a07260726052b071a6b076b065b0a1b071b097a053a0b2a072a032a0b370a37063703170b31053b731b790a26372a0726072b07176b071b0b3a072a0ba70b370a370a2703270b170) = box30328_31_gram286_run64 :=
  run_from_eq row30328Orientation.signs 32 52 0x43717461436163416431637064a961a963b843b8b496749691848653439298729372917261728732a45193416431423187b0a6b076b0a1b0b9a097a093a031708130321061a963b843b882b680b692769176907687b38653a672637291726172a07260726052b071a6b076b065b0a1b071b097a053a0b2a072a032a0b370a37063703170b31053b731b790a26372a0726072b07176b071b0b3a072a0ba70b370a370a2703270b170 box30328_31_gram286_run0_eq (run_from_eq row30328Orientation.signs 32 20 0x43717461436163416431637064a961a963b843b8b496749691848653439298729372917261728732a45193416431423187b0a6b076b0a1b0b9a097a093a031708130321061a963b843b882b680b692769176907687b38653a672637291726172a07260726052b071 box30328_31_gram286_run32_eq (box30328_31_gram286_run64_eq))

def box30328_31_gram286 : Tree 12 := .close 84 0x43717461436163416431637064a961a963b843b8b496749691848653439298729372917261728732a45193416431423187b0a6b076b0a1b0b9a097a093a031708130321061a963b843b882b680b692769176907687b38653a672637291726172a07260726052b071a6b076b065b0a1b071b097a053a0b2a072a032a0b370a37063703170b31053b731b790a26372a0726072b07176b071b0b3a072a0ba70b370a370a2703270b170
private theorem box30328_31_gram286_checked : box30328_31_gram286.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram285_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram286_run (by decide +kernel)

private def box30328_31_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram285_right.bind (run row30328Orientation.signs 5 0xa85353b7b370b3a0a370))).map Grid.toRows)
private def box30328_31_gram287_run0 : Option (Grid 12) := box30328_31_gram287_run0Rows.map Grid.ofRows
private theorem box30328_31_gram287_run0_eq : (box30328_31_gram285_right.bind (run row30328Orientation.signs 5 0xa85353b7b370b3a0a370)) = box30328_31_gram287_run0 := by decide +kernel

private theorem box30328_31_gram287_run : box30328_31_gram285_right.bind (run row30328Orientation.signs 5 0xa85353b7b370b3a0a370) = box30328_31_gram287_run0 :=
  box30328_31_gram287_run0_eq

private def box30328_31_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram287_run0 0 0 5 7 (-199853574764677) false).map Grid.toRows)
private def box30328_31_gram287_left : Option (Grid 12) := box30328_31_gram287_leftRows.map Grid.ofRows
private theorem box30328_31_gram287_left_eq : splitChild? row30328Orientation.signs box30328_31_gram287_run0 0 0 5 7 (-199853574764677) false = box30328_31_gram287_left := by decide +kernel

private def box30328_31_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram287_run0 0 0 5 7 (-199853574764677) true).map Grid.toRows)
private def box30328_31_gram287_right : Option (Grid 12) := box30328_31_gram287_rightRows.map Grid.ofRows
private theorem box30328_31_gram287_right_eq : splitChild? row30328Orientation.signs box30328_31_gram287_run0 0 0 5 7 (-199853574764677) true = box30328_31_gram287_right := by decide +kernel

private def box30328_31_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram287_left.bind (run row30328Orientation.signs 32 0x741063b853b782b686538253403176b065b0b3706370317063b843b853b782b686536372a07260726052b07176b065b071b0b2a072a0b370b41053103210a0726072b07172a0a270b170317053b731b772b571a5ba75))).map Grid.toRows)
private def box30328_31_gram288_run0 : Option (Grid 12) := box30328_31_gram288_run0Rows.map Grid.ofRows
private theorem box30328_31_gram288_run0_eq : (box30328_31_gram287_left.bind (run row30328Orientation.signs 32 0x741063b853b782b686538253403176b065b0b3706370317063b843b853b782b686536372a07260726052b07176b065b071b0b2a072a0b370b41053103210a0726072b07172a0a270b170317053b731b772b571a5ba75)) = box30328_31_gram288_run0 := by decide +kernel

private def box30328_31_gram288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram288_run0.bind (run row30328Orientation.signs 11 0x741063b853b782b686538253403176b065b0b3706370))).map Grid.toRows)
private def box30328_31_gram288_run32 : Option (Grid 12) := box30328_31_gram288_run32Rows.map Grid.ofRows
private theorem box30328_31_gram288_run32_eq : (box30328_31_gram288_run0.bind (run row30328Orientation.signs 11 0x741063b853b782b686538253403176b065b0b3706370)) = box30328_31_gram288_run32 := by decide +kernel

private theorem box30328_31_gram288_run : box30328_31_gram287_left.bind (run row30328Orientation.signs 43 0x741063b853b782b686538253403176b065b0b3706370317063b843b853b782b686536372a07260726052b07176b065b071b0b2a072a0b370b41053103210a0726072b07172a0a270b170317053b731b772b571a5ba75) = box30328_31_gram288_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x741063b853b782b686538253403176b065b0b3706370317063b843b853b782b686536372a07260726052b07176b065b071b0b2a072a0b370b41053103210a0726072b07172a0a270b170317053b731b772b571a5ba75 box30328_31_gram288_run0_eq (box30328_31_gram288_run32_eq)

private def box30328_31_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram288_run32 0 0 0 5 (136869301531349) false).map Grid.toRows)
private def box30328_31_gram288_left : Option (Grid 12) := box30328_31_gram288_leftRows.map Grid.ofRows
private theorem box30328_31_gram288_left_eq : splitChild? row30328Orientation.signs box30328_31_gram288_run32 0 0 0 5 (136869301531349) false = box30328_31_gram288_left := by decide +kernel

private def box30328_31_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram288_run32 0 0 0 5 (136869301531349) true).map Grid.toRows)
private def box30328_31_gram288_right : Option (Grid 12) := box30328_31_gram288_rightRows.map Grid.ofRows
private theorem box30328_31_gram288_right_eq : splitChild? row30328Orientation.signs box30328_31_gram288_run32 0 0 0 5 (136869301531349) true = box30328_31_gram288_right := by decide +kernel

private def box30328_31_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram288_left.bind (run row30328Orientation.signs 32 0x7621619491849864865391726341643165b071b097a072a03150813064a963b843b853b792a690a2a48286726172a0728052a8328732a4324271423187b0a6b076b0b370a250b150315043b853b782b692a6748386538253a6726572a3726372a0726072805260528732b071a6b076b065b071b072a0b370a250b150321063b882b6a8538653a0726072b052b071a05165b071b072a0a250b15021505310))).map Grid.toRows)
private def box30328_31_gram289_run0 : Option (Grid 12) := box30328_31_gram289_run0Rows.map Grid.ofRows
private theorem box30328_31_gram289_run0_eq : (box30328_31_gram288_left.bind (run row30328Orientation.signs 32 0x7621619491849864865391726341643165b071b097a072a03150813064a963b843b853b792a690a2a48286726172a0728052a8328732a4324271423187b0a6b076b0b370a250b150315043b853b782b692a6748386538253a6726572a3726372a0726072805260528732b071a6b076b065b071b072a0b370a250b150321063b882b6a8538653a0726072b052b071a05165b071b072a0a250b15021505310)) = box30328_31_gram289_run0 := by decide +kernel

private def box30328_31_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram289_run0.bind (run row30328Orientation.signs 32 0x7621619491849864865391726341643165b071b097a072a03150813064a963b843b853b792a690a2a48286726172a0728052a8328732a4324271423187b0a6b076b0b370a250b150315043b853b782b692a6748386538253a6726572a372))).map Grid.toRows)
private def box30328_31_gram289_run32 : Option (Grid 12) := box30328_31_gram289_run32Rows.map Grid.ofRows
private theorem box30328_31_gram289_run32_eq : (box30328_31_gram289_run0.bind (run row30328Orientation.signs 32 0x7621619491849864865391726341643165b071b097a072a03150813064a963b843b853b792a690a2a48286726172a0728052a8328732a4324271423187b0a6b076b0b370a250b150315043b853b782b692a6748386538253a6726572a372)) = box30328_31_gram289_run32 := by decide +kernel

private def box30328_31_gram289_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram289_run32.bind (run row30328Orientation.signs 15 0x7621619491849864865391726341643165b071b097a072a03150813064a9))).map Grid.toRows)
private def box30328_31_gram289_run64 : Option (Grid 12) := box30328_31_gram289_run64Rows.map Grid.ofRows
private theorem box30328_31_gram289_run64_eq : (box30328_31_gram289_run32.bind (run row30328Orientation.signs 15 0x7621619491849864865391726341643165b071b097a072a03150813064a9)) = box30328_31_gram289_run64 := by decide +kernel

private theorem box30328_31_gram289_run : box30328_31_gram288_left.bind (run row30328Orientation.signs 79 0x7621619491849864865391726341643165b071b097a072a03150813064a963b843b853b792a690a2a48286726172a0728052a8328732a4324271423187b0a6b076b0b370a250b150315043b853b782b692a6748386538253a6726572a3726372a0726072805260528732b071a6b076b065b071b072a0b370a250b150321063b882b6a8538653a0726072b052b071a05165b071b072a0a250b15021505310) = box30328_31_gram289_run64 :=
  run_from_eq row30328Orientation.signs 32 47 0x7621619491849864865391726341643165b071b097a072a03150813064a963b843b853b792a690a2a48286726172a0728052a8328732a4324271423187b0a6b076b0b370a250b150315043b853b782b692a6748386538253a6726572a3726372a0726072805260528732b071a6b076b065b071b072a0b370a250b150321063b882b6a8538653a0726072b052b071a05165b071b072a0a250b15021505310 box30328_31_gram289_run0_eq (run_from_eq row30328Orientation.signs 32 15 0x7621619491849864865391726341643165b071b097a072a03150813064a963b843b853b792a690a2a48286726172a0728052a8328732a4324271423187b0a6b076b0b370a250b150315043b853b782b692a6748386538253a6726572a372 box30328_31_gram289_run32_eq (box30328_31_gram289_run64_eq))

def box30328_31_gram289 : Tree 12 := .close 79 0x7621619491849864865391726341643165b071b097a072a03150813064a963b843b853b792a690a2a48286726172a0728052a8328732a4324271423187b0a6b076b0b370a250b150315043b853b782b692a6748386538253a6726572a3726372a0726072805260528732b071a6b076b065b071b072a0b370a250b150321063b882b6a8538653a0726072b052b071a05165b071b072a0a250b15021505310
private theorem box30328_31_gram289_checked : box30328_31_gram289.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram288_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram289_run (by decide +kernel)

private def box30328_31_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram288_right.bind (run row30328Orientation.signs 32 0x764374a2a43243616341643174b064a963b842b6a496b48661848653a48261728152a8326532426164314231a6b076b0a8503150813064a963b843b853b782b686538253a482a672a37263726172607280526052a8324271a6b076b065b071b072a0b370a850a250b150321063b882b6a0b5b0a580738753865382536572a3726072b0528052a051423172a0a250315021505310))).map Grid.toRows)
private def box30328_31_gram290_run0 : Option (Grid 12) := box30328_31_gram290_run0Rows.map Grid.ofRows
private theorem box30328_31_gram290_run0_eq : (box30328_31_gram288_right.bind (run row30328Orientation.signs 32 0x764374a2a43243616341643174b064a963b842b6a496b48661848653a48261728152a8326532426164314231a6b076b0a8503150813064a963b843b853b782b686538253a482a672a37263726172607280526052a8324271a6b076b065b071b072a0b370a850a250b150321063b882b6a0b5b0a580738753865382536572a3726072b0528052a051423172a0a250315021505310)) = box30328_31_gram290_run0 := by decide +kernel

private def box30328_31_gram290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram290_run0.bind (run row30328Orientation.signs 32 0x764374a2a43243616341643174b064a963b842b6a496b48661848653a48261728152a8326532426164314231a6b076b0a8503150813064a963b843b853b782b686538253a482a672a37263726172607280526052))).map Grid.toRows)
private def box30328_31_gram290_run32 : Option (Grid 12) := box30328_31_gram290_run32Rows.map Grid.ofRows
private theorem box30328_31_gram290_run32_eq : (box30328_31_gram290_run0.bind (run row30328Orientation.signs 32 0x764374a2a43243616341643174b064a963b842b6a496b48661848653a48261728152a8326532426164314231a6b076b0a8503150813064a963b843b853b782b686538253a482a672a37263726172607280526052)) = box30328_31_gram290_run32 := by decide +kernel

private def box30328_31_gram290_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram290_run32.bind (run row30328Orientation.signs 10 0x764374a2a43243616341643174b064a963b842b6))).map Grid.toRows)
private def box30328_31_gram290_run64 : Option (Grid 12) := box30328_31_gram290_run64Rows.map Grid.ofRows
private theorem box30328_31_gram290_run64_eq : (box30328_31_gram290_run32.bind (run row30328Orientation.signs 10 0x764374a2a43243616341643174b064a963b842b6)) = box30328_31_gram290_run64 := by decide +kernel

private theorem box30328_31_gram290_run : box30328_31_gram288_right.bind (run row30328Orientation.signs 74 0x764374a2a43243616341643174b064a963b842b6a496b48661848653a48261728152a8326532426164314231a6b076b0a8503150813064a963b843b853b782b686538253a482a672a37263726172607280526052a8324271a6b076b065b071b072a0b370a850a250b150321063b882b6a0b5b0a580738753865382536572a3726072b0528052a051423172a0a250315021505310) = box30328_31_gram290_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0x764374a2a43243616341643174b064a963b842b6a496b48661848653a48261728152a8326532426164314231a6b076b0a8503150813064a963b843b853b782b686538253a482a672a37263726172607280526052a8324271a6b076b065b071b072a0b370a850a250b150321063b882b6a0b5b0a580738753865382536572a3726072b0528052a051423172a0a250315021505310 box30328_31_gram290_run0_eq (run_from_eq row30328Orientation.signs 32 10 0x764374a2a43243616341643174b064a963b842b6a496b48661848653a48261728152a8326532426164314231a6b076b0a8503150813064a963b843b853b782b686538253a482a672a37263726172607280526052 box30328_31_gram290_run32_eq (box30328_31_gram290_run64_eq))

def box30328_31_gram290 : Tree 12 := .close 74 0x764374a2a43243616341643174b064a963b842b6a496b48661848653a48261728152a8326532426164314231a6b076b0a8503150813064a963b843b853b782b686538253a482a672a37263726172607280526052a8324271a6b076b065b071b072a0b370a850a250b150321063b882b6a0b5b0a580738753865382536572a3726072b0528052a051423172a0a250315021505310
private theorem box30328_31_gram290_checked : box30328_31_gram290.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram288_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram290_run (by decide +kernel)

def box30328_31_gram288 : Tree 12 := .split 43 0x741063b853b782b686538253403176b065b0b3706370317063b843b853b782b686536372a07260726052b07176b065b071b0b2a072a0b370b41053103210a0726072b07172a0a270b170317053b731b772b571a5ba75 0 5 (136869301531349) box30328_31_gram289 box30328_31_gram290
private theorem box30328_31_gram288_checked : box30328_31_gram288.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram287_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram288_run box30328_31_gram288_left_eq box30328_31_gram288_right_eq box30328_31_gram289_checked box30328_31_gram290_checked

private def box30328_31_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram287_right.bind (run row30328Orientation.signs 32 0x918498729172873297a0813081b782b680b692a6876586538253a6726372907260726052a6b076b065b071b097a072a05310321063b882b692a6b275865390a2a67265726372a0726072b071a6b065b071b072a0a2703270b170317086ba53b731b7b0a772b571a5ba75))).map Grid.toRows)
private def box30328_31_gram291_run0 : Option (Grid 12) := box30328_31_gram291_run0Rows.map Grid.ofRows
private theorem box30328_31_gram291_run0_eq : (box30328_31_gram287_right.bind (run row30328Orientation.signs 32 0x918498729172873297a0813081b782b680b692a6876586538253a6726372907260726052a6b076b065b071b097a072a05310321063b882b692a6b275865390a2a67265726372a0726072b071a6b065b071b072a0a2703270b170317086ba53b731b7b0a772b571a5ba75)) = box30328_31_gram291_run0 := by decide +kernel

private def box30328_31_gram291_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram291_run0.bind (run row30328Orientation.signs 21 0x918498729172873297a0813081b782b680b692a6876586538253a6726372907260726052a6b076b065b0))).map Grid.toRows)
private def box30328_31_gram291_run32 : Option (Grid 12) := box30328_31_gram291_run32Rows.map Grid.ofRows
private theorem box30328_31_gram291_run32_eq : (box30328_31_gram291_run0.bind (run row30328Orientation.signs 21 0x918498729172873297a0813081b782b680b692a6876586538253a6726372907260726052a6b076b065b0)) = box30328_31_gram291_run32 := by decide +kernel

private theorem box30328_31_gram291_run : box30328_31_gram287_right.bind (run row30328Orientation.signs 53 0x918498729172873297a0813081b782b680b692a6876586538253a6726372907260726052a6b076b065b071b097a072a05310321063b882b692a6b275865390a2a67265726372a0726072b071a6b065b071b072a0a2703270b170317086ba53b731b7b0a772b571a5ba75) = box30328_31_gram291_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x918498729172873297a0813081b782b680b692a6876586538253a6726372907260726052a6b076b065b071b097a072a05310321063b882b692a6b275865390a2a67265726372a0726072b071a6b065b071b072a0a2703270b170317086ba53b731b7b0a772b571a5ba75 box30328_31_gram291_run0_eq (box30328_31_gram291_run32_eq)

def box30328_31_gram291 : Tree 12 := .close 53 0x918498729172873297a0813081b782b680b692a6876586538253a6726372907260726052a6b076b065b071b097a072a05310321063b882b692a6b275865390a2a67265726372a0726072b071a6b065b071b072a0a2703270b170317086ba53b731b7b0a772b571a5ba75
private theorem box30328_31_gram291_checked : box30328_31_gram291.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram287_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram291_run (by decide +kernel)

def box30328_31_gram287 : Tree 12 := .split 5 0xa85353b7b370b3a0a370 5 7 (-199853574764677) box30328_31_gram288 box30328_31_gram291
private theorem box30328_31_gram287_checked : box30328_31_gram287.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram285_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram287_run box30328_31_gram287_left_eq box30328_31_gram287_right_eq box30328_31_gram288_checked box30328_31_gram291_checked

def box30328_31_gram285 : Tree 12 := .split 19 0x92a6a6b0a0726072b07171b072a0ba50a8b5a672a072b07171b072a0ba70b0524251a0512150 0 7 (64039745413261) box30328_31_gram286 box30328_31_gram287
private theorem box30328_31_gram285_checked : box30328_31_gram285.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram277_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram285_run box30328_31_gram285_left_eq box30328_31_gram285_right_eq box30328_31_gram286_checked box30328_31_gram287_checked

def box30328_31_gram277 : Tree 12 := .split 15 0x71a5a17272b5b27171b072a071a5b0a5a072b052a05172b5a1b5b2a5ba75 0 5 (131267027983804) box30328_31_gram278 box30328_31_gram285
private theorem box30328_31_gram277_checked : box30328_31_gram277.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram276_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram277_run box30328_31_gram277_left_eq box30328_31_gram277_right_eq box30328_31_gram278_checked box30328_31_gram285_checked

private def box30328_31_gram292_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram276_right.bind (run row30328Orientation.signs 28 0x50a770a5a075a072a05175b072a0a27050b770b5a072b071a051b170712072b571a5a172b052b27171207210b0a772b571a5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_31_gram292_run0 : Option (Grid 12) := box30328_31_gram292_run0Rows.map Grid.ofRows
private theorem box30328_31_gram292_run0_eq : (box30328_31_gram276_right.bind (run row30328Orientation.signs 28 0x50a770a5a075a072a05175b072a0a27050b770b5a072b071a051b170712072b571a5a172b052b27171207210b0a772b571a5a1b5b2a5ba75)) = box30328_31_gram292_run0 := by decide +kernel

private theorem box30328_31_gram292_run : box30328_31_gram276_right.bind (run row30328Orientation.signs 28 0x50a770a5a075a072a05175b072a0a27050b770b5a072b071a051b170712072b571a5a172b052b27171207210b0a772b571a5a1b5b2a5ba75) = box30328_31_gram292_run0 :=
  box30328_31_gram292_run0_eq

def box30328_31_gram292 : Tree 12 := .close 28 0x50a770a5a075a072a05175b072a0a27050b770b5a072b071a051b170712072b571a5a172b052b27171207210b0a772b571a5a1b5b2a5ba75
private theorem box30328_31_gram292_checked : box30328_31_gram292.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram276_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram292_run (by decide +kernel)

def box30328_31_gram276 : Tree 12 := .split 0 0x0 5 7 (-190008291879914) box30328_31_gram277 box30328_31_gram292
private theorem box30328_31_gram276_checked : box30328_31_gram276.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram274_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram276_run box30328_31_gram276_left_eq box30328_31_gram276_right_eq box30328_31_gram277_checked box30328_31_gram292_checked

def box30328_31_gram274 : Tree 12 := .split 5 0xa0b5b0a5b052a0512150 0 7 (52835198318171) box30328_31_gram275 box30328_31_gram276
theorem box30328_31_gram274_checked : box30328_31_gram274.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram273_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram274_run box30328_31_gram274_left_eq box30328_31_gram274_right_eq box30328_31_gram275_checked box30328_31_gram276_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
