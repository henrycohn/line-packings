module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box19.Bounds

/-! # Gram checks for row 30328 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_19_gram126_run : box30328_19_gram125_left.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram125_left :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram125_left

private def box30328_19_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram125_left 0 0 5 7 (-164970399199245) false).map Grid.toRows)
private def box30328_19_gram126_left : Option (Grid 12) := box30328_19_gram126_leftRows.map Grid.ofRows
private theorem box30328_19_gram126_left_eq : splitChild? row30328Orientation.signs box30328_19_gram125_left 0 0 5 7 (-164970399199245) false = box30328_19_gram126_left := by decide +kernel

private def box30328_19_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram125_left 0 0 5 7 (-164970399199245) true).map Grid.toRows)
private def box30328_19_gram126_right : Option (Grid 12) := box30328_19_gram126_rightRows.map Grid.ofRows
private theorem box30328_19_gram126_right_eq : splitChild? row30328Orientation.signs box30328_19_gram125_left 0 0 5 7 (-164970399199245) true = box30328_19_gram126_right := by decide +kernel

private def box30328_19_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram126_left.bind (run row30328Orientation.signs 9 0xa07272a071a5a072a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_19_gram127_run0 : Option (Grid 12) := box30328_19_gram127_run0Rows.map Grid.ofRows
private theorem box30328_19_gram127_run0_eq : (box30328_19_gram126_left.bind (run row30328Orientation.signs 9 0xa07272a071a5a072a05172b5a1b5b2a5ba75)) = box30328_19_gram127_run0 := by decide +kernel

private theorem box30328_19_gram127_run : box30328_19_gram126_left.bind (run row30328Orientation.signs 9 0xa07272a071a5a072a05172b5a1b5b2a5ba75) = box30328_19_gram127_run0 :=
  box30328_19_gram127_run0_eq

private def box30328_19_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram127_run0 0 0 0 5 (138624396537688) false).map Grid.toRows)
private def box30328_19_gram127_left : Option (Grid 12) := box30328_19_gram127_leftRows.map Grid.ofRows
private theorem box30328_19_gram127_left_eq : splitChild? row30328Orientation.signs box30328_19_gram127_run0 0 0 0 5 (138624396537688) false = box30328_19_gram127_left := by decide +kernel

private def box30328_19_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram127_run0 0 0 0 5 (138624396537688) true).map Grid.toRows)
private def box30328_19_gram127_right : Option (Grid 12) := box30328_19_gram127_rightRows.map Grid.ofRows
private theorem box30328_19_gram127_right_eq : splitChild? row30328Orientation.signs box30328_19_gram127_run0 0 0 0 5 (138624396537688) true = box30328_19_gram127_right := by decide +kernel

private def box30328_19_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram127_left.bind (run row30328Orientation.signs 32 0x63416431431064a961a940a943b831b7907671a563858653637261729071a451a6b076b065b0a1b071b097a075a072a032a0b310531031b790a790a69176907697a2b3a2a672a37291726172a0726072605270b1b07176b065b071b097a0b2a072a032a0a270b1702170ba5092a672b571a590a2a372a6b072a032a0a37075ba92a670a2a672a0726072b07171b072a0ba70a27072b571a5b0a5a072b052b271a05172a0ba70a120712072b571a5a072b052b271a05172a0a120712072b5b2a571a5a072a05172a0ba70a120b0a5b052a0512150))).map Grid.toRows)
private def box30328_19_gram128_run0 : Option (Grid 12) := box30328_19_gram128_run0Rows.map Grid.ofRows
private theorem box30328_19_gram128_run0_eq : (box30328_19_gram127_left.bind (run row30328Orientation.signs 32 0x63416431431064a961a940a943b831b7907671a563858653637261729071a451a6b076b065b0a1b071b097a075a072a032a0b310531031b790a790a69176907697a2b3a2a672a37291726172a0726072605270b1b07176b065b071b097a0b2a072a032a0a270b1702170ba5092a672b571a590a2a372a6b072a032a0a37075ba92a670a2a672a0726072b07171b072a0ba70a27072b571a5b0a5a072b052b271a05172a0ba70a120712072b571a5a072b052b271a05172a0a120712072b5b2a571a5a072a05172a0ba70a120b0a5b052a0512150)) = box30328_19_gram128_run0 := by decide +kernel

private def box30328_19_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram128_run0.bind (run row30328Orientation.signs 32 0x63416431431064a961a940a943b831b7907671a563858653637261729071a451a6b076b065b0a1b071b097a075a072a032a0b310531031b790a790a69176907697a2b3a2a672a37291726172a0726072605270b1b07176b065b071b097a0b2a072a032a0a270b1702170ba5092a672b571a590a2a372a6b072a032a0a37075ba92a670a2a672a0726072b07171b072a0ba70a270))).map Grid.toRows)
private def box30328_19_gram128_run32 : Option (Grid 12) := box30328_19_gram128_run32Rows.map Grid.ofRows
private theorem box30328_19_gram128_run32_eq : (box30328_19_gram128_run0.bind (run row30328Orientation.signs 32 0x63416431431064a961a940a943b831b7907671a563858653637261729071a451a6b076b065b0a1b071b097a075a072a032a0b310531031b790a790a69176907697a2b3a2a672a37291726172a0726072605270b1b07176b065b071b097a0b2a072a032a0a270b1702170ba5092a672b571a590a2a372a6b072a032a0a37075ba92a670a2a672a0726072b07171b072a0ba70a270)) = box30328_19_gram128_run32 := by decide +kernel

private def box30328_19_gram128_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram128_run32.bind (run row30328Orientation.signs 32 0x63416431431064a961a940a943b831b7907671a563858653637261729071a451a6b076b065b0a1b071b097a075a072a032a0b310531031b790a790a69176907697a2b3a2a672a37291726172a0726072605270b1))).map Grid.toRows)
private def box30328_19_gram128_run64 : Option (Grid 12) := box30328_19_gram128_run64Rows.map Grid.ofRows
private theorem box30328_19_gram128_run64_eq : (box30328_19_gram128_run32.bind (run row30328Orientation.signs 32 0x63416431431064a961a940a943b831b7907671a563858653637261729071a451a6b076b065b0a1b071b097a075a072a032a0b310531031b790a790a69176907697a2b3a2a672a37291726172a0726072605270b1)) = box30328_19_gram128_run64 := by decide +kernel

private def box30328_19_gram128_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram128_run64.bind (run row30328Orientation.signs 10 0x63416431431064a961a940a943b831b7907671a5))).map Grid.toRows)
private def box30328_19_gram128_run96 : Option (Grid 12) := box30328_19_gram128_run96Rows.map Grid.ofRows
private theorem box30328_19_gram128_run96_eq : (box30328_19_gram128_run64.bind (run row30328Orientation.signs 10 0x63416431431064a961a940a943b831b7907671a5)) = box30328_19_gram128_run96 := by decide +kernel

private theorem box30328_19_gram128_run : box30328_19_gram127_left.bind (run row30328Orientation.signs 106 0x63416431431064a961a940a943b831b7907671a563858653637261729071a451a6b076b065b0a1b071b097a075a072a032a0b310531031b790a790a69176907697a2b3a2a672a37291726172a0726072605270b1b07176b065b071b097a0b2a072a032a0a270b1702170ba5092a672b571a590a2a372a6b072a032a0a37075ba92a670a2a672a0726072b07171b072a0ba70a27072b571a5b0a5a072b052b271a05172a0ba70a120712072b571a5a072b052b271a05172a0a120712072b5b2a571a5a072a05172a0ba70a120b0a5b052a0512150) = box30328_19_gram128_run96 :=
  run_from_eq row30328Orientation.signs 32 74 0x63416431431064a961a940a943b831b7907671a563858653637261729071a451a6b076b065b0a1b071b097a075a072a032a0b310531031b790a790a69176907697a2b3a2a672a37291726172a0726072605270b1b07176b065b071b097a0b2a072a032a0a270b1702170ba5092a672b571a590a2a372a6b072a032a0a37075ba92a670a2a672a0726072b07171b072a0ba70a27072b571a5b0a5a072b052b271a05172a0ba70a120712072b571a5a072b052b271a05172a0a120712072b5b2a571a5a072a05172a0ba70a120b0a5b052a0512150 box30328_19_gram128_run0_eq (run_from_eq row30328Orientation.signs 32 42 0x63416431431064a961a940a943b831b7907671a563858653637261729071a451a6b076b065b0a1b071b097a075a072a032a0b310531031b790a790a69176907697a2b3a2a672a37291726172a0726072605270b1b07176b065b071b097a0b2a072a032a0a270b1702170ba5092a672b571a590a2a372a6b072a032a0a37075ba92a670a2a672a0726072b07171b072a0ba70a270 box30328_19_gram128_run32_eq (run_from_eq row30328Orientation.signs 32 10 0x63416431431064a961a940a943b831b7907671a563858653637261729071a451a6b076b065b0a1b071b097a075a072a032a0b310531031b790a790a69176907697a2b3a2a672a37291726172a0726072605270b1 box30328_19_gram128_run64_eq (box30328_19_gram128_run96_eq)))

def box30328_19_gram128 : Tree 12 := .close 106 0x63416431431064a961a940a943b831b7907671a563858653637261729071a451a6b076b065b0a1b071b097a075a072a032a0b310531031b790a790a69176907697a2b3a2a672a37291726172a0726072605270b1b07176b065b071b097a0b2a072a032a0a270b1702170ba5092a672b571a590a2a372a6b072a032a0a37075ba92a670a2a672a0726072b07171b072a0ba70a27072b571a5b0a5a072b052b271a05172a0ba70a120712072b571a5a072b052b271a05172a0a120712072b5b2a571a5a072a05172a0ba70a120b0a5b052a0512150
private theorem box30328_19_gram128_checked : box30328_19_gram128.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram127_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram128_run (by decide +kernel)

private def box30328_19_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram127_right.bind (run row30328Orientation.signs 6 0xb0a56152b052a05140512150))).map Grid.toRows)
private def box30328_19_gram129_run0 : Option (Grid 12) := box30328_19_gram129_run0Rows.map Grid.ofRows
private theorem box30328_19_gram129_run0_eq : (box30328_19_gram127_right.bind (run row30328Orientation.signs 6 0xb0a56152b052a05140512150)) = box30328_19_gram129_run0 := by decide +kernel

private theorem box30328_19_gram129_run : box30328_19_gram127_right.bind (run row30328Orientation.signs 6 0xb0a56152b052a05140512150) = box30328_19_gram129_run0 :=
  box30328_19_gram129_run0_eq

private def box30328_19_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram129_run0 0 0 0 7 (46813935644152) false).map Grid.toRows)
private def box30328_19_gram129_left : Option (Grid 12) := box30328_19_gram129_leftRows.map Grid.ofRows
private theorem box30328_19_gram129_left_eq : splitChild? row30328Orientation.signs box30328_19_gram129_run0 0 0 0 7 (46813935644152) false = box30328_19_gram129_left := by decide +kernel

private def box30328_19_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram129_run0 0 0 0 7 (46813935644152) true).map Grid.toRows)
private def box30328_19_gram129_right : Option (Grid 12) := box30328_19_gram129_rightRows.map Grid.ofRows
private theorem box30328_19_gram129_right_eq : splitChild? row30328Orientation.signs box30328_19_gram129_run0 0 0 0 7 (46813935644152) true = box30328_19_gram129_right := by decide +kernel

private def box30328_19_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram129_left.bind (run row30328Orientation.signs 32 0x7196917697a291726172a2b176b0a1b071b097a0b2a072a0ba70a270b170217092a672b571a590a2a672a0726072b052b271b071a051a1b071b0a670b170721072b571a5b0a5a172a0726072b052b27171b072a0ba707120))).map Grid.toRows)
private def box30328_19_gram130_run0 : Option (Grid 12) := box30328_19_gram130_run0Rows.map Grid.ofRows
private theorem box30328_19_gram130_run0_eq : (box30328_19_gram129_left.bind (run row30328Orientation.signs 32 0x7196917697a291726172a2b176b0a1b071b097a0b2a072a0ba70a270b170217092a672b571a590a2a672a0726072b052b271b071a051a1b071b0a670b170721072b571a5b0a5a172a0726072b052b27171b072a0ba707120)) = box30328_19_gram130_run0 := by decide +kernel

private def box30328_19_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram130_run0.bind (run row30328Orientation.signs 12 0x7196917697a291726172a2b176b0a1b071b097a0b2a072a0))).map Grid.toRows)
private def box30328_19_gram130_run32 : Option (Grid 12) := box30328_19_gram130_run32Rows.map Grid.ofRows
private theorem box30328_19_gram130_run32_eq : (box30328_19_gram130_run0.bind (run row30328Orientation.signs 12 0x7196917697a291726172a2b176b0a1b071b097a0b2a072a0)) = box30328_19_gram130_run32 := by decide +kernel

private theorem box30328_19_gram130_run : box30328_19_gram129_left.bind (run row30328Orientation.signs 44 0x7196917697a291726172a2b176b0a1b071b097a0b2a072a0ba70a270b170217092a672b571a590a2a672a0726072b052b271b071a051a1b071b0a670b170721072b571a5b0a5a172a0726072b052b27171b072a0ba707120) = box30328_19_gram130_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x7196917697a291726172a2b176b0a1b071b097a0b2a072a0ba70a270b170217092a672b571a590a2a672a0726072b052b271b071a051a1b071b0a670b170721072b571a5b0a5a172a0726072b052b27171b072a0ba707120 box30328_19_gram130_run0_eq (box30328_19_gram130_run32_eq)

def box30328_19_gram130 : Tree 12 := .close 44 0x7196917697a291726172a2b176b0a1b071b097a0b2a072a0ba70a270b170217092a672b571a590a2a672a0726072b052b271b071a051a1b071b0a670b170721072b571a5b0a5a172a0726072b052b27171b072a0ba707120
private theorem box30328_19_gram130_checked : box30328_19_gram130.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram129_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram130_run (by decide +kernel)

private theorem box30328_19_gram131_run : box30328_19_gram129_right.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram129_right :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram129_right

private def box30328_19_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram129_right 0 0 5 7 (-186226320703543) false).map Grid.toRows)
private def box30328_19_gram131_left : Option (Grid 12) := box30328_19_gram131_leftRows.map Grid.ofRows
private theorem box30328_19_gram131_left_eq : splitChild? row30328Orientation.signs box30328_19_gram129_right 0 0 5 7 (-186226320703543) false = box30328_19_gram131_left := by decide +kernel

private def box30328_19_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram129_right 0 0 5 7 (-186226320703543) true).map Grid.toRows)
private def box30328_19_gram131_right : Option (Grid 12) := box30328_19_gram131_rightRows.map Grid.ofRows
private theorem box30328_19_gram131_right_eq : splitChild? row30328Orientation.signs box30328_19_gram129_right 0 0 5 7 (-186226320703543) true = box30328_19_gram131_right := by decide +kernel

private def box30328_19_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram131_left.bind (run row30328Orientation.signs 32 0x641064a961a960a940a99076918497a298726172a432907197a032a08730813043b882b680b690a642969276917621769076865390a2a672a372637260714251a051a6b076b065b0a1b071b097a0b2a072a032a0ba70b370a270b1703170b31064a961a953b731b79276907697a290a2a672a3729172a0726072b05286b154a1b071a451a051a6b076b0a1b071b097a0b2a072a032a0ba70a270b170b31031b792a690a2a672a3726172a0726072b052b071a051a6b076b0a1b071b065a0b3a0b2a072a032a0ba70a370a270b17092a672b571a5a672a0726072b052b271b071a051a1b071b072a0a67071a5b0a5a172a0726072b052a05171b072a0712072b5a1b5a0b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_19_gram132_run0 : Option (Grid 12) := box30328_19_gram132_run0Rows.map Grid.ofRows
private theorem box30328_19_gram132_run0_eq : (box30328_19_gram131_left.bind (run row30328Orientation.signs 32 0x641064a961a960a940a99076918497a298726172a432907197a032a08730813043b882b680b690a642969276917621769076865390a2a672a372637260714251a051a6b076b065b0a1b071b097a0b2a072a032a0ba70b370a270b1703170b31064a961a953b731b79276907697a290a2a672a3729172a0726072b05286b154a1b071a451a051a6b076b0a1b071b097a0b2a072a032a0ba70a270b170b31031b792a690a2a672a3726172a0726072b052b071a051a6b076b0a1b071b065a0b3a0b2a072a032a0ba70a370a270b17092a672b571a5a672a0726072b052b271b071a051a1b071b072a0a67071a5b0a5a172a0726072b052a05171b072a0712072b5a1b5a0b5b2a571a5b0a5ba75)) = box30328_19_gram132_run0 := by decide +kernel

private def box30328_19_gram132_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram132_run0.bind (run row30328Orientation.signs 32 0x641064a961a960a940a99076918497a298726172a432907197a032a08730813043b882b680b690a642969276917621769076865390a2a672a372637260714251a051a6b076b065b0a1b071b097a0b2a072a032a0ba70b370a270b1703170b31064a961a953b731b79276907697a290a2a672a3729172a0726072b05286b154a1b071a451a051a6b076b0a1b071b097a0b2a072a032a0ba70a270b170b31031b792a690a2a672a3726172a0726072b052b071a051a6b076b0a1b071b065a0b3a0b2a072a032a0ba70a370a270))).map Grid.toRows)
private def box30328_19_gram132_run32 : Option (Grid 12) := box30328_19_gram132_run32Rows.map Grid.ofRows
private theorem box30328_19_gram132_run32_eq : (box30328_19_gram132_run0.bind (run row30328Orientation.signs 32 0x641064a961a960a940a99076918497a298726172a432907197a032a08730813043b882b680b690a642969276917621769076865390a2a672a372637260714251a051a6b076b065b0a1b071b097a0b2a072a032a0ba70b370a270b1703170b31064a961a953b731b79276907697a290a2a672a3729172a0726072b05286b154a1b071a451a051a6b076b0a1b071b097a0b2a072a032a0ba70a270b170b31031b792a690a2a672a3726172a0726072b052b071a051a6b076b0a1b071b065a0b3a0b2a072a032a0ba70a370a270)) = box30328_19_gram132_run32 := by decide +kernel

private def box30328_19_gram132_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram132_run32.bind (run row30328Orientation.signs 32 0x641064a961a960a940a99076918497a298726172a432907197a032a08730813043b882b680b690a642969276917621769076865390a2a672a372637260714251a051a6b076b065b0a1b071b097a0b2a072a032a0ba70b370a270b1703170b31064a961a953b731b79276907697a290a2a672a3729172a0726072b05286b154a1b071a451a051a6b076b0a1b0))).map Grid.toRows)
private def box30328_19_gram132_run64 : Option (Grid 12) := box30328_19_gram132_run64Rows.map Grid.ofRows
private theorem box30328_19_gram132_run64_eq : (box30328_19_gram132_run32.bind (run row30328Orientation.signs 32 0x641064a961a960a940a99076918497a298726172a432907197a032a08730813043b882b680b690a642969276917621769076865390a2a672a372637260714251a051a6b076b065b0a1b071b097a0b2a072a032a0ba70b370a270b1703170b31064a961a953b731b79276907697a290a2a672a3729172a0726072b05286b154a1b071a451a051a6b076b0a1b0)) = box30328_19_gram132_run64 := by decide +kernel

private def box30328_19_gram132_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram132_run64.bind (run row30328Orientation.signs 32 0x641064a961a960a940a99076918497a298726172a432907197a032a08730813043b882b680b690a642969276917621769076865390a2a672a372637260714251a051a6b076b065b0a1b071b0))).map Grid.toRows)
private def box30328_19_gram132_run96 : Option (Grid 12) := box30328_19_gram132_run96Rows.map Grid.ofRows
private theorem box30328_19_gram132_run96_eq : (box30328_19_gram132_run64.bind (run row30328Orientation.signs 32 0x641064a961a960a940a99076918497a298726172a432907197a032a08730813043b882b680b690a642969276917621769076865390a2a672a372637260714251a051a6b076b065b0a1b071b0)) = box30328_19_gram132_run96 := by decide +kernel

private def box30328_19_gram132_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram132_run96.bind (run row30328Orientation.signs 6 0x641064a961a960a940a99076))).map Grid.toRows)
private def box30328_19_gram132_run128 : Option (Grid 12) := box30328_19_gram132_run128Rows.map Grid.ofRows
private theorem box30328_19_gram132_run128_eq : (box30328_19_gram132_run96.bind (run row30328Orientation.signs 6 0x641064a961a960a940a99076)) = box30328_19_gram132_run128 := by decide +kernel

private theorem box30328_19_gram132_run : box30328_19_gram131_left.bind (run row30328Orientation.signs 134 0x641064a961a960a940a99076918497a298726172a432907197a032a08730813043b882b680b690a642969276917621769076865390a2a672a372637260714251a051a6b076b065b0a1b071b097a0b2a072a032a0ba70b370a270b1703170b31064a961a953b731b79276907697a290a2a672a3729172a0726072b05286b154a1b071a451a051a6b076b0a1b071b097a0b2a072a032a0ba70a270b170b31031b792a690a2a672a3726172a0726072b052b071a051a6b076b0a1b071b065a0b3a0b2a072a032a0ba70a370a270b17092a672b571a5a672a0726072b052b271b071a051a1b071b072a0a67071a5b0a5a172a0726072b052a05171b072a0712072b5a1b5a0b5b2a571a5b0a5ba75) = box30328_19_gram132_run128 :=
  run_from_eq row30328Orientation.signs 32 102 0x641064a961a960a940a99076918497a298726172a432907197a032a08730813043b882b680b690a642969276917621769076865390a2a672a372637260714251a051a6b076b065b0a1b071b097a0b2a072a032a0ba70b370a270b1703170b31064a961a953b731b79276907697a290a2a672a3729172a0726072b05286b154a1b071a451a051a6b076b0a1b071b097a0b2a072a032a0ba70a270b170b31031b792a690a2a672a3726172a0726072b052b071a051a6b076b0a1b071b065a0b3a0b2a072a032a0ba70a370a270b17092a672b571a5a672a0726072b052b271b071a051a1b071b072a0a67071a5b0a5a172a0726072b052a05171b072a0712072b5a1b5a0b5b2a571a5b0a5ba75 box30328_19_gram132_run0_eq (run_from_eq row30328Orientation.signs 32 70 0x641064a961a960a940a99076918497a298726172a432907197a032a08730813043b882b680b690a642969276917621769076865390a2a672a372637260714251a051a6b076b065b0a1b071b097a0b2a072a032a0ba70b370a270b1703170b31064a961a953b731b79276907697a290a2a672a3729172a0726072b05286b154a1b071a451a051a6b076b0a1b071b097a0b2a072a032a0ba70a270b170b31031b792a690a2a672a3726172a0726072b052b071a051a6b076b0a1b071b065a0b3a0b2a072a032a0ba70a370a270 box30328_19_gram132_run32_eq (run_from_eq row30328Orientation.signs 32 38 0x641064a961a960a940a99076918497a298726172a432907197a032a08730813043b882b680b690a642969276917621769076865390a2a672a372637260714251a051a6b076b065b0a1b071b097a0b2a072a032a0ba70b370a270b1703170b31064a961a953b731b79276907697a290a2a672a3729172a0726072b05286b154a1b071a451a051a6b076b0a1b0 box30328_19_gram132_run64_eq (run_from_eq row30328Orientation.signs 32 6 0x641064a961a960a940a99076918497a298726172a432907197a032a08730813043b882b680b690a642969276917621769076865390a2a672a372637260714251a051a6b076b065b0a1b071b0 box30328_19_gram132_run96_eq (box30328_19_gram132_run128_eq))))

def box30328_19_gram132 : Tree 12 := .close 134 0x641064a961a960a940a99076918497a298726172a432907197a032a08730813043b882b680b690a642969276917621769076865390a2a672a372637260714251a051a6b076b065b0a1b071b097a0b2a072a032a0ba70b370a270b1703170b31064a961a953b731b79276907697a290a2a672a3729172a0726072b05286b154a1b071a451a051a6b076b0a1b071b097a0b2a072a032a0ba70a270b170b31031b792a690a2a672a3726172a0726072b052b071a051a6b076b0a1b071b065a0b3a0b2a072a032a0ba70a370a270b17092a672b571a5a672a0726072b052b271b071a051a1b071b072a0a67071a5b0a5a172a0726072b052a05171b072a0712072b5a1b5a0b5b2a571a5b0a5ba75
private theorem box30328_19_gram132_checked : box30328_19_gram132.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram131_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram132_run (by decide +kernel)

private def box30328_19_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram131_right.bind (run row30328Orientation.signs 32 0x5386537663856583865365726372537276b053a072a032a0a370a270a072607270b1b071a051a1b071b072a0ba70a270b17072b571a5a172a072b052b271b071a05172a07120a0b7b0a772b5a1b5b2a571a5ba755370))).map Grid.toRows)
private def box30328_19_gram133_run0 : Option (Grid 12) := box30328_19_gram133_run0Rows.map Grid.ofRows
private theorem box30328_19_gram133_run0_eq : (box30328_19_gram131_right.bind (run row30328Orientation.signs 32 0x5386537663856583865365726372537276b053a072a032a0a370a270a072607270b1b071a051a1b071b072a0ba70a270b17072b571a5a172a072b052b271b071a05172a07120a0b7b0a772b5a1b5b2a571a5ba755370)) = box30328_19_gram133_run0 := by decide +kernel

private def box30328_19_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram133_run0.bind (run row30328Orientation.signs 11 0x5386537663856583865365726372537276b053a072a0))).map Grid.toRows)
private def box30328_19_gram133_run32 : Option (Grid 12) := box30328_19_gram133_run32Rows.map Grid.ofRows
private theorem box30328_19_gram133_run32_eq : (box30328_19_gram133_run0.bind (run row30328Orientation.signs 11 0x5386537663856583865365726372537276b053a072a0)) = box30328_19_gram133_run32 := by decide +kernel

private theorem box30328_19_gram133_run : box30328_19_gram131_right.bind (run row30328Orientation.signs 43 0x5386537663856583865365726372537276b053a072a032a0a370a270a072607270b1b071a051a1b071b072a0ba70a270b17072b571a5a172a072b052b271b071a05172a07120a0b7b0a772b5a1b5b2a571a5ba755370) = box30328_19_gram133_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x5386537663856583865365726372537276b053a072a032a0a370a270a072607270b1b071a051a1b071b072a0ba70a270b17072b571a5a172a072b052b271b071a05172a07120a0b7b0a772b5a1b5b2a571a5ba755370 box30328_19_gram133_run0_eq (box30328_19_gram133_run32_eq)

def box30328_19_gram133 : Tree 12 := .close 43 0x5386537663856583865365726372537276b053a072a032a0a370a270a072607270b1b071a051a1b071b072a0ba70a270b17072b571a5a172a072b052b271b071a05172a07120a0b7b0a772b5a1b5b2a571a5ba755370
private theorem box30328_19_gram133_checked : box30328_19_gram133.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram131_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram133_run (by decide +kernel)

def box30328_19_gram131 : Tree 12 := .split 0 0x0 5 7 (-186226320703543) box30328_19_gram132 box30328_19_gram133
private theorem box30328_19_gram131_checked : box30328_19_gram131.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram129_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram131_run box30328_19_gram131_left_eq box30328_19_gram131_right_eq box30328_19_gram132_checked box30328_19_gram133_checked

def box30328_19_gram129 : Tree 12 := .split 6 0xb0a56152b052a05140512150 0 7 (46813935644152) box30328_19_gram130 box30328_19_gram131
private theorem box30328_19_gram129_checked : box30328_19_gram129.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram127_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram129_run box30328_19_gram129_left_eq box30328_19_gram129_right_eq box30328_19_gram130_checked box30328_19_gram131_checked

def box30328_19_gram127 : Tree 12 := .split 9 0xa07272a071a5a072a05172b5a1b5b2a5ba75 0 5 (138624396537688) box30328_19_gram128 box30328_19_gram129
private theorem box30328_19_gram127_checked : box30328_19_gram127.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram126_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram127_run box30328_19_gram127_left_eq box30328_19_gram127_right_eq box30328_19_gram128_checked box30328_19_gram129_checked

private def box30328_19_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram126_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_19_gram134_run0 : Option (Grid 12) := box30328_19_gram134_run0Rows.map Grid.ofRows
private theorem box30328_19_gram134_run0_eq : (box30328_19_gram126_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75)) = box30328_19_gram134_run0 := by decide +kernel

private theorem box30328_19_gram134_run : box30328_19_gram126_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75) = box30328_19_gram134_run0 :=
  box30328_19_gram134_run0_eq

private def box30328_19_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram134_run0 0 0 0 5 (138624396537688) false).map Grid.toRows)
private def box30328_19_gram134_left : Option (Grid 12) := box30328_19_gram134_leftRows.map Grid.ofRows
private theorem box30328_19_gram134_left_eq : splitChild? row30328Orientation.signs box30328_19_gram134_run0 0 0 0 5 (138624396537688) false = box30328_19_gram134_left := by decide +kernel

private def box30328_19_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram134_run0 0 0 0 5 (138624396537688) true).map Grid.toRows)
private def box30328_19_gram134_right : Option (Grid 12) := box30328_19_gram134_rightRows.map Grid.ofRows
private theorem box30328_19_gram134_right_eq : splitChild? row30328Orientation.signs box30328_19_gram134_run0 0 0 0 5 (138624396537688) true = box30328_19_gram134_right := by decide +kernel

private def box30328_19_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram134_left.bind (run row30328Orientation.signs 22 0xb1707150b12050b7b0a771a570a5a075a051a120a0b7a07272a0712072b5a0b5b052b210b0a7b052a0512150))).map Grid.toRows)
private def box30328_19_gram135_run0 : Option (Grid 12) := box30328_19_gram135_run0Rows.map Grid.ofRows
private theorem box30328_19_gram135_run0_eq : (box30328_19_gram134_left.bind (run row30328Orientation.signs 22 0xb1707150b12050b7b0a771a570a5a075a051a120a0b7a07272a0712072b5a0b5b052b210b0a7b052a0512150)) = box30328_19_gram135_run0 := by decide +kernel

private theorem box30328_19_gram135_run : box30328_19_gram134_left.bind (run row30328Orientation.signs 22 0xb1707150b12050b7b0a771a570a5a075a051a120a0b7a07272a0712072b5a0b5b052b210b0a7b052a0512150) = box30328_19_gram135_run0 :=
  box30328_19_gram135_run0_eq

def box30328_19_gram135 : Tree 12 := .close 22 0xb1707150b12050b7b0a771a570a5a075a051a120a0b7a07272a0712072b5a0b5b052b210b0a7b052a0512150
private theorem box30328_19_gram135_checked : box30328_19_gram135.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram134_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram135_run (by decide +kernel)

private def box30328_19_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram134_right.bind (run row30328Orientation.signs 4 0xa0b5b052a0512150))).map Grid.toRows)
private def box30328_19_gram136_run0 : Option (Grid 12) := box30328_19_gram136_run0Rows.map Grid.ofRows
private theorem box30328_19_gram136_run0_eq : (box30328_19_gram134_right.bind (run row30328Orientation.signs 4 0xa0b5b052a0512150)) = box30328_19_gram136_run0 := by decide +kernel

private theorem box30328_19_gram136_run : box30328_19_gram134_right.bind (run row30328Orientation.signs 4 0xa0b5b052a0512150) = box30328_19_gram136_run0 :=
  box30328_19_gram136_run0_eq

private def box30328_19_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram136_run0 0 0 0 7 (46813935644152) false).map Grid.toRows)
private def box30328_19_gram136_left : Option (Grid 12) := box30328_19_gram136_leftRows.map Grid.ofRows
private theorem box30328_19_gram136_left_eq : splitChild? row30328Orientation.signs box30328_19_gram136_run0 0 0 0 7 (46813935644152) false = box30328_19_gram136_left := by decide +kernel

private def box30328_19_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram136_run0 0 0 0 7 (46813935644152) true).map Grid.toRows)
private def box30328_19_gram136_right : Option (Grid 12) := box30328_19_gram136_rightRows.map Grid.ofRows
private theorem box30328_19_gram136_right_eq : splitChild? row30328Orientation.signs box30328_19_gram136_run0 0 0 0 7 (46813935644152) true = box30328_19_gram136_right := by decide +kernel

private def box30328_19_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram136_left.bind (run row30328Orientation.signs 18 0x20a772b5a075a051a120b2107210a0b7b0a771a5b052a051a120b210a0b7b0a7a07272a0))).map Grid.toRows)
private def box30328_19_gram137_run0 : Option (Grid 12) := box30328_19_gram137_run0Rows.map Grid.ofRows
private theorem box30328_19_gram137_run0_eq : (box30328_19_gram136_left.bind (run row30328Orientation.signs 18 0x20a772b5a075a051a120b2107210a0b7b0a771a5b052a051a120b210a0b7b0a7a07272a0)) = box30328_19_gram137_run0 := by decide +kernel

private theorem box30328_19_gram137_run : box30328_19_gram136_left.bind (run row30328Orientation.signs 18 0x20a772b5a075a051a120b2107210a0b7b0a771a5b052a051a120b210a0b7b0a7a07272a0) = box30328_19_gram137_run0 :=
  box30328_19_gram137_run0_eq

def box30328_19_gram137 : Tree 12 := .close 18 0x20a772b5a075a051a120b2107210a0b7b0a771a5b052a051a120b210a0b7b0a7a07272a0
private theorem box30328_19_gram137_checked : box30328_19_gram137.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram136_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram137_run (by decide +kernel)

private theorem box30328_19_gram138_run : box30328_19_gram136_right.bind (run row30328Orientation.signs 0 0x0) = box30328_19_gram136_right :=
  run_from_zero row30328Orientation.signs 0 box30328_19_gram136_right

private def box30328_19_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram136_right 0 0 5 7 (-143714477694947) false).map Grid.toRows)
private def box30328_19_gram138_left : Option (Grid 12) := box30328_19_gram138_leftRows.map Grid.ofRows
private theorem box30328_19_gram138_left_eq : splitChild? row30328Orientation.signs box30328_19_gram136_right 0 0 5 7 (-143714477694947) false = box30328_19_gram138_left := by decide +kernel

private def box30328_19_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram136_right 0 0 5 7 (-143714477694947) true).map Grid.toRows)
private def box30328_19_gram138_right : Option (Grid 12) := box30328_19_gram138_rightRows.map Grid.ofRows
private theorem box30328_19_gram138_right_eq : splitChild? row30328Orientation.signs box30328_19_gram136_right 0 0 5 7 (-143714477694947) true = box30328_19_gram138_right := by decide +kernel

private def box30328_19_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram138_left.bind (run row30328Orientation.signs 17 0x20a772b5a075a072a05172a0b210a1b7b0a7a051712072b5a1b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_19_gram139_run0 : Option (Grid 12) := box30328_19_gram139_run0Rows.map Grid.ofRows
private theorem box30328_19_gram139_run0_eq : (box30328_19_gram138_left.bind (run row30328Orientation.signs 17 0x20a772b5a075a072a05172a0b210a1b7b0a7a051712072b5a1b5a0b5b2a571a5ba75)) = box30328_19_gram139_run0 := by decide +kernel

private theorem box30328_19_gram139_run : box30328_19_gram138_left.bind (run row30328Orientation.signs 17 0x20a772b5a075a072a05172a0b210a1b7b0a7a051712072b5a1b5a0b5b2a571a5ba75) = box30328_19_gram139_run0 :=
  box30328_19_gram139_run0_eq

def box30328_19_gram139 : Tree 12 := .close 17 0x20a772b5a075a072a05172a0b210a1b7b0a7a051712072b5a1b5a0b5b2a571a5ba75
private theorem box30328_19_gram139_checked : box30328_19_gram139.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram138_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram139_run (by decide +kernel)

private def box30328_19_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram138_right.bind (run row30328Orientation.signs 7 0x70517150712072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_19_gram140_run0 : Option (Grid 12) := box30328_19_gram140_run0Rows.map Grid.ofRows
private theorem box30328_19_gram140_run0_eq : (box30328_19_gram138_right.bind (run row30328Orientation.signs 7 0x70517150712072b5b2a571a5ba75)) = box30328_19_gram140_run0 := by decide +kernel

private theorem box30328_19_gram140_run : box30328_19_gram138_right.bind (run row30328Orientation.signs 7 0x70517150712072b5b2a571a5ba75) = box30328_19_gram140_run0 :=
  box30328_19_gram140_run0_eq

def box30328_19_gram140 : Tree 12 := .close 7 0x70517150712072b5b2a571a5ba75
private theorem box30328_19_gram140_checked : box30328_19_gram140.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram138_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram140_run (by decide +kernel)

def box30328_19_gram138 : Tree 12 := .split 0 0x0 5 7 (-143714477694947) box30328_19_gram139 box30328_19_gram140
private theorem box30328_19_gram138_checked : box30328_19_gram138.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram136_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram138_run box30328_19_gram138_left_eq box30328_19_gram138_right_eq box30328_19_gram139_checked box30328_19_gram140_checked

def box30328_19_gram136 : Tree 12 := .split 4 0xa0b5b052a0512150 0 7 (46813935644152) box30328_19_gram137 box30328_19_gram138
private theorem box30328_19_gram136_checked : box30328_19_gram136.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram134_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram136_run box30328_19_gram136_left_eq box30328_19_gram136_right_eq box30328_19_gram137_checked box30328_19_gram138_checked

def box30328_19_gram134 : Tree 12 := .split 4 0x72b5a1b5b2a5ba75 0 5 (138624396537688) box30328_19_gram135 box30328_19_gram136
private theorem box30328_19_gram134_checked : box30328_19_gram134.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram126_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram134_run box30328_19_gram134_left_eq box30328_19_gram134_right_eq box30328_19_gram135_checked box30328_19_gram136_checked

def box30328_19_gram126 : Tree 12 := .split 0 0x0 5 7 (-164970399199245) box30328_19_gram127 box30328_19_gram134
theorem box30328_19_gram126_checked : box30328_19_gram126.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram125_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram126_run box30328_19_gram126_left_eq box30328_19_gram126_right_eq box30328_19_gram127_checked box30328_19_gram134_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
