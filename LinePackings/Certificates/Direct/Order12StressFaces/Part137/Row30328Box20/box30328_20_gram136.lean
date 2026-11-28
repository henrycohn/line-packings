module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

/-! # Gram checks for row 30328 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_20_gram136_run : box30328_20_gram135_left.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram135_left :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram135_left

private def box30328_20_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram135_left 0 0 5 7 (-165395113538820) false).map Grid.toRows)
private def box30328_20_gram136_left : Option (Grid 12) := box30328_20_gram136_leftRows.map Grid.ofRows
private theorem box30328_20_gram136_left_eq : splitChild? row30328Orientation.signs box30328_20_gram135_left 0 0 5 7 (-165395113538820) false = box30328_20_gram136_left := by decide +kernel

private def box30328_20_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram135_left 0 0 5 7 (-165395113538820) true).map Grid.toRows)
private def box30328_20_gram136_right : Option (Grid 12) := box30328_20_gram136_rightRows.map Grid.ofRows
private theorem box30328_20_gram136_right_eq : splitChild? row30328Orientation.signs box30328_20_gram135_left 0 0 5 7 (-165395113538820) true = box30328_20_gram136_right := by decide +kernel

private def box30328_20_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram136_left.bind (run row30328Orientation.signs 12 0xa07272a0a07272a071a5a072a05172b5a1b5b2a572a5ba75))).map Grid.toRows)
private def box30328_20_gram137_run0 : Option (Grid 12) := box30328_20_gram137_run0Rows.map Grid.ofRows
private theorem box30328_20_gram137_run0_eq : (box30328_20_gram136_left.bind (run row30328Orientation.signs 12 0xa07272a0a07272a071a5a072a05172b5a1b5b2a572a5ba75)) = box30328_20_gram137_run0 := by decide +kernel

private theorem box30328_20_gram137_run : box30328_20_gram136_left.bind (run row30328Orientation.signs 12 0xa07272a0a07272a071a5a072a05172b5a1b5b2a572a5ba75) = box30328_20_gram137_run0 :=
  box30328_20_gram137_run0_eq

private def box30328_20_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram137_run0 0 0 0 5 (138943994674910) false).map Grid.toRows)
private def box30328_20_gram137_left : Option (Grid 12) := box30328_20_gram137_leftRows.map Grid.ofRows
private theorem box30328_20_gram137_left_eq : splitChild? row30328Orientation.signs box30328_20_gram137_run0 0 0 0 5 (138943994674910) false = box30328_20_gram137_left := by decide +kernel

private def box30328_20_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram137_run0 0 0 0 5 (138943994674910) true).map Grid.toRows)
private def box30328_20_gram137_right : Option (Grid 12) := box30328_20_gram137_rightRows.map Grid.ofRows
private theorem box30328_20_gram137_right_eq : splitChild? row30328Orientation.signs box30328_20_gram137_run0 0 0 0 5 (138943994674910) true = box30328_20_gram137_right := by decide +kernel

private def box30328_20_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram137_left.bind (run row30328Orientation.signs 32 0x2185819491848273879298729172984197a072a032a0a270813031b790a782b680b692769176907672b571a581948653a372637291726172a0726072605270b1b07176b065b071b097a075a0b3a053a0b2a072a032a0a270b170217061a953b790a790a69276907672b571a5a672a3729172a0726072605270b1b071a6b076b065b0a1b071b097a075a0b3a072a032a0a370a270b1702170ba5090a772b571a590a270a2a07260726052b07165b071b072a0a270b17075ba92a672b571a5a672a0726072b071a6b071b075a072a0ba70a270b170ba5072b571a5b0a5a0726072b052b271a051a1b071b072a0ba70a27072b5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5a172a072b052a05172a0ba70712072b5a1b5b2a5b0a5a07272a0ba70b0a5b052a0512150))).map Grid.toRows)
private def box30328_20_gram138_run0 : Option (Grid 12) := box30328_20_gram138_run0Rows.map Grid.ofRows
private theorem box30328_20_gram138_run0_eq : (box30328_20_gram137_left.bind (run row30328Orientation.signs 32 0x2185819491848273879298729172984197a072a032a0a270813031b790a782b680b692769176907672b571a581948653a372637291726172a0726072605270b1b07176b065b071b097a075a0b3a053a0b2a072a032a0a270b170217061a953b790a790a69276907672b571a5a672a3729172a0726072605270b1b071a6b076b065b0a1b071b097a075a0b3a072a032a0a370a270b1702170ba5090a772b571a590a270a2a07260726052b07165b071b072a0a270b17075ba92a672b571a5a672a0726072b071a6b071b075a072a0ba70a270b170ba5072b571a5b0a5a0726072b052b271a051a1b071b072a0ba70a27072b5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5a172a072b052a05172a0ba70712072b5a1b5b2a5b0a5a07272a0ba70b0a5b052a0512150)) = box30328_20_gram138_run0 := by decide +kernel

private def box30328_20_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram138_run0.bind (run row30328Orientation.signs 32 0x2185819491848273879298729172984197a072a032a0a270813031b790a782b680b692769176907672b571a581948653a372637291726172a0726072605270b1b07176b065b071b097a075a0b3a053a0b2a072a032a0a270b170217061a953b790a790a69276907672b571a5a672a3729172a0726072605270b1b071a6b076b065b0a1b071b097a075a0b3a072a032a0a370a270b1702170ba5090a772b571a590a270a2a07260726052b07165b071b072a0a270b17075ba92a672b571a5a672a0726072b071a6b071b075a072a0ba70a270b170ba5072b571a5b0a5a0726072b052b271a051a1b071b072a0ba70))).map Grid.toRows)
private def box30328_20_gram138_run32 : Option (Grid 12) := box30328_20_gram138_run32Rows.map Grid.ofRows
private theorem box30328_20_gram138_run32_eq : (box30328_20_gram138_run0.bind (run row30328Orientation.signs 32 0x2185819491848273879298729172984197a072a032a0a270813031b790a782b680b692769176907672b571a581948653a372637291726172a0726072605270b1b07176b065b071b097a075a0b3a053a0b2a072a032a0a270b170217061a953b790a790a69276907672b571a5a672a3729172a0726072605270b1b071a6b076b065b0a1b071b097a075a0b3a072a032a0a370a270b1702170ba5090a772b571a590a270a2a07260726052b07165b071b072a0a270b17075ba92a672b571a5a672a0726072b071a6b071b075a072a0ba70a270b170ba5072b571a5b0a5a0726072b052b271a051a1b071b072a0ba70)) = box30328_20_gram138_run32 := by decide +kernel

private def box30328_20_gram138_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram138_run32.bind (run row30328Orientation.signs 32 0x2185819491848273879298729172984197a072a032a0a270813031b790a782b680b692769176907672b571a581948653a372637291726172a0726072605270b1b07176b065b071b097a075a0b3a053a0b2a072a032a0a270b170217061a953b790a790a69276907672b571a5a672a3729172a0726072605270b1b071a6b076b065b0a1b071b097a075a0b3a072a032a0a370a270b1702170ba5090a772b571a590a270a2a07260726052b07165b0))).map Grid.toRows)
private def box30328_20_gram138_run64 : Option (Grid 12) := box30328_20_gram138_run64Rows.map Grid.ofRows
private theorem box30328_20_gram138_run64_eq : (box30328_20_gram138_run32.bind (run row30328Orientation.signs 32 0x2185819491848273879298729172984197a072a032a0a270813031b790a782b680b692769176907672b571a581948653a372637291726172a0726072605270b1b07176b065b071b097a075a0b3a053a0b2a072a032a0a270b170217061a953b790a790a69276907672b571a5a672a3729172a0726072605270b1b071a6b076b065b0a1b071b097a075a0b3a072a032a0a370a270b1702170ba5090a772b571a590a270a2a07260726052b07165b0)) = box30328_20_gram138_run64 := by decide +kernel

private def box30328_20_gram138_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram138_run64.bind (run row30328Orientation.signs 32 0x2185819491848273879298729172984197a072a032a0a270813031b790a782b680b692769176907672b571a581948653a372637291726172a0726072605270b1b07176b065b071b097a075a0b3a053a0b2a072a032a0a270b170217061a953b790a790a69276907672b571a5a672))).map Grid.toRows)
private def box30328_20_gram138_run96 : Option (Grid 12) := box30328_20_gram138_run96Rows.map Grid.ofRows
private theorem box30328_20_gram138_run96_eq : (box30328_20_gram138_run64.bind (run row30328Orientation.signs 32 0x2185819491848273879298729172984197a072a032a0a270813031b790a782b680b692769176907672b571a581948653a372637291726172a0726072605270b1b07176b065b071b097a075a0b3a053a0b2a072a032a0a270b170217061a953b790a790a69276907672b571a5a672)) = box30328_20_gram138_run96 := by decide +kernel

private def box30328_20_gram138_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram138_run96.bind (run row30328Orientation.signs 23 0x2185819491848273879298729172984197a072a032a0a270813031b790a782b680b692769176907672b571a58194))).map Grid.toRows)
private def box30328_20_gram138_run128 : Option (Grid 12) := box30328_20_gram138_run128Rows.map Grid.ofRows
private theorem box30328_20_gram138_run128_eq : (box30328_20_gram138_run96.bind (run row30328Orientation.signs 23 0x2185819491848273879298729172984197a072a032a0a270813031b790a782b680b692769176907672b571a58194)) = box30328_20_gram138_run128 := by decide +kernel

private theorem box30328_20_gram138_run : box30328_20_gram137_left.bind (run row30328Orientation.signs 151 0x2185819491848273879298729172984197a072a032a0a270813031b790a782b680b692769176907672b571a581948653a372637291726172a0726072605270b1b07176b065b071b097a075a0b3a053a0b2a072a032a0a270b170217061a953b790a790a69276907672b571a5a672a3729172a0726072605270b1b071a6b076b065b0a1b071b097a075a0b3a072a032a0a370a270b1702170ba5090a772b571a590a270a2a07260726052b07165b071b072a0a270b17075ba92a672b571a5a672a0726072b071a6b071b075a072a0ba70a270b170ba5072b571a5b0a5a0726072b052b271a051a1b071b072a0ba70a27072b5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5a172a072b052a05172a0ba70712072b5a1b5b2a5b0a5a07272a0ba70b0a5b052a0512150) = box30328_20_gram138_run128 :=
  run_from_eq row30328Orientation.signs 32 119 0x2185819491848273879298729172984197a072a032a0a270813031b790a782b680b692769176907672b571a581948653a372637291726172a0726072605270b1b07176b065b071b097a075a0b3a053a0b2a072a032a0a270b170217061a953b790a790a69276907672b571a5a672a3729172a0726072605270b1b071a6b076b065b0a1b071b097a075a0b3a072a032a0a370a270b1702170ba5090a772b571a590a270a2a07260726052b07165b071b072a0a270b17075ba92a672b571a5a672a0726072b071a6b071b075a072a0ba70a270b170ba5072b571a5b0a5a0726072b052b271a051a1b071b072a0ba70a27072b5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5a172a072b052a05172a0ba70712072b5a1b5b2a5b0a5a07272a0ba70b0a5b052a0512150 box30328_20_gram138_run0_eq (run_from_eq row30328Orientation.signs 32 87 0x2185819491848273879298729172984197a072a032a0a270813031b790a782b680b692769176907672b571a581948653a372637291726172a0726072605270b1b07176b065b071b097a075a0b3a053a0b2a072a032a0a270b170217061a953b790a790a69276907672b571a5a672a3729172a0726072605270b1b071a6b076b065b0a1b071b097a075a0b3a072a032a0a370a270b1702170ba5090a772b571a590a270a2a07260726052b07165b071b072a0a270b17075ba92a672b571a5a672a0726072b071a6b071b075a072a0ba70a270b170ba5072b571a5b0a5a0726072b052b271a051a1b071b072a0ba70 box30328_20_gram138_run32_eq (run_from_eq row30328Orientation.signs 32 55 0x2185819491848273879298729172984197a072a032a0a270813031b790a782b680b692769176907672b571a581948653a372637291726172a0726072605270b1b07176b065b071b097a075a0b3a053a0b2a072a032a0a270b170217061a953b790a790a69276907672b571a5a672a3729172a0726072605270b1b071a6b076b065b0a1b071b097a075a0b3a072a032a0a370a270b1702170ba5090a772b571a590a270a2a07260726052b07165b0 box30328_20_gram138_run64_eq (run_from_eq row30328Orientation.signs 32 23 0x2185819491848273879298729172984197a072a032a0a270813031b790a782b680b692769176907672b571a581948653a372637291726172a0726072605270b1b07176b065b071b097a075a0b3a053a0b2a072a032a0a270b170217061a953b790a790a69276907672b571a5a672 box30328_20_gram138_run96_eq (box30328_20_gram138_run128_eq))))

def box30328_20_gram138 : Tree 12 := .close 151 0x2185819491848273879298729172984197a072a032a0a270813031b790a782b680b692769176907672b571a581948653a372637291726172a0726072605270b1b07176b065b071b097a075a0b3a053a0b2a072a032a0a270b170217061a953b790a790a69276907672b571a5a672a3729172a0726072605270b1b071a6b076b065b0a1b071b097a075a0b3a072a032a0a370a270b1702170ba5090a772b571a590a270a2a07260726052b07165b071b072a0a270b17075ba92a672b571a5a672a0726072b071a6b071b075a072a0ba70a270b170ba5072b571a5b0a5a0726072b052b271a051a1b071b072a0ba70a27072b5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5a172a072b052a05172a0ba70712072b5a1b5b2a5b0a5a07272a0ba70b0a5b052a0512150
private theorem box30328_20_gram138_checked : box30328_20_gram138.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram137_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram138_run (by decide +kernel)

private def box30328_20_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram137_right.bind (run row30328Orientation.signs 5 0xa0b5b052a05140512150))).map Grid.toRows)
private def box30328_20_gram139_run0 : Option (Grid 12) := box30328_20_gram139_run0Rows.map Grid.ofRows
private theorem box30328_20_gram139_run0_eq : (box30328_20_gram137_right.bind (run row30328Orientation.signs 5 0xa0b5b052a05140512150)) = box30328_20_gram139_run0 := by decide +kernel

private theorem box30328_20_gram139_run : box30328_20_gram137_right.bind (run row30328Orientation.signs 5 0xa0b5b052a05140512150) = box30328_20_gram139_run0 :=
  box30328_20_gram139_run0_eq

private def box30328_20_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram139_run0 0 0 0 7 (47313374026382) false).map Grid.toRows)
private def box30328_20_gram139_left : Option (Grid 12) := box30328_20_gram139_leftRows.map Grid.ofRows
private theorem box30328_20_gram139_left_eq : splitChild? row30328Orientation.signs box30328_20_gram139_run0 0 0 0 7 (47313374026382) false = box30328_20_gram139_left := by decide +kernel

private def box30328_20_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram139_run0 0 0 0 7 (47313374026382) true).map Grid.toRows)
private def box30328_20_gram139_right : Option (Grid 12) := box30328_20_gram139_rightRows.map Grid.ofRows
private theorem box30328_20_gram139_right_eq : splitChild? row30328Orientation.signs box30328_20_gram139_run0 0 0 0 7 (47313374026382) true = box30328_20_gram139_right := by decide +kernel

private def box30328_20_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram139_left.bind (run row30328Orientation.signs 32 0x421021ba42a940a990a790a6927672b597a290a270a2a672a0726072a0b1a451ba21a6b076b0a1b075a072a0ba70a270b1702170ba5092a672b571a5a672a0726072b052b271b071a051a1b071b072a0ba70a670b170712072b571a5b0a5a172a0726072b052b27172a0ba707120))).map Grid.toRows)
private def box30328_20_gram140_run0 : Option (Grid 12) := box30328_20_gram140_run0Rows.map Grid.ofRows
private theorem box30328_20_gram140_run0_eq : (box30328_20_gram139_left.bind (run row30328Orientation.signs 32 0x421021ba42a940a990a790a6927672b597a290a270a2a672a0726072a0b1a451ba21a6b076b0a1b075a072a0ba70a270b1702170ba5092a672b571a5a672a0726072b052b271b071a051a1b071b072a0ba70a670b170712072b571a5b0a5a172a0726072b052b27172a0ba707120)) = box30328_20_gram140_run0 := by decide +kernel

private def box30328_20_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram140_run0.bind (run row30328Orientation.signs 23 0x421021ba42a940a990a790a6927672b597a290a270a2a672a0726072a0b1a451ba21a6b076b0a1b075a072a0ba70))).map Grid.toRows)
private def box30328_20_gram140_run32 : Option (Grid 12) := box30328_20_gram140_run32Rows.map Grid.ofRows
private theorem box30328_20_gram140_run32_eq : (box30328_20_gram140_run0.bind (run row30328Orientation.signs 23 0x421021ba42a940a990a790a6927672b597a290a270a2a672a0726072a0b1a451ba21a6b076b0a1b075a072a0ba70)) = box30328_20_gram140_run32 := by decide +kernel

private theorem box30328_20_gram140_run : box30328_20_gram139_left.bind (run row30328Orientation.signs 55 0x421021ba42a940a990a790a6927672b597a290a270a2a672a0726072a0b1a451ba21a6b076b0a1b075a072a0ba70a270b1702170ba5092a672b571a5a672a0726072b052b271b071a051a1b071b072a0ba70a670b170712072b571a5b0a5a172a0726072b052b27172a0ba707120) = box30328_20_gram140_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x421021ba42a940a990a790a6927672b597a290a270a2a672a0726072a0b1a451ba21a6b076b0a1b075a072a0ba70a270b1702170ba5092a672b571a5a672a0726072b052b271b071a051a1b071b072a0ba70a670b170712072b571a5b0a5a172a0726072b052b27172a0ba707120 box30328_20_gram140_run0_eq (box30328_20_gram140_run32_eq)

def box30328_20_gram140 : Tree 12 := .close 55 0x421021ba42a940a990a790a6927672b597a290a270a2a672a0726072a0b1a451ba21a6b076b0a1b075a072a0ba70a270b1702170ba5092a672b571a5a672a0726072b052b271b071a051a1b071b072a0ba70a670b170712072b571a5b0a5a172a0726072b052b27172a0ba707120
private theorem box30328_20_gram140_checked : box30328_20_gram140.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram139_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram140_run (by decide +kernel)

private theorem box30328_20_gram141_run : box30328_20_gram139_right.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram139_right :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram139_right

private def box30328_20_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram139_right 0 0 5 7 (-186531036850064) false).map Grid.toRows)
private def box30328_20_gram141_left : Option (Grid 12) := box30328_20_gram141_leftRows.map Grid.ofRows
private theorem box30328_20_gram141_left_eq : splitChild? row30328Orientation.signs box30328_20_gram139_right 0 0 5 7 (-186531036850064) false = box30328_20_gram141_left := by decide +kernel

private def box30328_20_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram139_right 0 0 5 7 (-186531036850064) true).map Grid.toRows)
private def box30328_20_gram141_right : Option (Grid 12) := box30328_20_gram141_rightRows.map Grid.ofRows
private theorem box30328_20_gram141_right_eq : splitChild? row30328Orientation.signs box30328_20_gram139_right 0 0 5 7 (-186531036850064) true = box30328_20_gram141_right := by decide +kernel

private def box30328_20_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram141_left.bind (run row30328Orientation.signs 32 0x987397a287a293a2a89293829872a372a83287329841934197a032a0813082b692769176907681948653825397a2a372637291726172805297a032a061a963b843b882b692769076a8538653a37263729172a6b076b065b0a1b097a0b2a072a032a0ba70531053b7907690a297a0b3706370a2703170b31031b792a690a2a3726372a0726072b052b071a051a6b076b0a1b071b0b3a0b2a072a032a0ba70a370a270b17092a6a672a0726072b052b071a051a6b0a1b071b065a0b2a072a0ba70a670a270b17072b571a5a0726072b052b271b071a051a1b071b072a071a5b0a5a172a072b052a05171b072a07120a8b572b5a1b5a0b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_20_gram142_run0 : Option (Grid 12) := box30328_20_gram142_run0Rows.map Grid.ofRows
private theorem box30328_20_gram142_run0_eq : (box30328_20_gram141_left.bind (run row30328Orientation.signs 32 0x987397a287a293a2a89293829872a372a83287329841934197a032a0813082b692769176907681948653825397a2a372637291726172805297a032a061a963b843b882b692769076a8538653a37263729172a6b076b065b0a1b097a0b2a072a032a0ba70531053b7907690a297a0b3706370a2703170b31031b792a690a2a3726372a0726072b052b071a051a6b076b0a1b071b0b3a0b2a072a032a0ba70a370a270b17092a6a672a0726072b052b071a051a6b0a1b071b065a0b2a072a0ba70a670a270b17072b571a5a0726072b052b271b071a051a1b071b072a071a5b0a5a172a072b052a05171b072a07120a8b572b5a1b5a0b5b2a571a5b0a5ba75)) = box30328_20_gram142_run0 := by decide +kernel

private def box30328_20_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram142_run0.bind (run row30328Orientation.signs 32 0x987397a287a293a2a89293829872a372a83287329841934197a032a0813082b692769176907681948653825397a2a372637291726172805297a032a061a963b843b882b692769076a8538653a37263729172a6b076b065b0a1b097a0b2a072a032a0ba70531053b7907690a297a0b3706370a2703170b31031b792a690a2a3726372a0726072b052b071a051a6b076b0a1b071b0b3a0b2a072a032a0ba70a370a270b17092a6a672a0726072b052b071a051a6b0a1b071b065a0b2a072a0))).map Grid.toRows)
private def box30328_20_gram142_run32 : Option (Grid 12) := box30328_20_gram142_run32Rows.map Grid.ofRows
private theorem box30328_20_gram142_run32_eq : (box30328_20_gram142_run0.bind (run row30328Orientation.signs 32 0x987397a287a293a2a89293829872a372a83287329841934197a032a0813082b692769176907681948653825397a2a372637291726172805297a032a061a963b843b882b692769076a8538653a37263729172a6b076b065b0a1b097a0b2a072a032a0ba70531053b7907690a297a0b3706370a2703170b31031b792a690a2a3726372a0726072b052b071a051a6b076b0a1b071b0b3a0b2a072a032a0ba70a370a270b17092a6a672a0726072b052b071a051a6b0a1b071b065a0b2a072a0)) = box30328_20_gram142_run32 := by decide +kernel

private def box30328_20_gram142_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram142_run32.bind (run row30328Orientation.signs 32 0x987397a287a293a2a89293829872a372a83287329841934197a032a0813082b692769176907681948653825397a2a372637291726172805297a032a061a963b843b882b692769076a8538653a37263729172a6b076b065b0a1b097a0b2a072a032a0ba70531053b7907690a297a0b3706370a2703170b31031b792a690a2))).map Grid.toRows)
private def box30328_20_gram142_run64 : Option (Grid 12) := box30328_20_gram142_run64Rows.map Grid.ofRows
private theorem box30328_20_gram142_run64_eq : (box30328_20_gram142_run32.bind (run row30328Orientation.signs 32 0x987397a287a293a2a89293829872a372a83287329841934197a032a0813082b692769176907681948653825397a2a372637291726172805297a032a061a963b843b882b692769076a8538653a37263729172a6b076b065b0a1b097a0b2a072a032a0ba70531053b7907690a297a0b3706370a2703170b31031b792a690a2)) = box30328_20_gram142_run64 := by decide +kernel

private def box30328_20_gram142_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram142_run64.bind (run row30328Orientation.signs 31 0x987397a287a293a2a89293829872a372a83287329841934197a032a0813082b692769176907681948653825397a2a372637291726172805297a032a061a9))).map Grid.toRows)
private def box30328_20_gram142_run96 : Option (Grid 12) := box30328_20_gram142_run96Rows.map Grid.ofRows
private theorem box30328_20_gram142_run96_eq : (box30328_20_gram142_run64.bind (run row30328Orientation.signs 31 0x987397a287a293a2a89293829872a372a83287329841934197a032a0813082b692769176907681948653825397a2a372637291726172805297a032a061a9)) = box30328_20_gram142_run96 := by decide +kernel

private theorem box30328_20_gram142_run : box30328_20_gram141_left.bind (run row30328Orientation.signs 127 0x987397a287a293a2a89293829872a372a83287329841934197a032a0813082b692769176907681948653825397a2a372637291726172805297a032a061a963b843b882b692769076a8538653a37263729172a6b076b065b0a1b097a0b2a072a032a0ba70531053b7907690a297a0b3706370a2703170b31031b792a690a2a3726372a0726072b052b071a051a6b076b0a1b071b0b3a0b2a072a032a0ba70a370a270b17092a6a672a0726072b052b071a051a6b0a1b071b065a0b2a072a0ba70a670a270b17072b571a5a0726072b052b271b071a051a1b071b072a071a5b0a5a172a072b052a05171b072a07120a8b572b5a1b5a0b5b2a571a5b0a5ba75) = box30328_20_gram142_run96 :=
  run_from_eq row30328Orientation.signs 32 95 0x987397a287a293a2a89293829872a372a83287329841934197a032a0813082b692769176907681948653825397a2a372637291726172805297a032a061a963b843b882b692769076a8538653a37263729172a6b076b065b0a1b097a0b2a072a032a0ba70531053b7907690a297a0b3706370a2703170b31031b792a690a2a3726372a0726072b052b071a051a6b076b0a1b071b0b3a0b2a072a032a0ba70a370a270b17092a6a672a0726072b052b071a051a6b0a1b071b065a0b2a072a0ba70a670a270b17072b571a5a0726072b052b271b071a051a1b071b072a071a5b0a5a172a072b052a05171b072a07120a8b572b5a1b5a0b5b2a571a5b0a5ba75 box30328_20_gram142_run0_eq (run_from_eq row30328Orientation.signs 32 63 0x987397a287a293a2a89293829872a372a83287329841934197a032a0813082b692769176907681948653825397a2a372637291726172805297a032a061a963b843b882b692769076a8538653a37263729172a6b076b065b0a1b097a0b2a072a032a0ba70531053b7907690a297a0b3706370a2703170b31031b792a690a2a3726372a0726072b052b071a051a6b076b0a1b071b0b3a0b2a072a032a0ba70a370a270b17092a6a672a0726072b052b071a051a6b0a1b071b065a0b2a072a0 box30328_20_gram142_run32_eq (run_from_eq row30328Orientation.signs 32 31 0x987397a287a293a2a89293829872a372a83287329841934197a032a0813082b692769176907681948653825397a2a372637291726172805297a032a061a963b843b882b692769076a8538653a37263729172a6b076b065b0a1b097a0b2a072a032a0ba70531053b7907690a297a0b3706370a2703170b31031b792a690a2 box30328_20_gram142_run64_eq (box30328_20_gram142_run96_eq)))

def box30328_20_gram142 : Tree 12 := .close 127 0x987397a287a293a2a89293829872a372a83287329841934197a032a0813082b692769176907681948653825397a2a372637291726172805297a032a061a963b843b882b692769076a8538653a37263729172a6b076b065b0a1b097a0b2a072a032a0ba70531053b7907690a297a0b3706370a2703170b31031b792a690a2a3726372a0726072b052b071a051a6b076b0a1b071b0b3a0b2a072a032a0ba70a370a270b17092a6a672a0726072b052b071a051a6b0a1b071b065a0b2a072a0ba70a670a270b17072b571a5a0726072b052b271b071a051a1b071b072a071a5b0a5a172a072b052a05171b072a07120a8b572b5a1b5a0b5b2a571a5b0a5ba75
private theorem box30328_20_gram142_checked : box30328_20_gram142.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram141_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram142_run (by decide +kernel)

private def box30328_20_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram141_right.bind (run row30328Orientation.signs 32 0x61a9917697a2a67291726172a6b076b0a1b071b061b097a072a0ba70a270b170217072b590a2a0726072b052b271b071a051a1b071b0721092a672b571a5a672a172a072b052b271b0717120b0a772b5b2a571a5ba75))).map Grid.toRows)
private def box30328_20_gram143_run0 : Option (Grid 12) := box30328_20_gram143_run0Rows.map Grid.ofRows
private theorem box30328_20_gram143_run0_eq : (box30328_20_gram141_right.bind (run row30328Orientation.signs 32 0x61a9917697a2a67291726172a6b076b0a1b071b061b097a072a0ba70a270b170217072b590a2a0726072b052b271b071a051a1b071b0721092a672b571a5a672a172a072b052b271b0717120b0a772b5b2a571a5ba75)) = box30328_20_gram143_run0 := by decide +kernel

private def box30328_20_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram143_run0.bind (run row30328Orientation.signs 11 0x61a9917697a2a67291726172a6b076b0a1b071b061b0))).map Grid.toRows)
private def box30328_20_gram143_run32 : Option (Grid 12) := box30328_20_gram143_run32Rows.map Grid.ofRows
private theorem box30328_20_gram143_run32_eq : (box30328_20_gram143_run0.bind (run row30328Orientation.signs 11 0x61a9917697a2a67291726172a6b076b0a1b071b061b0)) = box30328_20_gram143_run32 := by decide +kernel

private theorem box30328_20_gram143_run : box30328_20_gram141_right.bind (run row30328Orientation.signs 43 0x61a9917697a2a67291726172a6b076b0a1b071b061b097a072a0ba70a270b170217072b590a2a0726072b052b271b071a051a1b071b0721092a672b571a5a672a172a072b052b271b0717120b0a772b5b2a571a5ba75) = box30328_20_gram143_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x61a9917697a2a67291726172a6b076b0a1b071b061b097a072a0ba70a270b170217072b590a2a0726072b052b271b071a051a1b071b0721092a672b571a5a672a172a072b052b271b0717120b0a772b5b2a571a5ba75 box30328_20_gram143_run0_eq (box30328_20_gram143_run32_eq)

def box30328_20_gram143 : Tree 12 := .close 43 0x61a9917697a2a67291726172a6b076b0a1b071b061b097a072a0ba70a270b170217072b590a2a0726072b052b271b071a051a1b071b0721092a672b571a5a672a172a072b052b271b0717120b0a772b5b2a571a5ba75
private theorem box30328_20_gram143_checked : box30328_20_gram143.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram141_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram143_run (by decide +kernel)

def box30328_20_gram141 : Tree 12 := .split 0 0x0 5 7 (-186531036850064) box30328_20_gram142 box30328_20_gram143
private theorem box30328_20_gram141_checked : box30328_20_gram141.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram139_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram141_run box30328_20_gram141_left_eq box30328_20_gram141_right_eq box30328_20_gram142_checked box30328_20_gram143_checked

def box30328_20_gram139 : Tree 12 := .split 5 0xa0b5b052a05140512150 0 7 (47313374026382) box30328_20_gram140 box30328_20_gram141
private theorem box30328_20_gram139_checked : box30328_20_gram139.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram137_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram139_run box30328_20_gram139_left_eq box30328_20_gram139_right_eq box30328_20_gram140_checked box30328_20_gram141_checked

def box30328_20_gram137 : Tree 12 := .split 12 0xa07272a0a07272a071a5a072a05172b5a1b5b2a572a5ba75 0 5 (138943994674910) box30328_20_gram138 box30328_20_gram139
private theorem box30328_20_gram137_checked : box30328_20_gram137.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram136_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram137_run box30328_20_gram137_left_eq box30328_20_gram137_right_eq box30328_20_gram138_checked box30328_20_gram139_checked

private def box30328_20_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram136_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_20_gram144_run0 : Option (Grid 12) := box30328_20_gram144_run0Rows.map Grid.ofRows
private theorem box30328_20_gram144_run0_eq : (box30328_20_gram136_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_20_gram144_run0 := by decide +kernel

private theorem box30328_20_gram144_run : box30328_20_gram136_right.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_20_gram144_run0 :=
  box30328_20_gram144_run0_eq

private def box30328_20_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram144_run0 0 0 0 5 (138943994674910) false).map Grid.toRows)
private def box30328_20_gram144_left : Option (Grid 12) := box30328_20_gram144_leftRows.map Grid.ofRows
private theorem box30328_20_gram144_left_eq : splitChild? row30328Orientation.signs box30328_20_gram144_run0 0 0 0 5 (138943994674910) false = box30328_20_gram144_left := by decide +kernel

private def box30328_20_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram144_run0 0 0 0 5 (138943994674910) true).map Grid.toRows)
private def box30328_20_gram144_right : Option (Grid 12) := box30328_20_gram144_rightRows.map Grid.ofRows
private theorem box30328_20_gram144_right_eq : splitChild? row30328Orientation.signs box30328_20_gram144_run0 0 0 0 5 (138943994674910) true = box30328_20_gram144_right := by decide +kernel

private def box30328_20_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram144_left.bind (run row30328Orientation.signs 31 0xb0a7b075a075b052a051a120b210a0b7b0a7a072b052a05172a0a1b7712072b5b210b0a7a072a05172a0a1b7a07272a0712072b5b210b0a7b052a0512150))).map Grid.toRows)
private def box30328_20_gram145_run0 : Option (Grid 12) := box30328_20_gram145_run0Rows.map Grid.ofRows
private theorem box30328_20_gram145_run0_eq : (box30328_20_gram144_left.bind (run row30328Orientation.signs 31 0xb0a7b075a075b052a051a120b210a0b7b0a7a072b052a05172a0a1b7712072b5b210b0a7a072a05172a0a1b7a07272a0712072b5b210b0a7b052a0512150)) = box30328_20_gram145_run0 := by decide +kernel

private theorem box30328_20_gram145_run : box30328_20_gram144_left.bind (run row30328Orientation.signs 31 0xb0a7b075a075b052a051a120b210a0b7b0a7a072b052a05172a0a1b7712072b5b210b0a7a072a05172a0a1b7a07272a0712072b5b210b0a7b052a0512150) = box30328_20_gram145_run0 :=
  box30328_20_gram145_run0_eq

def box30328_20_gram145 : Tree 12 := .close 31 0xb0a7b075a075b052a051a120b210a0b7b0a7a072b052a05172a0a1b7712072b5b210b0a7a072a05172a0a1b7a07272a0712072b5b210b0a7b052a0512150
private theorem box30328_20_gram145_checked : box30328_20_gram145.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram144_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram145_run (by decide +kernel)

private def box30328_20_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram144_right.bind (run row30328Orientation.signs 4 0xb052a052a0512150))).map Grid.toRows)
private def box30328_20_gram146_run0 : Option (Grid 12) := box30328_20_gram146_run0Rows.map Grid.ofRows
private theorem box30328_20_gram146_run0_eq : (box30328_20_gram144_right.bind (run row30328Orientation.signs 4 0xb052a052a0512150)) = box30328_20_gram146_run0 := by decide +kernel

private theorem box30328_20_gram146_run : box30328_20_gram144_right.bind (run row30328Orientation.signs 4 0xb052a052a0512150) = box30328_20_gram146_run0 :=
  box30328_20_gram146_run0_eq

private def box30328_20_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram146_run0 0 0 0 7 (47313374026382) false).map Grid.toRows)
private def box30328_20_gram146_left : Option (Grid 12) := box30328_20_gram146_leftRows.map Grid.ofRows
private theorem box30328_20_gram146_left_eq : splitChild? row30328Orientation.signs box30328_20_gram146_run0 0 0 0 7 (47313374026382) false = box30328_20_gram146_left := by decide +kernel

private def box30328_20_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram146_run0 0 0 0 7 (47313374026382) true).map Grid.toRows)
private def box30328_20_gram146_right : Option (Grid 12) := box30328_20_gram146_rightRows.map Grid.ofRows
private theorem box30328_20_gram146_right_eq : splitChild? row30328Orientation.signs box30328_20_gram146_run0 0 0 0 7 (47313374026382) true = box30328_20_gram146_right := by decide +kernel

private def box30328_20_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram146_left.bind (run row30328Orientation.signs 19 0x20a772b5a075a051a120b2107210a0b7b0a771a5b052a051a120b210a0b7b0a7a07272a07120))).map Grid.toRows)
private def box30328_20_gram147_run0 : Option (Grid 12) := box30328_20_gram147_run0Rows.map Grid.ofRows
private theorem box30328_20_gram147_run0_eq : (box30328_20_gram146_left.bind (run row30328Orientation.signs 19 0x20a772b5a075a051a120b2107210a0b7b0a771a5b052a051a120b210a0b7b0a7a07272a07120)) = box30328_20_gram147_run0 := by decide +kernel

private theorem box30328_20_gram147_run : box30328_20_gram146_left.bind (run row30328Orientation.signs 19 0x20a772b5a075a051a120b2107210a0b7b0a771a5b052a051a120b210a0b7b0a7a07272a07120) = box30328_20_gram147_run0 :=
  box30328_20_gram147_run0_eq

def box30328_20_gram147 : Tree 12 := .close 19 0x20a772b5a075a051a120b2107210a0b7b0a771a5b052a051a120b210a0b7b0a7a07272a07120
private theorem box30328_20_gram147_checked : box30328_20_gram147.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram146_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram147_run (by decide +kernel)

private theorem box30328_20_gram148_run : box30328_20_gram146_right.bind (run row30328Orientation.signs 0 0x0) = box30328_20_gram146_right :=
  run_from_zero row30328Orientation.signs 0 box30328_20_gram146_right

private def box30328_20_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram146_right 0 0 5 7 (-144259190227577) false).map Grid.toRows)
private def box30328_20_gram148_left : Option (Grid 12) := box30328_20_gram148_leftRows.map Grid.ofRows
private theorem box30328_20_gram148_left_eq : splitChild? row30328Orientation.signs box30328_20_gram146_right 0 0 5 7 (-144259190227577) false = box30328_20_gram148_left := by decide +kernel

private def box30328_20_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram146_right 0 0 5 7 (-144259190227577) true).map Grid.toRows)
private def box30328_20_gram148_right : Option (Grid 12) := box30328_20_gram148_rightRows.map Grid.ofRows
private theorem box30328_20_gram148_right_eq : splitChild? row30328Orientation.signs box30328_20_gram146_right 0 0 5 7 (-144259190227577) true = box30328_20_gram148_right := by decide +kernel

private def box30328_20_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram148_left.bind (run row30328Orientation.signs 18 0x20a7a2b572b5b275a075a072a05172a0b210a1b7b0a7a051712072b5a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_20_gram149_run0 : Option (Grid 12) := box30328_20_gram149_run0Rows.map Grid.ofRows
private theorem box30328_20_gram149_run0_eq : (box30328_20_gram148_left.bind (run row30328Orientation.signs 18 0x20a7a2b572b5b275a075a072a05172a0b210a1b7b0a7a051712072b5a1b5a0b5b2a5ba75)) = box30328_20_gram149_run0 := by decide +kernel

private theorem box30328_20_gram149_run : box30328_20_gram148_left.bind (run row30328Orientation.signs 18 0x20a7a2b572b5b275a075a072a05172a0b210a1b7b0a7a051712072b5a1b5a0b5b2a5ba75) = box30328_20_gram149_run0 :=
  box30328_20_gram149_run0_eq

def box30328_20_gram149 : Tree 12 := .close 18 0x20a7a2b572b5b275a075a072a05172a0b210a1b7b0a7a051712072b5a1b5a0b5b2a5ba75
private theorem box30328_20_gram149_checked : box30328_20_gram149.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram148_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram149_run (by decide +kernel)

private def box30328_20_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram148_right.bind (run row30328Orientation.signs 12 0x76526570721071a5607272a065b772b5a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_20_gram150_run0 : Option (Grid 12) := box30328_20_gram150_run0Rows.map Grid.ofRows
private theorem box30328_20_gram150_run0_eq : (box30328_20_gram148_right.bind (run row30328Orientation.signs 12 0x76526570721071a5607272a065b772b5a1b5a0b5b2a5ba75)) = box30328_20_gram150_run0 := by decide +kernel

private theorem box30328_20_gram150_run : box30328_20_gram148_right.bind (run row30328Orientation.signs 12 0x76526570721071a5607272a065b772b5a1b5a0b5b2a5ba75) = box30328_20_gram150_run0 :=
  box30328_20_gram150_run0_eq

def box30328_20_gram150 : Tree 12 := .close 12 0x76526570721071a5607272a065b772b5a1b5a0b5b2a5ba75
private theorem box30328_20_gram150_checked : box30328_20_gram150.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram148_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram150_run (by decide +kernel)

def box30328_20_gram148 : Tree 12 := .split 0 0x0 5 7 (-144259190227577) box30328_20_gram149 box30328_20_gram150
private theorem box30328_20_gram148_checked : box30328_20_gram148.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram146_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram148_run box30328_20_gram148_left_eq box30328_20_gram148_right_eq box30328_20_gram149_checked box30328_20_gram150_checked

def box30328_20_gram146 : Tree 12 := .split 4 0xb052a052a0512150 0 7 (47313374026382) box30328_20_gram147 box30328_20_gram148
private theorem box30328_20_gram146_checked : box30328_20_gram146.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram144_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram146_run box30328_20_gram146_left_eq box30328_20_gram146_right_eq box30328_20_gram147_checked box30328_20_gram148_checked

def box30328_20_gram144 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (138943994674910) box30328_20_gram145 box30328_20_gram146
private theorem box30328_20_gram144_checked : box30328_20_gram144.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram136_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram144_run box30328_20_gram144_left_eq box30328_20_gram144_right_eq box30328_20_gram145_checked box30328_20_gram146_checked

def box30328_20_gram136 : Tree 12 := .split 0 0x0 5 7 (-165395113538820) box30328_20_gram137 box30328_20_gram144
theorem box30328_20_gram136_checked : box30328_20_gram136.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram135_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram136_run box30328_20_gram136_left_eq box30328_20_gram136_right_eq box30328_20_gram137_checked box30328_20_gram144_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
