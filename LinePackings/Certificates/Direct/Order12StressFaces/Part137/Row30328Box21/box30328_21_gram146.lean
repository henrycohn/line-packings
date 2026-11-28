module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box21.Bounds

/-! # Gram checks for row 30328 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_21_gram146_run : box30328_21_gram145_left.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram145_left :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram145_left

private def box30328_21_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram145_left 0 0 5 7 (-165823544513198) false).map Grid.toRows)
private def box30328_21_gram146_left : Option (Grid 12) := box30328_21_gram146_leftRows.map Grid.ofRows
private theorem box30328_21_gram146_left_eq : splitChild? row30328Orientation.signs box30328_21_gram145_left 0 0 5 7 (-165823544513198) false = box30328_21_gram146_left := by decide +kernel

private def box30328_21_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram145_left 0 0 5 7 (-165823544513198) true).map Grid.toRows)
private def box30328_21_gram146_right : Option (Grid 12) := box30328_21_gram146_rightRows.map Grid.ofRows
private theorem box30328_21_gram146_right_eq : splitChild? row30328Orientation.signs box30328_21_gram145_left 0 0 5 7 (-165823544513198) true = box30328_21_gram146_right := by decide +kernel

private def box30328_21_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram146_left.bind (run row30328Orientation.signs 6 0x71a5a07272b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_21_gram147_run0 : Option (Grid 12) := box30328_21_gram147_run0Rows.map Grid.ofRows
private theorem box30328_21_gram147_run0_eq : (box30328_21_gram146_left.bind (run row30328Orientation.signs 6 0x71a5a07272b5a1b5b2a5ba75)) = box30328_21_gram147_run0 := by decide +kernel

private theorem box30328_21_gram147_run : box30328_21_gram146_left.bind (run row30328Orientation.signs 6 0x71a5a07272b5a1b5b2a5ba75) = box30328_21_gram147_run0 :=
  box30328_21_gram147_run0_eq

private def box30328_21_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram147_run0 0 0 0 5 (139263774643868) false).map Grid.toRows)
private def box30328_21_gram147_left : Option (Grid 12) := box30328_21_gram147_leftRows.map Grid.ofRows
private theorem box30328_21_gram147_left_eq : splitChild? row30328Orientation.signs box30328_21_gram147_run0 0 0 0 5 (139263774643868) false = box30328_21_gram147_left := by decide +kernel

private def box30328_21_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram147_run0 0 0 0 5 (139263774643868) true).map Grid.toRows)
private def box30328_21_gram147_right : Option (Grid 12) := box30328_21_gram147_rightRows.map Grid.ofRows
private theorem box30328_21_gram147_right_eq : splitChild? row30328Orientation.signs box30328_21_gram147_run0 0 0 0 5 (139263774643868) true = box30328_21_gram147_right := by decide +kernel

private def box30328_21_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram147_left.bind (run row30328Orientation.signs 32 0x2185819491848273879298729172984197a032a0a270813031b782b680b692769176907672b571a58194865397a2a372637291726172a07260726052b071907176b065b071b097a075a0b2a072a032a0a2702170b310531061a953b731b792769176907672b571a597a290a2a672a37291726172a0726072605270b1b071a6b065b0a1b071b075a0b3a072a032a0a270b1702170ba50927672b571a5a372a07276b097a075a072a032a0a370a27072b590a270a2a07260726052b07172a0a270b17075ba92a672b571a5a672a6b065b071b075a072a0ba70ba50a0726072b071a051a1b071b072a072b571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a07272a0ba70b0a5b052a0512150))).map Grid.toRows)
private def box30328_21_gram148_run0 : Option (Grid 12) := box30328_21_gram148_run0Rows.map Grid.ofRows
private theorem box30328_21_gram148_run0_eq : (box30328_21_gram147_left.bind (run row30328Orientation.signs 32 0x2185819491848273879298729172984197a032a0a270813031b782b680b692769176907672b571a58194865397a2a372637291726172a07260726052b071907176b065b071b097a075a0b2a072a032a0a2702170b310531061a953b731b792769176907672b571a597a290a2a672a37291726172a0726072605270b1b071a6b065b0a1b071b075a0b3a072a032a0a270b1702170ba50927672b571a5a372a07276b097a075a072a032a0a370a27072b590a270a2a07260726052b07172a0a270b17075ba92a672b571a5a672a6b065b071b075a072a0ba70ba50a0726072b071a051a1b071b072a072b571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a07272a0ba70b0a5b052a0512150)) = box30328_21_gram148_run0 := by decide +kernel

private def box30328_21_gram148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram148_run0.bind (run row30328Orientation.signs 32 0x2185819491848273879298729172984197a032a0a270813031b782b680b692769176907672b571a58194865397a2a372637291726172a07260726052b071907176b065b071b097a075a0b2a072a032a0a2702170b310531061a953b731b792769176907672b571a597a290a2a672a37291726172a0726072605270b1b071a6b065b0a1b071b075a0b3a072a032a0a270b1702170ba50927672b571a5a372a07276b097a075a072a032a0a370a27072b590a270a2a07260726052b07172a0a270b17075ba92a672b571a5a672a6b065b071b075a072a0ba70ba50a0726072b071a051a1b071b072a072b571a5b0a5a072b052b271a05172a0ba70a1207120))).map Grid.toRows)
private def box30328_21_gram148_run32 : Option (Grid 12) := box30328_21_gram148_run32Rows.map Grid.ofRows
private theorem box30328_21_gram148_run32_eq : (box30328_21_gram148_run0.bind (run row30328Orientation.signs 32 0x2185819491848273879298729172984197a032a0a270813031b782b680b692769176907672b571a58194865397a2a372637291726172a07260726052b071907176b065b071b097a075a0b2a072a032a0a2702170b310531061a953b731b792769176907672b571a597a290a2a672a37291726172a0726072605270b1b071a6b065b0a1b071b075a0b3a072a032a0a270b1702170ba50927672b571a5a372a07276b097a075a072a032a0a370a27072b590a270a2a07260726052b07172a0a270b17075ba92a672b571a5a672a6b065b071b075a072a0ba70ba50a0726072b071a051a1b071b072a072b571a5b0a5a072b052b271a05172a0ba70a1207120)) = box30328_21_gram148_run32 := by decide +kernel

private def box30328_21_gram148_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram148_run32.bind (run row30328Orientation.signs 32 0x2185819491848273879298729172984197a032a0a270813031b782b680b692769176907672b571a58194865397a2a372637291726172a07260726052b071907176b065b071b097a075a0b2a072a032a0a2702170b310531061a953b731b792769176907672b571a597a290a2a672a37291726172a0726072605270b1b071a6b065b0a1b071b075a0b3a072a032a0a270b1702170ba50927672b571a5a372a07276b097a075a072a032a0a370a27072b590a270a2a07260726052b07172a0))).map Grid.toRows)
private def box30328_21_gram148_run64 : Option (Grid 12) := box30328_21_gram148_run64Rows.map Grid.ofRows
private theorem box30328_21_gram148_run64_eq : (box30328_21_gram148_run32.bind (run row30328Orientation.signs 32 0x2185819491848273879298729172984197a032a0a270813031b782b680b692769176907672b571a58194865397a2a372637291726172a07260726052b071907176b065b071b097a075a0b2a072a032a0a2702170b310531061a953b731b792769176907672b571a597a290a2a672a37291726172a0726072605270b1b071a6b065b0a1b071b075a0b3a072a032a0a270b1702170ba50927672b571a5a372a07276b097a075a072a032a0a370a27072b590a270a2a07260726052b07172a0)) = box30328_21_gram148_run64 := by decide +kernel

private def box30328_21_gram148_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram148_run64.bind (run row30328Orientation.signs 32 0x2185819491848273879298729172984197a032a0a270813031b782b680b692769176907672b571a58194865397a2a372637291726172a07260726052b071907176b065b071b097a075a0b2a072a032a0a2702170b310531061a953b731b792769176907672b571a597a290a2a672a37291726172a0726072605270b1b071))).map Grid.toRows)
private def box30328_21_gram148_run96 : Option (Grid 12) := box30328_21_gram148_run96Rows.map Grid.ofRows
private theorem box30328_21_gram148_run96_eq : (box30328_21_gram148_run64.bind (run row30328Orientation.signs 32 0x2185819491848273879298729172984197a032a0a270813031b782b680b692769176907672b571a58194865397a2a372637291726172a07260726052b071907176b065b071b097a075a0b2a072a032a0a2702170b310531061a953b731b792769176907672b571a597a290a2a672a37291726172a0726072605270b1b071)) = box30328_21_gram148_run96 := by decide +kernel

private def box30328_21_gram148_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram148_run96.bind (run row30328Orientation.signs 31 0x2185819491848273879298729172984197a032a0a270813031b782b680b692769176907672b571a58194865397a2a372637291726172a07260726052b071))).map Grid.toRows)
private def box30328_21_gram148_run128 : Option (Grid 12) := box30328_21_gram148_run128Rows.map Grid.ofRows
private theorem box30328_21_gram148_run128_eq : (box30328_21_gram148_run96.bind (run row30328Orientation.signs 31 0x2185819491848273879298729172984197a032a0a270813031b782b680b692769176907672b571a58194865397a2a372637291726172a07260726052b071)) = box30328_21_gram148_run128 := by decide +kernel

private theorem box30328_21_gram148_run : box30328_21_gram147_left.bind (run row30328Orientation.signs 159 0x2185819491848273879298729172984197a032a0a270813031b782b680b692769176907672b571a58194865397a2a372637291726172a07260726052b071907176b065b071b097a075a0b2a072a032a0a2702170b310531061a953b731b792769176907672b571a597a290a2a672a37291726172a0726072605270b1b071a6b065b0a1b071b075a0b3a072a032a0a270b1702170ba50927672b571a5a372a07276b097a075a072a032a0a370a27072b590a270a2a07260726052b07172a0a270b17075ba92a672b571a5a672a6b065b071b075a072a0ba70ba50a0726072b071a051a1b071b072a072b571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a07272a0ba70b0a5b052a0512150) = box30328_21_gram148_run128 :=
  run_from_eq row30328Orientation.signs 32 127 0x2185819491848273879298729172984197a032a0a270813031b782b680b692769176907672b571a58194865397a2a372637291726172a07260726052b071907176b065b071b097a075a0b2a072a032a0a2702170b310531061a953b731b792769176907672b571a597a290a2a672a37291726172a0726072605270b1b071a6b065b0a1b071b075a0b3a072a032a0a270b1702170ba50927672b571a5a372a07276b097a075a072a032a0a370a27072b590a270a2a07260726052b07172a0a270b17075ba92a672b571a5a672a6b065b071b075a072a0ba70ba50a0726072b071a051a1b071b072a072b571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a07272a0ba70b0a5b052a0512150 box30328_21_gram148_run0_eq (run_from_eq row30328Orientation.signs 32 95 0x2185819491848273879298729172984197a032a0a270813031b782b680b692769176907672b571a58194865397a2a372637291726172a07260726052b071907176b065b071b097a075a0b2a072a032a0a2702170b310531061a953b731b792769176907672b571a597a290a2a672a37291726172a0726072605270b1b071a6b065b0a1b071b075a0b3a072a032a0a270b1702170ba50927672b571a5a372a07276b097a075a072a032a0a370a27072b590a270a2a07260726052b07172a0a270b17075ba92a672b571a5a672a6b065b071b075a072a0ba70ba50a0726072b071a051a1b071b072a072b571a5b0a5a072b052b271a05172a0ba70a1207120 box30328_21_gram148_run32_eq (run_from_eq row30328Orientation.signs 32 63 0x2185819491848273879298729172984197a032a0a270813031b782b680b692769176907672b571a58194865397a2a372637291726172a07260726052b071907176b065b071b097a075a0b2a072a032a0a2702170b310531061a953b731b792769176907672b571a597a290a2a672a37291726172a0726072605270b1b071a6b065b0a1b071b075a0b3a072a032a0a270b1702170ba50927672b571a5a372a07276b097a075a072a032a0a370a27072b590a270a2a07260726052b07172a0 box30328_21_gram148_run64_eq (run_from_eq row30328Orientation.signs 32 31 0x2185819491848273879298729172984197a032a0a270813031b782b680b692769176907672b571a58194865397a2a372637291726172a07260726052b071907176b065b071b097a075a0b2a072a032a0a2702170b310531061a953b731b792769176907672b571a597a290a2a672a37291726172a0726072605270b1b071 box30328_21_gram148_run96_eq (box30328_21_gram148_run128_eq))))

def box30328_21_gram148 : Tree 12 := .close 159 0x2185819491848273879298729172984197a032a0a270813031b782b680b692769176907672b571a58194865397a2a372637291726172a07260726052b071907176b065b071b097a075a0b2a072a032a0a2702170b310531061a953b731b792769176907672b571a597a290a2a672a37291726172a0726072605270b1b071a6b065b0a1b071b075a0b3a072a032a0a270b1702170ba50927672b571a5a372a07276b097a075a072a032a0a370a27072b590a270a2a07260726052b07172a0a270b17075ba92a672b571a5a672a6b065b071b075a072a0ba70ba50a0726072b071a051a1b071b072a072b571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052b271a05172a0ba70a120712072b5b2a571a5b0a5a072b052a05172a0ba7072b5a1b5b2a5b0a5a07272a0ba70b0a5b052a0512150
private theorem box30328_21_gram148_checked : box30328_21_gram148.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram147_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram148_run (by decide +kernel)

private def box30328_21_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram147_right.bind (run row30328Orientation.signs 6 0x6120a0b5b052a05140512150))).map Grid.toRows)
private def box30328_21_gram149_run0 : Option (Grid 12) := box30328_21_gram149_run0Rows.map Grid.ofRows
private theorem box30328_21_gram149_run0_eq : (box30328_21_gram147_right.bind (run row30328Orientation.signs 6 0x6120a0b5b052a05140512150)) = box30328_21_gram149_run0 := by decide +kernel

private theorem box30328_21_gram149_run : box30328_21_gram147_right.bind (run row30328Orientation.signs 6 0x6120a0b5b052a05140512150) = box30328_21_gram149_run0 :=
  box30328_21_gram149_run0_eq

private def box30328_21_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram149_run0 0 0 0 7 (47813236682661) false).map Grid.toRows)
private def box30328_21_gram149_left : Option (Grid 12) := box30328_21_gram149_leftRows.map Grid.ofRows
private theorem box30328_21_gram149_left_eq : splitChild? row30328Orientation.signs box30328_21_gram149_run0 0 0 0 7 (47813236682661) false = box30328_21_gram149_left := by decide +kernel

private def box30328_21_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram149_run0 0 0 0 7 (47813236682661) true).map Grid.toRows)
private def box30328_21_gram149_right : Option (Grid 12) := box30328_21_gram149_rightRows.map Grid.ofRows
private theorem box30328_21_gram149_right_eq : splitChild? row30328Orientation.signs box30328_21_gram149_run0 0 0 0 7 (47813236682661) true = box30328_21_gram149_right := by decide +kernel

private def box30328_21_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram149_left.bind (run row30328Orientation.signs 32 0x7640741064a940a990a790a6907697a290a270a2a672a072607274b1a0b1a451a6b076b0a1b071b072a0ba70a270b17092a672b571a5a0726072b052b271b071a051a120712072b571a5b0a5a172a072b27172a0ba707120))).map Grid.toRows)
private def box30328_21_gram150_run0 : Option (Grid 12) := box30328_21_gram150_run0Rows.map Grid.ofRows
private theorem box30328_21_gram150_run0_eq : (box30328_21_gram149_left.bind (run row30328Orientation.signs 32 0x7640741064a940a990a790a6907697a290a270a2a672a072607274b1a0b1a451a6b076b0a1b071b072a0ba70a270b17092a672b571a5a0726072b052b271b071a051a120712072b571a5b0a5a172a072b27172a0ba707120)) = box30328_21_gram150_run0 := by decide +kernel

private def box30328_21_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram150_run0.bind (run row30328Orientation.signs 12 0x7640741064a940a990a790a6907697a290a270a2a672a072))).map Grid.toRows)
private def box30328_21_gram150_run32 : Option (Grid 12) := box30328_21_gram150_run32Rows.map Grid.ofRows
private theorem box30328_21_gram150_run32_eq : (box30328_21_gram150_run0.bind (run row30328Orientation.signs 12 0x7640741064a940a990a790a6907697a290a270a2a672a072)) = box30328_21_gram150_run32 := by decide +kernel

private theorem box30328_21_gram150_run : box30328_21_gram149_left.bind (run row30328Orientation.signs 44 0x7640741064a940a990a790a6907697a290a270a2a672a072607274b1a0b1a451a6b076b0a1b071b072a0ba70a270b17092a672b571a5a0726072b052b271b071a051a120712072b571a5b0a5a172a072b27172a0ba707120) = box30328_21_gram150_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x7640741064a940a990a790a6907697a290a270a2a672a072607274b1a0b1a451a6b076b0a1b071b072a0ba70a270b17092a672b571a5a0726072b052b271b071a051a120712072b571a5b0a5a172a072b27172a0ba707120 box30328_21_gram150_run0_eq (box30328_21_gram150_run32_eq)

def box30328_21_gram150 : Tree 12 := .close 44 0x7640741064a940a990a790a6907697a290a270a2a672a072607274b1a0b1a451a6b076b0a1b071b072a0ba70a270b17092a672b571a5a0726072b052b271b071a051a120712072b571a5b0a5a172a072b27172a0ba707120
private theorem box30328_21_gram150_checked : box30328_21_gram150.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram149_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram150_run (by decide +kernel)

private theorem box30328_21_gram151_run : box30328_21_gram149_right.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram149_right :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram149_right

private def box30328_21_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram149_right 0 0 5 7 (-186837611313986) false).map Grid.toRows)
private def box30328_21_gram151_left : Option (Grid 12) := box30328_21_gram151_leftRows.map Grid.ofRows
private theorem box30328_21_gram151_left_eq : splitChild? row30328Orientation.signs box30328_21_gram149_right 0 0 5 7 (-186837611313986) false = box30328_21_gram151_left := by decide +kernel

private def box30328_21_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram149_right 0 0 5 7 (-186837611313986) true).map Grid.toRows)
private def box30328_21_gram151_right : Option (Grid 12) := box30328_21_gram151_rightRows.map Grid.ofRows
private theorem box30328_21_gram151_right_eq : splitChild? row30328Orientation.signs box30328_21_gram149_right 0 0 5 7 (-186837611313986) true = box30328_21_gram151_right := by decide +kernel

private def box30328_21_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram151_left.bind (run row30328Orientation.signs 32 0x918498729172873287b071b097a072a032a0a270b170813082b6927690768653825390a2a3726072805297a072a032a063b882b692769076865376b065b097a063b8865390a2a3726372a0726072b05286b1b071a05165b0a1b071b0531053b7927697a0b2a072a032a0ba70b37063703170b31031b790a2a270b170b31031b792a6a672a37263726172a0726072b052b071a051a6b076b0a1b071b065a0b3a0b2a072a032a0ba70a370a270b170a0726072b052b071a051a1b071b0b2a072a0ba7072b571a5b052b071a051a1b071b0b2a071a5b0a5a072b052a05172a072b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_21_gram152_run0 : Option (Grid 12) := box30328_21_gram152_run0Rows.map Grid.ofRows
private theorem box30328_21_gram152_run0_eq : (box30328_21_gram151_left.bind (run row30328Orientation.signs 32 0x918498729172873287b071b097a072a032a0a270b170813082b6927690768653825390a2a3726072805297a072a032a063b882b692769076865376b065b097a063b8865390a2a3726372a0726072b05286b1b071a05165b0a1b071b0531053b7927697a0b2a072a032a0ba70b37063703170b31031b790a2a270b170b31031b792a6a672a37263726172a0726072b052b071a051a6b076b0a1b071b065a0b3a0b2a072a032a0ba70a370a270b170a0726072b052b071a051a1b071b0b2a072a0ba7072b571a5b052b071a051a1b071b0b2a071a5b0a5a072b052a05172a072b5a1b5b2a5ba75)) = box30328_21_gram152_run0 := by decide +kernel

private def box30328_21_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram152_run0.bind (run row30328Orientation.signs 32 0x918498729172873287b071b097a072a032a0a270b170813082b6927690768653825390a2a3726072805297a072a032a063b882b692769076865376b065b097a063b8865390a2a3726372a0726072b05286b1b071a05165b0a1b071b0531053b7927697a0b2a072a032a0ba70b37063703170b31031b790a2a270b170b31031b792a6a672a37263726172a0726072b052b071a051a6b076b0a1b071b065a0b3a0b2a072a032a0))).map Grid.toRows)
private def box30328_21_gram152_run32 : Option (Grid 12) := box30328_21_gram152_run32Rows.map Grid.ofRows
private theorem box30328_21_gram152_run32_eq : (box30328_21_gram152_run0.bind (run row30328Orientation.signs 32 0x918498729172873287b071b097a072a032a0a270b170813082b6927690768653825390a2a3726072805297a072a032a063b882b692769076865376b065b097a063b8865390a2a3726372a0726072b05286b1b071a05165b0a1b071b0531053b7927697a0b2a072a032a0ba70b37063703170b31031b790a2a270b170b31031b792a6a672a37263726172a0726072b052b071a051a6b076b0a1b071b065a0b3a0b2a072a032a0)) = box30328_21_gram152_run32 := by decide +kernel

private def box30328_21_gram152_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram152_run32.bind (run row30328Orientation.signs 32 0x918498729172873287b071b097a072a032a0a270b170813082b6927690768653825390a2a3726072805297a072a032a063b882b692769076865376b065b097a063b8865390a2a3726372a0726072b05286b1b071a05165b0a1b071b0531053b7927697a0b2a0))).map Grid.toRows)
private def box30328_21_gram152_run64 : Option (Grid 12) := box30328_21_gram152_run64Rows.map Grid.ofRows
private theorem box30328_21_gram152_run64_eq : (box30328_21_gram152_run32.bind (run row30328Orientation.signs 32 0x918498729172873287b071b097a072a032a0a270b170813082b6927690768653825390a2a3726072805297a072a032a063b882b692769076865376b065b097a063b8865390a2a3726372a0726072b05286b1b071a05165b0a1b071b0531053b7927697a0b2a0)) = box30328_21_gram152_run64 := by decide +kernel

private def box30328_21_gram152_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram152_run64.bind (run row30328Orientation.signs 19 0x918498729172873287b071b097a072a032a0a270b170813082b6927690768653825390a2a372))).map Grid.toRows)
private def box30328_21_gram152_run96 : Option (Grid 12) := box30328_21_gram152_run96Rows.map Grid.ofRows
private theorem box30328_21_gram152_run96_eq : (box30328_21_gram152_run64.bind (run row30328Orientation.signs 19 0x918498729172873287b071b097a072a032a0a270b170813082b6927690768653825390a2a372)) = box30328_21_gram152_run96 := by decide +kernel

private theorem box30328_21_gram152_run : box30328_21_gram151_left.bind (run row30328Orientation.signs 115 0x918498729172873287b071b097a072a032a0a270b170813082b6927690768653825390a2a3726072805297a072a032a063b882b692769076865376b065b097a063b8865390a2a3726372a0726072b05286b1b071a05165b0a1b071b0531053b7927697a0b2a072a032a0ba70b37063703170b31031b790a2a270b170b31031b792a6a672a37263726172a0726072b052b071a051a6b076b0a1b071b065a0b3a0b2a072a032a0ba70a370a270b170a0726072b052b071a051a1b071b0b2a072a0ba7072b571a5b052b071a051a1b071b0b2a071a5b0a5a072b052a05172a072b5a1b5b2a5ba75) = box30328_21_gram152_run96 :=
  run_from_eq row30328Orientation.signs 32 83 0x918498729172873287b071b097a072a032a0a270b170813082b6927690768653825390a2a3726072805297a072a032a063b882b692769076865376b065b097a063b8865390a2a3726372a0726072b05286b1b071a05165b0a1b071b0531053b7927697a0b2a072a032a0ba70b37063703170b31031b790a2a270b170b31031b792a6a672a37263726172a0726072b052b071a051a6b076b0a1b071b065a0b3a0b2a072a032a0ba70a370a270b170a0726072b052b071a051a1b071b0b2a072a0ba7072b571a5b052b071a051a1b071b0b2a071a5b0a5a072b052a05172a072b5a1b5b2a5ba75 box30328_21_gram152_run0_eq (run_from_eq row30328Orientation.signs 32 51 0x918498729172873287b071b097a072a032a0a270b170813082b6927690768653825390a2a3726072805297a072a032a063b882b692769076865376b065b097a063b8865390a2a3726372a0726072b05286b1b071a05165b0a1b071b0531053b7927697a0b2a072a032a0ba70b37063703170b31031b790a2a270b170b31031b792a6a672a37263726172a0726072b052b071a051a6b076b0a1b071b065a0b3a0b2a072a032a0 box30328_21_gram152_run32_eq (run_from_eq row30328Orientation.signs 32 19 0x918498729172873287b071b097a072a032a0a270b170813082b6927690768653825390a2a3726072805297a072a032a063b882b692769076865376b065b097a063b8865390a2a3726372a0726072b05286b1b071a05165b0a1b071b0531053b7927697a0b2a0 box30328_21_gram152_run64_eq (box30328_21_gram152_run96_eq)))

def box30328_21_gram152 : Tree 12 := .close 115 0x918498729172873287b071b097a072a032a0a270b170813082b6927690768653825390a2a3726072805297a072a032a063b882b692769076865376b065b097a063b8865390a2a3726372a0726072b05286b1b071a05165b0a1b071b0531053b7927697a0b2a072a032a0ba70b37063703170b31031b790a2a270b170b31031b792a6a672a37263726172a0726072b052b071a051a6b076b0a1b071b065a0b3a0b2a072a032a0ba70a370a270b170a0726072b052b071a051a1b071b0b2a072a0ba7072b571a5b052b071a051a1b071b0b2a071a5b0a5a072b052a05172a072b5a1b5b2a5ba75
private theorem box30328_21_gram152_checked : box30328_21_gram152.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram151_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram152_run (by decide +kernel)

private def box30328_21_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram151_right.bind (run row30328Orientation.signs 32 0x7640741064a940a990a6907697a290a270a260a2a672a072607274b1a451a051a6b076b0a1b071b072a0ba70a270b17072b5a0726072b052b271b071a051a1b071b072a0b170b0a792a672b571a5a172a072b052b271a05172a07120a0b772b5a1b5b2a571a5ba75))).map Grid.toRows)
private def box30328_21_gram153_run0 : Option (Grid 12) := box30328_21_gram153_run0Rows.map Grid.ofRows
private theorem box30328_21_gram153_run0_eq : (box30328_21_gram151_right.bind (run row30328Orientation.signs 32 0x7640741064a940a990a6907697a290a270a260a2a672a072607274b1a451a051a6b076b0a1b071b072a0ba70a270b17072b5a0726072b052b271b071a051a1b071b072a0b170b0a792a672b571a5a172a072b052b271a05172a07120a0b772b5a1b5b2a571a5ba75)) = box30328_21_gram153_run0 := by decide +kernel

private def box30328_21_gram153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram153_run0.bind (run row30328Orientation.signs 20 0x7640741064a940a990a6907697a290a270a260a2a672a072607274b1a451a051a6b076b0a1b071b0))).map Grid.toRows)
private def box30328_21_gram153_run32 : Option (Grid 12) := box30328_21_gram153_run32Rows.map Grid.ofRows
private theorem box30328_21_gram153_run32_eq : (box30328_21_gram153_run0.bind (run row30328Orientation.signs 20 0x7640741064a940a990a6907697a290a270a260a2a672a072607274b1a451a051a6b076b0a1b071b0)) = box30328_21_gram153_run32 := by decide +kernel

private theorem box30328_21_gram153_run : box30328_21_gram151_right.bind (run row30328Orientation.signs 52 0x7640741064a940a990a6907697a290a270a260a2a672a072607274b1a451a051a6b076b0a1b071b072a0ba70a270b17072b5a0726072b052b271b071a051a1b071b072a0b170b0a792a672b571a5a172a072b052b271a05172a07120a0b772b5a1b5b2a571a5ba75) = box30328_21_gram153_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x7640741064a940a990a6907697a290a270a260a2a672a072607274b1a451a051a6b076b0a1b071b072a0ba70a270b17072b5a0726072b052b271b071a051a1b071b072a0b170b0a792a672b571a5a172a072b052b271a05172a07120a0b772b5a1b5b2a571a5ba75 box30328_21_gram153_run0_eq (box30328_21_gram153_run32_eq)

def box30328_21_gram153 : Tree 12 := .close 52 0x7640741064a940a990a6907697a290a270a260a2a672a072607274b1a451a051a6b076b0a1b071b072a0ba70a270b17072b5a0726072b052b271b071a051a1b071b072a0b170b0a792a672b571a5a172a072b052b271a05172a07120a0b772b5a1b5b2a571a5ba75
private theorem box30328_21_gram153_checked : box30328_21_gram153.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram151_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram153_run (by decide +kernel)

def box30328_21_gram151 : Tree 12 := .split 0 0x0 5 7 (-186837611313986) box30328_21_gram152 box30328_21_gram153
private theorem box30328_21_gram151_checked : box30328_21_gram151.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram149_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram151_run box30328_21_gram151_left_eq box30328_21_gram151_right_eq box30328_21_gram152_checked box30328_21_gram153_checked

def box30328_21_gram149 : Tree 12 := .split 6 0x6120a0b5b052a05140512150 0 7 (47813236682661) box30328_21_gram150 box30328_21_gram151
private theorem box30328_21_gram149_checked : box30328_21_gram149.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram147_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram149_run box30328_21_gram149_left_eq box30328_21_gram149_right_eq box30328_21_gram150_checked box30328_21_gram151_checked

def box30328_21_gram147 : Tree 12 := .split 6 0x71a5a07272b5a1b5b2a5ba75 0 5 (139263774643868) box30328_21_gram148 box30328_21_gram149
private theorem box30328_21_gram147_checked : box30328_21_gram147.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram146_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram147_run box30328_21_gram147_left_eq box30328_21_gram147_right_eq box30328_21_gram148_checked box30328_21_gram149_checked

private def box30328_21_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram146_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_21_gram154_run0 : Option (Grid 12) := box30328_21_gram154_run0Rows.map Grid.ofRows
private theorem box30328_21_gram154_run0_eq : (box30328_21_gram146_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75)) = box30328_21_gram154_run0 := by decide +kernel

private theorem box30328_21_gram154_run : box30328_21_gram146_right.bind (run row30328Orientation.signs 4 0x72b5a1b5b2a5ba75) = box30328_21_gram154_run0 :=
  box30328_21_gram154_run0_eq

private def box30328_21_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram154_run0 0 0 0 5 (139263774643868) false).map Grid.toRows)
private def box30328_21_gram154_left : Option (Grid 12) := box30328_21_gram154_leftRows.map Grid.ofRows
private theorem box30328_21_gram154_left_eq : splitChild? row30328Orientation.signs box30328_21_gram154_run0 0 0 0 5 (139263774643868) false = box30328_21_gram154_left := by decide +kernel

private def box30328_21_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram154_run0 0 0 0 5 (139263774643868) true).map Grid.toRows)
private def box30328_21_gram154_right : Option (Grid 12) := box30328_21_gram154_rightRows.map Grid.ofRows
private theorem box30328_21_gram154_right_eq : splitChild? row30328Orientation.signs box30328_21_gram154_run0 0 0 0 5 (139263774643868) true = box30328_21_gram154_right := by decide +kernel

private def box30328_21_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram154_left.bind (run row30328Orientation.signs 9 0x72a07120a0b5b052b210b0a7b052a0512150))).map Grid.toRows)
private def box30328_21_gram155_run0 : Option (Grid 12) := box30328_21_gram155_run0Rows.map Grid.ofRows
private theorem box30328_21_gram155_run0_eq : (box30328_21_gram154_left.bind (run row30328Orientation.signs 9 0x72a07120a0b5b052b210b0a7b052a0512150)) = box30328_21_gram155_run0 := by decide +kernel

private theorem box30328_21_gram155_run : box30328_21_gram154_left.bind (run row30328Orientation.signs 9 0x72a07120a0b5b052b210b0a7b052a0512150) = box30328_21_gram155_run0 :=
  box30328_21_gram155_run0_eq

private def box30328_21_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram155_run0 0 0 0 7 (47813236682661) false).map Grid.toRows)
private def box30328_21_gram155_left : Option (Grid 12) := box30328_21_gram155_leftRows.map Grid.ofRows
private theorem box30328_21_gram155_left_eq : splitChild? row30328Orientation.signs box30328_21_gram155_run0 0 0 0 7 (47813236682661) false = box30328_21_gram155_left := by decide +kernel

private def box30328_21_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram155_run0 0 0 0 7 (47813236682661) true).map Grid.toRows)
private def box30328_21_gram155_right : Option (Grid 12) := box30328_21_gram155_rightRows.map Grid.ofRows
private theorem box30328_21_gram155_right_eq : splitChild? row30328Orientation.signs box30328_21_gram155_run0 0 0 0 7 (47813236682661) true = box30328_21_gram155_right := by decide +kernel

private def box30328_21_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram155_left.bind (run row30328Orientation.signs 5 0x70a5a051a120a0b7a072))).map Grid.toRows)
private def box30328_21_gram156_run0 : Option (Grid 12) := box30328_21_gram156_run0Rows.map Grid.ofRows
private theorem box30328_21_gram156_run0_eq : (box30328_21_gram155_left.bind (run row30328Orientation.signs 5 0x70a5a051a120a0b7a072)) = box30328_21_gram156_run0 := by decide +kernel

private theorem box30328_21_gram156_run : box30328_21_gram155_left.bind (run row30328Orientation.signs 5 0x70a5a051a120a0b7a072) = box30328_21_gram156_run0 :=
  box30328_21_gram156_run0_eq

def box30328_21_gram156 : Tree 12 := .close 5 0x70a5a051a120a0b7a072
private theorem box30328_21_gram156_checked : box30328_21_gram156.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram155_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram156_run (by decide +kernel)

private theorem box30328_21_gram157_run : box30328_21_gram155_right.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram155_right :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram155_right

private def box30328_21_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram155_right 0 0 5 7 (-144809477712410) false).map Grid.toRows)
private def box30328_21_gram157_left : Option (Grid 12) := box30328_21_gram157_leftRows.map Grid.ofRows
private theorem box30328_21_gram157_left_eq : splitChild? row30328Orientation.signs box30328_21_gram155_right 0 0 5 7 (-144809477712410) false = box30328_21_gram157_left := by decide +kernel

private def box30328_21_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram155_right 0 0 5 7 (-144809477712410) true).map Grid.toRows)
private def box30328_21_gram157_right : Option (Grid 12) := box30328_21_gram157_rightRows.map Grid.ofRows
private theorem box30328_21_gram157_right_eq : splitChild? row30328Orientation.signs box30328_21_gram155_right 0 0 5 7 (-144809477712410) true = box30328_21_gram157_right := by decide +kernel

private def box30328_21_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram157_left.bind (run row30328Orientation.signs 11 0xa072a0517250a1207210a0b772b5a0b5b2a571a5ba75))).map Grid.toRows)
private def box30328_21_gram158_run0 : Option (Grid 12) := box30328_21_gram158_run0Rows.map Grid.ofRows
private theorem box30328_21_gram158_run0_eq : (box30328_21_gram157_left.bind (run row30328Orientation.signs 11 0xa072a0517250a1207210a0b772b5a0b5b2a571a5ba75)) = box30328_21_gram158_run0 := by decide +kernel

private theorem box30328_21_gram158_run : box30328_21_gram157_left.bind (run row30328Orientation.signs 11 0xa072a0517250a1207210a0b772b5a0b5b2a571a5ba75) = box30328_21_gram158_run0 :=
  box30328_21_gram158_run0_eq

def box30328_21_gram158 : Tree 12 := .close 11 0xa072a0517250a1207210a0b772b5a0b5b2a571a5ba75
private theorem box30328_21_gram158_checked : box30328_21_gram158.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram157_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram158_run (by decide +kernel)

private def box30328_21_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram157_right.bind (run row30328Orientation.signs 7 0x50212170725072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_21_gram159_run0 : Option (Grid 12) := box30328_21_gram159_run0Rows.map Grid.ofRows
private theorem box30328_21_gram159_run0_eq : (box30328_21_gram157_right.bind (run row30328Orientation.signs 7 0x50212170725072b5b2a571a5ba75)) = box30328_21_gram159_run0 := by decide +kernel

private theorem box30328_21_gram159_run : box30328_21_gram157_right.bind (run row30328Orientation.signs 7 0x50212170725072b5b2a571a5ba75) = box30328_21_gram159_run0 :=
  box30328_21_gram159_run0_eq

def box30328_21_gram159 : Tree 12 := .close 7 0x50212170725072b5b2a571a5ba75
private theorem box30328_21_gram159_checked : box30328_21_gram159.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram157_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram159_run (by decide +kernel)

def box30328_21_gram157 : Tree 12 := .split 0 0x0 5 7 (-144809477712410) box30328_21_gram158 box30328_21_gram159
private theorem box30328_21_gram157_checked : box30328_21_gram157.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram155_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram157_run box30328_21_gram157_left_eq box30328_21_gram157_right_eq box30328_21_gram158_checked box30328_21_gram159_checked

def box30328_21_gram155 : Tree 12 := .split 9 0x72a07120a0b5b052b210b0a7b052a0512150 0 7 (47813236682661) box30328_21_gram156 box30328_21_gram157
private theorem box30328_21_gram155_checked : box30328_21_gram155.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram154_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram155_run box30328_21_gram155_left_eq box30328_21_gram155_right_eq box30328_21_gram156_checked box30328_21_gram157_checked

private def box30328_21_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram154_right.bind (run row30328Orientation.signs 4 0xb052a052a0512150))).map Grid.toRows)
private def box30328_21_gram160_run0 : Option (Grid 12) := box30328_21_gram160_run0Rows.map Grid.ofRows
private theorem box30328_21_gram160_run0_eq : (box30328_21_gram154_right.bind (run row30328Orientation.signs 4 0xb052a052a0512150)) = box30328_21_gram160_run0 := by decide +kernel

private theorem box30328_21_gram160_run : box30328_21_gram154_right.bind (run row30328Orientation.signs 4 0xb052a052a0512150) = box30328_21_gram160_run0 :=
  box30328_21_gram160_run0_eq

private def box30328_21_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram160_run0 0 0 0 7 (47813236682661) false).map Grid.toRows)
private def box30328_21_gram160_left : Option (Grid 12) := box30328_21_gram160_leftRows.map Grid.ofRows
private theorem box30328_21_gram160_left_eq : splitChild? row30328Orientation.signs box30328_21_gram160_run0 0 0 0 7 (47813236682661) false = box30328_21_gram160_left := by decide +kernel

private def box30328_21_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram160_run0 0 0 0 7 (47813236682661) true).map Grid.toRows)
private def box30328_21_gram160_right : Option (Grid 12) := box30328_21_gram160_rightRows.map Grid.ofRows
private theorem box30328_21_gram160_right_eq : splitChild? row30328Orientation.signs box30328_21_gram160_run0 0 0 0 7 (47813236682661) true = box30328_21_gram160_right := by decide +kernel

private def box30328_21_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram160_left.bind (run row30328Orientation.signs 17 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7a07272a0))).map Grid.toRows)
private def box30328_21_gram161_run0 : Option (Grid 12) := box30328_21_gram161_run0Rows.map Grid.ofRows
private theorem box30328_21_gram161_run0_eq : (box30328_21_gram160_left.bind (run row30328Orientation.signs 17 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7a07272a0)) = box30328_21_gram161_run0 := by decide +kernel

private theorem box30328_21_gram161_run : box30328_21_gram160_left.bind (run row30328Orientation.signs 17 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7a07272a0) = box30328_21_gram161_run0 :=
  box30328_21_gram161_run0_eq

def box30328_21_gram161 : Tree 12 := .close 17 0xb0a7b075a075b052a051a120b210a0b7b0a7b052a051a120b210a0b7b0a7a07272a0
private theorem box30328_21_gram161_checked : box30328_21_gram161.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram160_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram161_run (by decide +kernel)

private theorem box30328_21_gram162_run : box30328_21_gram160_right.bind (run row30328Orientation.signs 0 0x0) = box30328_21_gram160_right :=
  run_from_zero row30328Orientation.signs 0 box30328_21_gram160_right

private def box30328_21_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram160_right 0 0 5 7 (-144809477712410) false).map Grid.toRows)
private def box30328_21_gram162_left : Option (Grid 12) := box30328_21_gram162_leftRows.map Grid.ofRows
private theorem box30328_21_gram162_left_eq : splitChild? row30328Orientation.signs box30328_21_gram160_right 0 0 5 7 (-144809477712410) false = box30328_21_gram162_left := by decide +kernel

private def box30328_21_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram160_right 0 0 5 7 (-144809477712410) true).map Grid.toRows)
private def box30328_21_gram162_right : Option (Grid 12) := box30328_21_gram162_rightRows.map Grid.ofRows
private theorem box30328_21_gram162_right_eq : splitChild? row30328Orientation.signs box30328_21_gram160_right 0 0 5 7 (-144809477712410) true = box30328_21_gram162_right := by decide +kernel

private def box30328_21_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram162_left.bind (run row30328Orientation.signs 16 0x20a772b5a075a051a120b2107210a0b7b0a771a5b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_21_gram163_run0 : Option (Grid 12) := box30328_21_gram163_run0Rows.map Grid.ofRows
private theorem box30328_21_gram163_run0_eq : (box30328_21_gram162_left.bind (run row30328Orientation.signs 16 0x20a772b5a075a051a120b2107210a0b7b0a771a5b052a05172b5a1b5b2a5ba75)) = box30328_21_gram163_run0 := by decide +kernel

private theorem box30328_21_gram163_run : box30328_21_gram162_left.bind (run row30328Orientation.signs 16 0x20a772b5a075a051a120b2107210a0b7b0a771a5b052a05172b5a1b5b2a5ba75) = box30328_21_gram163_run0 :=
  box30328_21_gram163_run0_eq

def box30328_21_gram163 : Tree 12 := .close 16 0x20a772b5a075a051a120b2107210a0b7b0a771a5b052a05172b5a1b5b2a5ba75
private theorem box30328_21_gram163_checked : box30328_21_gram163.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram162_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram163_run (by decide +kernel)

private def box30328_21_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram162_right.bind (run row30328Orientation.signs 15 0x76526570721071a5607272a065b7a0b765a7b0a772b5a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_21_gram164_run0 : Option (Grid 12) := box30328_21_gram164_run0Rows.map Grid.ofRows
private theorem box30328_21_gram164_run0_eq : (box30328_21_gram162_right.bind (run row30328Orientation.signs 15 0x76526570721071a5607272a065b7a0b765a7b0a772b5a1b5a0b5b2a5ba75)) = box30328_21_gram164_run0 := by decide +kernel

private theorem box30328_21_gram164_run : box30328_21_gram162_right.bind (run row30328Orientation.signs 15 0x76526570721071a5607272a065b7a0b765a7b0a772b5a1b5a0b5b2a5ba75) = box30328_21_gram164_run0 :=
  box30328_21_gram164_run0_eq

def box30328_21_gram164 : Tree 12 := .close 15 0x76526570721071a5607272a065b7a0b765a7b0a772b5a1b5a0b5b2a5ba75
private theorem box30328_21_gram164_checked : box30328_21_gram164.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram162_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram164_run (by decide +kernel)

def box30328_21_gram162 : Tree 12 := .split 0 0x0 5 7 (-144809477712410) box30328_21_gram163 box30328_21_gram164
private theorem box30328_21_gram162_checked : box30328_21_gram162.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram160_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram162_run box30328_21_gram162_left_eq box30328_21_gram162_right_eq box30328_21_gram163_checked box30328_21_gram164_checked

def box30328_21_gram160 : Tree 12 := .split 4 0xb052a052a0512150 0 7 (47813236682661) box30328_21_gram161 box30328_21_gram162
private theorem box30328_21_gram160_checked : box30328_21_gram160.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram154_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram160_run box30328_21_gram160_left_eq box30328_21_gram160_right_eq box30328_21_gram161_checked box30328_21_gram162_checked

def box30328_21_gram154 : Tree 12 := .split 4 0x72b5a1b5b2a5ba75 0 5 (139263774643868) box30328_21_gram155 box30328_21_gram160
private theorem box30328_21_gram154_checked : box30328_21_gram154.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram146_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram154_run box30328_21_gram154_left_eq box30328_21_gram154_right_eq box30328_21_gram155_checked box30328_21_gram160_checked

def box30328_21_gram146 : Tree 12 := .split 0 0x0 5 7 (-165823544513198) box30328_21_gram147 box30328_21_gram154
theorem box30328_21_gram146_checked : box30328_21_gram146.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram145_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram146_run box30328_21_gram146_left_eq box30328_21_gram146_right_eq box30328_21_gram147_checked box30328_21_gram154_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
