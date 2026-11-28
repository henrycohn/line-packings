module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box03.Bounds

/-! # Gram checks for row 30328 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_3_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram132_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_3_gram133_run0 : Option (Grid 12) := box30328_3_gram133_run0Rows.map Grid.ofRows
private theorem box30328_3_gram133_run0_eq : (box30328_3_gram132_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_3_gram133_run0 := by decide +kernel

private theorem box30328_3_gram133_run : box30328_3_gram132_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_3_gram133_run0 :=
  box30328_3_gram133_run0_eq

private def box30328_3_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram133_run0 0 0 0 5 (180863021787637) false).map Grid.toRows)
private def box30328_3_gram133_left : Option (Grid 12) := box30328_3_gram133_leftRows.map Grid.ofRows
private theorem box30328_3_gram133_left_eq : splitChild? row30328Orientation.signs box30328_3_gram133_run0 0 0 0 5 (180863021787637) false = box30328_3_gram133_left := by decide +kernel

private def box30328_3_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram133_run0 0 0 0 5 (180863021787637) true).map Grid.toRows)
private def box30328_3_gram133_right : Option (Grid 12) := box30328_3_gram133_rightRows.map Grid.ofRows
private theorem box30328_3_gram133_right_eq : splitChild? row30328Orientation.signs box30328_3_gram133_run0 0 0 0 5 (180863021787637) true = box30328_3_gram133_right := by decide +kernel

private def box30328_3_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram133_left.bind (run row30328Orientation.signs 4 0x6120b052a0512150))).map Grid.toRows)
private def box30328_3_gram134_run0 : Option (Grid 12) := box30328_3_gram134_run0Rows.map Grid.ofRows
private theorem box30328_3_gram134_run0_eq : (box30328_3_gram133_left.bind (run row30328Orientation.signs 4 0x6120b052a0512150)) = box30328_3_gram134_run0 := by decide +kernel

private theorem box30328_3_gram134_run : box30328_3_gram133_left.bind (run row30328Orientation.signs 4 0x6120b052a0512150) = box30328_3_gram134_run0 :=
  box30328_3_gram134_run0_eq

private def box30328_3_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram134_run0 0 0 0 7 (86208089128671) false).map Grid.toRows)
private def box30328_3_gram134_left : Option (Grid 12) := box30328_3_gram134_leftRows.map Grid.ofRows
private theorem box30328_3_gram134_left_eq : splitChild? row30328Orientation.signs box30328_3_gram134_run0 0 0 0 7 (86208089128671) false = box30328_3_gram134_left := by decide +kernel

private def box30328_3_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram134_run0 0 0 0 7 (86208089128671) true).map Grid.toRows)
private def box30328_3_gram134_right : Option (Grid 12) := box30328_3_gram134_rightRows.map Grid.ofRows
private theorem box30328_3_gram134_right_eq : splitChild? row30328Orientation.signs box30328_3_gram134_run0 0 0 0 7 (86208089128671) true = box30328_3_gram134_right := by decide +kernel

private theorem box30328_3_gram135_run : box30328_3_gram134_left.bind (run row30328Orientation.signs 0 0x0) = box30328_3_gram134_left :=
  run_from_zero row30328Orientation.signs 0 box30328_3_gram134_left

private def box30328_3_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram134_left 0 0 5 7 (-181594186095601) false).map Grid.toRows)
private def box30328_3_gram135_left : Option (Grid 12) := box30328_3_gram135_leftRows.map Grid.ofRows
private theorem box30328_3_gram135_left_eq : splitChild? row30328Orientation.signs box30328_3_gram134_left 0 0 5 7 (-181594186095601) false = box30328_3_gram135_left := by decide +kernel

private def box30328_3_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram134_left 0 0 5 7 (-181594186095601) true).map Grid.toRows)
private def box30328_3_gram135_right : Option (Grid 12) := box30328_3_gram135_rightRows.map Grid.ofRows
private theorem box30328_3_gram135_right_eq : splitChild? row30328Orientation.signs box30328_3_gram134_left 0 0 5 7 (-181594186095601) true = box30328_3_gram135_right := by decide +kernel

private def box30328_3_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram135_left.bind (run row30328Orientation.signs 32 0x108581948073987291728172876280528732853271b072a032a082b68653a253825397a2a372a072653263b853b792a6a051a6b0a1b072a032a08670b370637082738073875365b2b3a2a672a372a072607232a0531021ba53b7b3a2a372b052b071a051a1b071b0b2a072a032a0317031b7b3a2a37232a0a372a072b052b071a051a1b071b0b2a072a032706372a072b052b071a051ba21a1b071b0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0b052a051a1b5a0b5b2a5b0a5ba75))).map Grid.toRows)
private def box30328_3_gram136_run0 : Option (Grid 12) := box30328_3_gram136_run0Rows.map Grid.ofRows
private theorem box30328_3_gram136_run0_eq : (box30328_3_gram135_left.bind (run row30328Orientation.signs 32 0x108581948073987291728172876280528732853271b072a032a082b68653a253825397a2a372a072653263b853b792a6a051a6b0a1b072a032a08670b370637082738073875365b2b3a2a672a372a072607232a0531021ba53b7b3a2a372b052b071a051a1b071b0b2a072a032a0317031b7b3a2a37232a0a372a072b052b071a051a1b071b0b2a072a032706372a072b052b071a051ba21a1b071b0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0b052a051a1b5a0b5b2a5b0a5ba75)) = box30328_3_gram136_run0 := by decide +kernel

private def box30328_3_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram136_run0.bind (run row30328Orientation.signs 32 0x108581948073987291728172876280528732853271b072a032a082b68653a253825397a2a372a072653263b853b792a6a051a6b0a1b072a032a08670b370637082738073875365b2b3a2a672a372a072607232a0531021ba53b7b3a2a372b052b071a051a1b071b0b2a072a032a0317031b7b3a2a37232a0a372a072b052b071a051))).map Grid.toRows)
private def box30328_3_gram136_run32 : Option (Grid 12) := box30328_3_gram136_run32Rows.map Grid.ofRows
private theorem box30328_3_gram136_run32_eq : (box30328_3_gram136_run0.bind (run row30328Orientation.signs 32 0x108581948073987291728172876280528732853271b072a032a082b68653a253825397a2a372a072653263b853b792a6a051a6b0a1b072a032a08670b370637082738073875365b2b3a2a672a372a072607232a0531021ba53b7b3a2a372b052b071a051a1b071b0b2a072a032a0317031b7b3a2a37232a0a372a072b052b071a051)) = box30328_3_gram136_run32 := by decide +kernel

private def box30328_3_gram136_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram136_run32.bind (run row30328Orientation.signs 32 0x108581948073987291728172876280528732853271b072a032a082b68653a253825397a2a372a072653263b853b792a6a051a6b0a1b072a032a08670b37063708273))).map Grid.toRows)
private def box30328_3_gram136_run64 : Option (Grid 12) := box30328_3_gram136_run64Rows.map Grid.ofRows
private theorem box30328_3_gram136_run64_eq : (box30328_3_gram136_run32.bind (run row30328Orientation.signs 32 0x108581948073987291728172876280528732853271b072a032a082b68653a253825397a2a372a072653263b853b792a6a051a6b0a1b072a032a08670b37063708273)) = box30328_3_gram136_run64 := by decide +kernel

private def box30328_3_gram136_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram136_run64.bind (run row30328Orientation.signs 1 0x1085))).map Grid.toRows)
private def box30328_3_gram136_run96 : Option (Grid 12) := box30328_3_gram136_run96Rows.map Grid.ofRows
private theorem box30328_3_gram136_run96_eq : (box30328_3_gram136_run64.bind (run row30328Orientation.signs 1 0x1085)) = box30328_3_gram136_run96 := by decide +kernel

private theorem box30328_3_gram136_run : box30328_3_gram135_left.bind (run row30328Orientation.signs 97 0x108581948073987291728172876280528732853271b072a032a082b68653a253825397a2a372a072653263b853b792a6a051a6b0a1b072a032a08670b370637082738073875365b2b3a2a672a372a072607232a0531021ba53b7b3a2a372b052b071a051a1b071b0b2a072a032a0317031b7b3a2a37232a0a372a072b052b071a051a1b071b0b2a072a032706372a072b052b071a051ba21a1b071b0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0b052a051a1b5a0b5b2a5b0a5ba75) = box30328_3_gram136_run96 :=
  run_from_eq row30328Orientation.signs 32 65 0x108581948073987291728172876280528732853271b072a032a082b68653a253825397a2a372a072653263b853b792a6a051a6b0a1b072a032a08670b370637082738073875365b2b3a2a672a372a072607232a0531021ba53b7b3a2a372b052b071a051a1b071b0b2a072a032a0317031b7b3a2a37232a0a372a072b052b071a051a1b071b0b2a072a032706372a072b052b071a051ba21a1b071b0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0b052a051a1b5a0b5b2a5b0a5ba75 box30328_3_gram136_run0_eq (run_from_eq row30328Orientation.signs 32 33 0x108581948073987291728172876280528732853271b072a032a082b68653a253825397a2a372a072653263b853b792a6a051a6b0a1b072a032a08670b370637082738073875365b2b3a2a672a372a072607232a0531021ba53b7b3a2a372b052b071a051a1b071b0b2a072a032a0317031b7b3a2a37232a0a372a072b052b071a051 box30328_3_gram136_run32_eq (run_from_eq row30328Orientation.signs 32 1 0x108581948073987291728172876280528732853271b072a032a082b68653a253825397a2a372a072653263b853b792a6a051a6b0a1b072a032a08670b37063708273 box30328_3_gram136_run64_eq (box30328_3_gram136_run96_eq)))

def box30328_3_gram136 : Tree 12 := .close 97 0x108581948073987291728172876280528732853271b072a032a082b68653a253825397a2a372a072653263b853b792a6a051a6b0a1b072a032a08670b370637082738073875365b2b3a2a672a372a072607232a0531021ba53b7b3a2a372b052b071a051a1b071b0b2a072a032a0317031b7b3a2a37232a0a372a072b052b071a051a1b071b0b2a072a032706372a072b052b071a051ba21a1b071b0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a0b052a051a1b5a0b5b2a5b0a5ba75
private theorem box30328_3_gram136_checked : box30328_3_gram136.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram135_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram136_run (by decide +kernel)

private def box30328_3_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram135_right.bind (run row30328Orientation.signs 32 0x658386536372537272617621652053107210321061a963b831b721768673a672637291726072607187b0a6b0a1b072a032a0b370a27031707160b31061a9a372917261723172a0726072b052b071a051a6b0a1b071b0b2a072a032a092a672b571a597a2a672a372a0726072b052b271b071a051a1b071b072a0a6703270712092a672b571a5a672a0726072b052a051a1b0b2a072a0b0a5a072b052b2a1a05172a072b5a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_3_gram137_run0 : Option (Grid 12) := box30328_3_gram137_run0Rows.map Grid.ofRows
private theorem box30328_3_gram137_run0_eq : (box30328_3_gram135_right.bind (run row30328Orientation.signs 32 0x658386536372537272617621652053107210321061a963b831b721768673a672637291726072607187b0a6b0a1b072a032a0b370a27031707160b31061a9a372917261723172a0726072b052b071a051a6b0a1b071b0b2a072a032a092a672b571a597a2a672a372a0726072b052b271b071a051a1b071b072a0a6703270712092a672b571a5a672a0726072b052a051a1b0b2a072a0b0a5a072b052b2a1a05172a072b5a1b5a0b5b2a5ba75)) = box30328_3_gram137_run0 := by decide +kernel

private def box30328_3_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram137_run0.bind (run row30328Orientation.signs 32 0x658386536372537272617621652053107210321061a963b831b721768673a672637291726072607187b0a6b0a1b072a032a0b370a27031707160b31061a9a372917261723172a0726072b052b071a051a6b0a1b071b0b2a072a032a092a672b571a597a2a672a372a0726072))).map Grid.toRows)
private def box30328_3_gram137_run32 : Option (Grid 12) := box30328_3_gram137_run32Rows.map Grid.ofRows
private theorem box30328_3_gram137_run32_eq : (box30328_3_gram137_run0.bind (run row30328Orientation.signs 32 0x658386536372537272617621652053107210321061a963b831b721768673a672637291726072607187b0a6b0a1b072a032a0b370a27031707160b31061a9a372917261723172a0726072b052b071a051a6b0a1b071b0b2a072a032a092a672b571a597a2a672a372a0726072)) = box30328_3_gram137_run32 := by decide +kernel

private def box30328_3_gram137_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram137_run32.bind (run row30328Orientation.signs 22 0x658386536372537272617621652053107210321061a963b831b721768673a672637291726072607187b0a6b0))).map Grid.toRows)
private def box30328_3_gram137_run64 : Option (Grid 12) := box30328_3_gram137_run64Rows.map Grid.ofRows
private theorem box30328_3_gram137_run64_eq : (box30328_3_gram137_run32.bind (run row30328Orientation.signs 22 0x658386536372537272617621652053107210321061a963b831b721768673a672637291726072607187b0a6b0)) = box30328_3_gram137_run64 := by decide +kernel

private theorem box30328_3_gram137_run : box30328_3_gram135_right.bind (run row30328Orientation.signs 86 0x658386536372537272617621652053107210321061a963b831b721768673a672637291726072607187b0a6b0a1b072a032a0b370a27031707160b31061a9a372917261723172a0726072b052b071a051a6b0a1b071b0b2a072a032a092a672b571a597a2a672a372a0726072b052b271b071a051a1b071b072a0a6703270712092a672b571a5a672a0726072b052a051a1b0b2a072a0b0a5a072b052b2a1a05172a072b5a1b5a0b5b2a5ba75) = box30328_3_gram137_run64 :=
  run_from_eq row30328Orientation.signs 32 54 0x658386536372537272617621652053107210321061a963b831b721768673a672637291726072607187b0a6b0a1b072a032a0b370a27031707160b31061a9a372917261723172a0726072b052b071a051a6b0a1b071b0b2a072a032a092a672b571a597a2a672a372a0726072b052b271b071a051a1b071b072a0a6703270712092a672b571a5a672a0726072b052a051a1b0b2a072a0b0a5a072b052b2a1a05172a072b5a1b5a0b5b2a5ba75 box30328_3_gram137_run0_eq (run_from_eq row30328Orientation.signs 32 22 0x658386536372537272617621652053107210321061a963b831b721768673a672637291726072607187b0a6b0a1b072a032a0b370a27031707160b31061a9a372917261723172a0726072b052b071a051a6b0a1b071b0b2a072a032a092a672b571a597a2a672a372a0726072 box30328_3_gram137_run32_eq (box30328_3_gram137_run64_eq))

def box30328_3_gram137 : Tree 12 := .close 86 0x658386536372537272617621652053107210321061a963b831b721768673a672637291726072607187b0a6b0a1b072a032a0b370a27031707160b31061a9a372917261723172a0726072b052b071a051a6b0a1b071b0b2a072a032a092a672b571a597a2a672a372a0726072b052b271b071a051a1b071b072a0a6703270712092a672b571a5a672a0726072b052a051a1b0b2a072a0b0a5a072b052b2a1a05172a072b5a1b5a0b5b2a5ba75
private theorem box30328_3_gram137_checked : box30328_3_gram137.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram135_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram137_run (by decide +kernel)

def box30328_3_gram135 : Tree 12 := .split 0 0x0 5 7 (-181594186095601) box30328_3_gram136 box30328_3_gram137
private theorem box30328_3_gram135_checked : box30328_3_gram135.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram134_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram135_run box30328_3_gram135_left_eq box30328_3_gram135_right_eq box30328_3_gram136_checked box30328_3_gram137_checked

private def box30328_3_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram134_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_3_gram138_run0 : Option (Grid 12) := box30328_3_gram138_run0Rows.map Grid.ofRows
private theorem box30328_3_gram138_run0_eq : (box30328_3_gram134_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_3_gram138_run0 := by decide +kernel

private theorem box30328_3_gram138_run : box30328_3_gram134_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_3_gram138_run0 :=
  box30328_3_gram138_run0_eq

private def box30328_3_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram138_run0 0 0 5 7 (-181594186095601) false).map Grid.toRows)
private def box30328_3_gram138_left : Option (Grid 12) := box30328_3_gram138_leftRows.map Grid.ofRows
private theorem box30328_3_gram138_left_eq : splitChild? row30328Orientation.signs box30328_3_gram138_run0 0 0 5 7 (-181594186095601) false = box30328_3_gram138_left := by decide +kernel

private def box30328_3_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram138_run0 0 0 5 7 (-181594186095601) true).map Grid.toRows)
private def box30328_3_gram138_right : Option (Grid 12) := box30328_3_gram138_rightRows.map Grid.ofRows
private theorem box30328_3_gram138_right_eq : splitChild? row30328Orientation.signs box30328_3_gram138_run0 0 0 5 7 (-181594186095601) true = box30328_3_gram138_right := by decide +kernel

private def box30328_3_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram138_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_3_gram139_run0 : Option (Grid 12) := box30328_3_gram139_run0Rows.map Grid.ofRows
private theorem box30328_3_gram139_run0_eq : (box30328_3_gram138_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_3_gram139_run0 := by decide +kernel

private theorem box30328_3_gram139_run : box30328_3_gram138_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_3_gram139_run0 :=
  box30328_3_gram139_run0_eq

def box30328_3_gram139 : Tree 12 := .close 1 0x7150
private theorem box30328_3_gram139_checked : box30328_3_gram139.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram138_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram139_run (by decide +kernel)

private def box30328_3_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram138_right.bind (run row30328Orientation.signs 32 0x317232a0a372a051a1b071b072a032a0a372b052a051a1b0b2a072a0327072b5a0b571a5b0a56372b052a051a1b0b2a0327072b5a0b5b052b2a0a0b5b0a5ba75))).map Grid.toRows)
private def box30328_3_gram140_run0 : Option (Grid 12) := box30328_3_gram140_run0Rows.map Grid.ofRows
private theorem box30328_3_gram140_run0_eq : (box30328_3_gram138_right.bind (run row30328Orientation.signs 32 0x317232a0a372a051a1b071b072a032a0a372b052a051a1b0b2a072a0327072b5a0b571a5b0a56372b052a051a1b0b2a0327072b5a0b5b052b2a0a0b5b0a5ba75)) = box30328_3_gram140_run0 := by decide +kernel

private theorem box30328_3_gram140_run : box30328_3_gram138_right.bind (run row30328Orientation.signs 32 0x317232a0a372a051a1b071b072a032a0a372b052a051a1b0b2a072a0327072b5a0b571a5b0a56372b052a051a1b0b2a0327072b5a0b5b052b2a0a0b5b0a5ba75) = box30328_3_gram140_run0 :=
  box30328_3_gram140_run0_eq

private def box30328_3_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram140_run0 0 0 0 7 (98039955711042) false).map Grid.toRows)
private def box30328_3_gram140_left : Option (Grid 12) := box30328_3_gram140_leftRows.map Grid.ofRows
private theorem box30328_3_gram140_left_eq : splitChild? row30328Orientation.signs box30328_3_gram140_run0 0 0 0 7 (98039955711042) false = box30328_3_gram140_left := by decide +kernel

private def box30328_3_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram140_run0 0 0 0 7 (98039955711042) true).map Grid.toRows)
private def box30328_3_gram140_right : Option (Grid 12) := box30328_3_gram140_rightRows.map Grid.ofRows
private theorem box30328_3_gram140_right_eq : splitChild? row30328Orientation.signs box30328_3_gram140_run0 0 0 0 7 (98039955711042) true = box30328_3_gram140_right := by decide +kernel

private def box30328_3_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram140_left.bind (run row30328Orientation.signs 32 0x653232a063b865838653a253a372a072a051a1b032a08670637063b853b7867380738753a372607272a0b370637032706520b3105310a0726072b052b271b07171b072a031707130))).map Grid.toRows)
private def box30328_3_gram141_run0 : Option (Grid 12) := box30328_3_gram141_run0Rows.map Grid.ofRows
private theorem box30328_3_gram141_run0_eq : (box30328_3_gram140_left.bind (run row30328Orientation.signs 32 0x653232a063b865838653a253a372a072a051a1b032a08670637063b853b7867380738753a372607272a0b370637032706520b3105310a0726072b052b271b07171b072a031707130)) = box30328_3_gram141_run0 := by decide +kernel

private def box30328_3_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram141_run0.bind (run row30328Orientation.signs 4 0x653232a063b86583))).map Grid.toRows)
private def box30328_3_gram141_run32 : Option (Grid 12) := box30328_3_gram141_run32Rows.map Grid.ofRows
private theorem box30328_3_gram141_run32_eq : (box30328_3_gram141_run0.bind (run row30328Orientation.signs 4 0x653232a063b86583)) = box30328_3_gram141_run32 := by decide +kernel

private theorem box30328_3_gram141_run : box30328_3_gram140_left.bind (run row30328Orientation.signs 36 0x653232a063b865838653a253a372a072a051a1b032a08670637063b853b7867380738753a372607272a0b370637032706520b3105310a0726072b052b271b07171b072a031707130) = box30328_3_gram141_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x653232a063b865838653a253a372a072a051a1b032a08670637063b853b7867380738753a372607272a0b370637032706520b3105310a0726072b052b271b07171b072a031707130 box30328_3_gram141_run0_eq (box30328_3_gram141_run32_eq)

def box30328_3_gram141 : Tree 12 := .close 36 0x653232a063b865838653a253a372a072a051a1b032a08670637063b853b7867380738753a372607272a0b370637032706520b3105310a0726072b052b271b07171b072a031707130
private theorem box30328_3_gram141_checked : box30328_3_gram141.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram140_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram141_run (by decide +kernel)

private def box30328_3_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram140_right.bind (run row30328Orientation.signs 32 0x728676b572b5b265658387638653825353828732653232a0873063b882b680b68253b3a2a37232a08670823080738753a372b2a032a0637065205310a0b5a37260725370317072507130))).map Grid.toRows)
private def box30328_3_gram142_run0 : Option (Grid 12) := box30328_3_gram142_run0Rows.map Grid.ofRows
private theorem box30328_3_gram142_run0_eq : (box30328_3_gram140_right.bind (run row30328Orientation.signs 32 0x728676b572b5b265658387638653825353828732653232a0873063b882b680b68253b3a2a37232a08670823080738753a372b2a032a0637065205310a0b5a37260725370317072507130)) = box30328_3_gram142_run0 := by decide +kernel

private def box30328_3_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram142_run0.bind (run row30328Orientation.signs 5 0x728676b572b5b2656583))).map Grid.toRows)
private def box30328_3_gram142_run32 : Option (Grid 12) := box30328_3_gram142_run32Rows.map Grid.ofRows
private theorem box30328_3_gram142_run32_eq : (box30328_3_gram142_run0.bind (run row30328Orientation.signs 5 0x728676b572b5b2656583)) = box30328_3_gram142_run32 := by decide +kernel

private theorem box30328_3_gram142_run : box30328_3_gram140_right.bind (run row30328Orientation.signs 37 0x728676b572b5b265658387638653825353828732653232a0873063b882b680b68253b3a2a37232a08670823080738753a372b2a032a0637065205310a0b5a37260725370317072507130) = box30328_3_gram142_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x728676b572b5b265658387638653825353828732653232a0873063b882b680b68253b3a2a37232a08670823080738753a372b2a032a0637065205310a0b5a37260725370317072507130 box30328_3_gram142_run0_eq (box30328_3_gram142_run32_eq)

def box30328_3_gram142 : Tree 12 := .close 37 0x728676b572b5b265658387638653825353828732653232a0873063b882b680b68253b3a2a37232a08670823080738753a372b2a032a0637065205310a0b5a37260725370317072507130
private theorem box30328_3_gram142_checked : box30328_3_gram142.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram140_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram142_run (by decide +kernel)

def box30328_3_gram140 : Tree 12 := .split 32 0x317232a0a372a051a1b071b072a032a0a372b052a051a1b0b2a072a0327072b5a0b571a5b0a56372b052a051a1b0b2a0327072b5a0b5b052b2a0a0b5b0a5ba75 0 7 (98039955711042) box30328_3_gram141 box30328_3_gram142
private theorem box30328_3_gram140_checked : box30328_3_gram140.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram138_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram140_run box30328_3_gram140_left_eq box30328_3_gram140_right_eq box30328_3_gram141_checked box30328_3_gram142_checked

def box30328_3_gram138 : Tree 12 := .split 1 0xa073 5 7 (-181594186095601) box30328_3_gram139 box30328_3_gram140
private theorem box30328_3_gram138_checked : box30328_3_gram138.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram134_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram138_run box30328_3_gram138_left_eq box30328_3_gram138_right_eq box30328_3_gram139_checked box30328_3_gram140_checked

def box30328_3_gram134 : Tree 12 := .split 4 0x6120b052a0512150 0 7 (86208089128671) box30328_3_gram135 box30328_3_gram138
private theorem box30328_3_gram134_checked : box30328_3_gram134.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram133_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram134_run box30328_3_gram134_left_eq box30328_3_gram134_right_eq box30328_3_gram135_checked box30328_3_gram138_checked

private def box30328_3_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram133_right.bind (run row30328Orientation.signs 1 0x6120))).map Grid.toRows)
private def box30328_3_gram143_run0 : Option (Grid 12) := box30328_3_gram143_run0Rows.map Grid.ofRows
private theorem box30328_3_gram143_run0_eq : (box30328_3_gram133_right.bind (run row30328Orientation.signs 1 0x6120)) = box30328_3_gram143_run0 := by decide +kernel

private theorem box30328_3_gram143_run : box30328_3_gram133_right.bind (run row30328Orientation.signs 1 0x6120) = box30328_3_gram143_run0 :=
  box30328_3_gram143_run0_eq

private def box30328_3_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram143_run0 0 0 0 7 (86208089128671) false).map Grid.toRows)
private def box30328_3_gram143_left : Option (Grid 12) := box30328_3_gram143_leftRows.map Grid.ofRows
private theorem box30328_3_gram143_left_eq : splitChild? row30328Orientation.signs box30328_3_gram143_run0 0 0 0 7 (86208089128671) false = box30328_3_gram143_left := by decide +kernel

private def box30328_3_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram143_run0 0 0 0 7 (86208089128671) true).map Grid.toRows)
private def box30328_3_gram143_right : Option (Grid 12) := box30328_3_gram143_rightRows.map Grid.ofRows
private theorem box30328_3_gram143_right_eq : splitChild? row30328Orientation.signs box30328_3_gram143_run0 0 0 0 7 (86208089128671) true = box30328_3_gram143_right := by decide +kernel

private theorem box30328_3_gram144_run : box30328_3_gram143_left.bind (run row30328Orientation.signs 0 0x0) = box30328_3_gram143_left :=
  run_from_zero row30328Orientation.signs 0 box30328_3_gram143_left

private def box30328_3_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram143_left 0 0 5 7 (-181594186095601) false).map Grid.toRows)
private def box30328_3_gram144_left : Option (Grid 12) := box30328_3_gram144_leftRows.map Grid.ofRows
private theorem box30328_3_gram144_left_eq : splitChild? row30328Orientation.signs box30328_3_gram143_left 0 0 5 7 (-181594186095601) false = box30328_3_gram144_left := by decide +kernel

private def box30328_3_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram143_left 0 0 5 7 (-181594186095601) true).map Grid.toRows)
private def box30328_3_gram144_right : Option (Grid 12) := box30328_3_gram144_rightRows.map Grid.ofRows
private theorem box30328_3_gram144_right_eq : splitChild? row30328Orientation.signs box30328_3_gram143_left 0 0 5 7 (-181594186095601) true = box30328_3_gram144_right := by decide +kernel

private def box30328_3_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram144_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_3_gram145_run0 : Option (Grid 12) := box30328_3_gram145_run0Rows.map Grid.ofRows
private theorem box30328_3_gram145_run0_eq : (box30328_3_gram144_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_3_gram145_run0 := by decide +kernel

private theorem box30328_3_gram145_run : box30328_3_gram144_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_3_gram145_run0 :=
  box30328_3_gram145_run0_eq

def box30328_3_gram145 : Tree 12 := .close 1 0x7150
private theorem box30328_3_gram145_checked : box30328_3_gram145.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram144_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram145_run (by decide +kernel)

private def box30328_3_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram144_right.bind (run row30328Orientation.signs 32 0xa0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1b2a092a672b5a0b5b0a5b0a2a0b1a1b0b2a0a0b571a5b0a5b0a2a0b1a1b0b2a0a0b5b0a2b2a0a0b5b052b2a5b0a5ba75))).map Grid.toRows)
private def box30328_3_gram146_run0 : Option (Grid 12) := box30328_3_gram146_run0Rows.map Grid.ofRows
private theorem box30328_3_gram146_run0_eq : (box30328_3_gram144_right.bind (run row30328Orientation.signs 32 0xa0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1b2a092a672b5a0b5b0a5b0a2a0b1a1b0b2a0a0b571a5b0a5b0a2a0b1a1b0b2a0a0b5b0a2b2a0a0b5b052b2a5b0a5ba75)) = box30328_3_gram146_run0 := by decide +kernel

private def box30328_3_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram146_run0.bind (run row30328Orientation.signs 8 0xa0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5))).map Grid.toRows)
private def box30328_3_gram146_run32 : Option (Grid 12) := box30328_3_gram146_run32Rows.map Grid.ofRows
private theorem box30328_3_gram146_run32_eq : (box30328_3_gram146_run0.bind (run row30328Orientation.signs 8 0xa0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5)) = box30328_3_gram146_run32 := by decide +kernel

private theorem box30328_3_gram146_run : box30328_3_gram144_right.bind (run row30328Orientation.signs 40 0xa0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1b2a092a672b5a0b5b0a5b0a2a0b1a1b0b2a0a0b571a5b0a5b0a2a0b1a1b0b2a0a0b5b0a2b2a0a0b5b052b2a5b0a5ba75) = box30328_3_gram146_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0xa0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1b2a092a672b5a0b5b0a5b0a2a0b1a1b0b2a0a0b571a5b0a5b0a2a0b1a1b0b2a0a0b5b0a2b2a0a0b5b052b2a5b0a5ba75 box30328_3_gram146_run0_eq (box30328_3_gram146_run32_eq)

private def box30328_3_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram146_run32 0 0 0 5 (192694888370008) false).map Grid.toRows)
private def box30328_3_gram146_left : Option (Grid 12) := box30328_3_gram146_leftRows.map Grid.ofRows
private theorem box30328_3_gram146_left_eq : splitChild? row30328Orientation.signs box30328_3_gram146_run32 0 0 0 5 (192694888370008) false = box30328_3_gram146_left := by decide +kernel

private def box30328_3_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_3_gram146_run32 0 0 0 5 (192694888370008) true).map Grid.toRows)
private def box30328_3_gram146_right : Option (Grid 12) := box30328_3_gram146_rightRows.map Grid.ofRows
private theorem box30328_3_gram146_right_eq : splitChild? row30328Orientation.signs box30328_3_gram146_run32 0 0 0 5 (192694888370008) true = box30328_3_gram146_right := by decide +kernel

private def box30328_3_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram146_left.bind (run row30328Orientation.signs 32 0xa1727152a2b172b1b271b2617261a1b072a0716061a9a2b5a0b5b1a5a672917261726072b052a051ba21a6b0a1b0b2a072a0a0b5b1a5b0a597a2a17260727152b052a2b17251a051ba21a1b071b0b2a02150))).map Grid.toRows)
private def box30328_3_gram147_run0 : Option (Grid 12) := box30328_3_gram147_run0Rows.map Grid.ofRows
private theorem box30328_3_gram147_run0_eq : (box30328_3_gram146_left.bind (run row30328Orientation.signs 32 0xa1727152a2b172b1b271b2617261a1b072a0716061a9a2b5a0b5b1a5a672917261726072b052a051ba21a6b0a1b0b2a072a0a0b5b1a5b0a597a2a17260727152b052a2b17251a051ba21a1b071b0b2a02150)) = box30328_3_gram147_run0 := by decide +kernel

private def box30328_3_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram147_run0.bind (run row30328Orientation.signs 9 0xa1727152a2b172b1b271b2617261a1b072a0))).map Grid.toRows)
private def box30328_3_gram147_run32 : Option (Grid 12) := box30328_3_gram147_run32Rows.map Grid.ofRows
private theorem box30328_3_gram147_run32_eq : (box30328_3_gram147_run0.bind (run row30328Orientation.signs 9 0xa1727152a2b172b1b271b2617261a1b072a0)) = box30328_3_gram147_run32 := by decide +kernel

private theorem box30328_3_gram147_run : box30328_3_gram146_left.bind (run row30328Orientation.signs 41 0xa1727152a2b172b1b271b2617261a1b072a0716061a9a2b5a0b5b1a5a672917261726072b052a051ba21a6b0a1b0b2a072a0a0b5b1a5b0a597a2a17260727152b052a2b17251a051ba21a1b071b0b2a02150) = box30328_3_gram147_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0xa1727152a2b172b1b271b2617261a1b072a0716061a9a2b5a0b5b1a5a672917261726072b052a051ba21a6b0a1b0b2a072a0a0b5b1a5b0a597a2a17260727152b052a2b17251a051ba21a1b071b0b2a02150 box30328_3_gram147_run0_eq (box30328_3_gram147_run32_eq)

def box30328_3_gram147 : Tree 12 := .close 41 0xa1727152a2b172b1b271b2617261a1b072a0716061a9a2b5a0b5b1a5a672917261726072b052a051ba21a6b0a1b0b2a072a0a0b5b1a5b0a597a2a17260727152b052a2b17251a051ba21a1b071b0b2a02150
private theorem box30328_3_gram147_checked : box30328_3_gram147.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram146_left = true :=
  Tree.checkToFrom_close_eq box30328_3_gram147_run (by decide +kernel)

private def box30328_3_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram146_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_3_gram148_run0 : Option (Grid 12) := box30328_3_gram148_run0Rows.map Grid.ofRows
private theorem box30328_3_gram148_run0_eq : (box30328_3_gram146_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_3_gram148_run0 := by decide +kernel

private theorem box30328_3_gram148_run : box30328_3_gram146_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_3_gram148_run0 :=
  box30328_3_gram148_run0_eq

def box30328_3_gram148 : Tree 12 := .close 1 0x7150
private theorem box30328_3_gram148_checked : box30328_3_gram148.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram146_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram148_run (by decide +kernel)

def box30328_3_gram146 : Tree 12 := .split 40 0xa0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b0a2a0b1b2a092a672b5a0b5b0a5b0a2a0b1a1b0b2a0a0b571a5b0a5b0a2a0b1a1b0b2a0a0b5b0a2b2a0a0b5b052b2a5b0a5ba75 0 5 (192694888370008) box30328_3_gram147 box30328_3_gram148
private theorem box30328_3_gram146_checked : box30328_3_gram146.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram144_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram146_run box30328_3_gram146_left_eq box30328_3_gram146_right_eq box30328_3_gram147_checked box30328_3_gram148_checked

def box30328_3_gram144 : Tree 12 := .split 0 0x0 5 7 (-181594186095601) box30328_3_gram145 box30328_3_gram146
private theorem box30328_3_gram144_checked : box30328_3_gram144.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram143_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram144_run box30328_3_gram144_left_eq box30328_3_gram144_right_eq box30328_3_gram145_checked box30328_3_gram146_checked

private def box30328_3_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_3_gram143_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_3_gram149_run0 : Option (Grid 12) := box30328_3_gram149_run0Rows.map Grid.ofRows
private theorem box30328_3_gram149_run0_eq : (box30328_3_gram143_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_3_gram149_run0 := by decide +kernel

private theorem box30328_3_gram149_run : box30328_3_gram143_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_3_gram149_run0 :=
  box30328_3_gram149_run0_eq

def box30328_3_gram149 : Tree 12 := .close 1 0x7150
private theorem box30328_3_gram149_checked : box30328_3_gram149.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram143_right = true :=
  Tree.checkToFrom_close_eq box30328_3_gram149_run (by decide +kernel)

def box30328_3_gram143 : Tree 12 := .split 1 0x6120 0 7 (86208089128671) box30328_3_gram144 box30328_3_gram149
private theorem box30328_3_gram143_checked : box30328_3_gram143.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram133_right = true :=
  Tree.checkToFrom_split_eq box30328_3_gram143_run box30328_3_gram143_left_eq box30328_3_gram143_right_eq box30328_3_gram144_checked box30328_3_gram149_checked

def box30328_3_gram133 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (180863021787637) box30328_3_gram134 box30328_3_gram143
theorem box30328_3_gram133_checked : box30328_3_gram133.checkToFrom row30328Orientation.signs (fun _ => false) box30328_3_gram132_left = true :=
  Tree.checkToFrom_split_eq box30328_3_gram133_run box30328_3_gram133_left_eq box30328_3_gram133_right_eq box30328_3_gram134_checked box30328_3_gram143_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
