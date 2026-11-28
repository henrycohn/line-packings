module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box22.Bounds

/-! # Gram checks for row 30328 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_22_gram273_run : box30328_22_gram265_right.bind (run row30328Orientation.signs 0 0x0) = box30328_22_gram265_right :=
  run_from_zero row30328Orientation.signs 0 box30328_22_gram265_right

private def box30328_22_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram265_right 0 0 5 7 (-145365376474197) false).map Grid.toRows)
private def box30328_22_gram273_left : Option (Grid 12) := box30328_22_gram273_leftRows.map Grid.ofRows
private theorem box30328_22_gram273_left_eq : splitChild? row30328Orientation.signs box30328_22_gram265_right 0 0 5 7 (-145365376474197) false = box30328_22_gram273_left := by decide +kernel

private def box30328_22_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram265_right 0 0 5 7 (-145365376474197) true).map Grid.toRows)
private def box30328_22_gram273_right : Option (Grid 12) := box30328_22_gram273_rightRows.map Grid.ofRows
private theorem box30328_22_gram273_right_eq : splitChild? row30328Orientation.signs box30328_22_gram265_right 0 0 5 7 (-145365376474197) true = box30328_22_gram273_right := by decide +kernel

private def box30328_22_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram273_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75))).map Grid.toRows)
private def box30328_22_gram274_run0 : Option (Grid 12) := box30328_22_gram274_run0Rows.map Grid.ofRows
private theorem box30328_22_gram274_run0_eq : (box30328_22_gram273_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75)) = box30328_22_gram274_run0 := by decide +kernel

private theorem box30328_22_gram274_run : box30328_22_gram273_left.bind (run row30328Orientation.signs 3 0xa1b5b2a5ba75) = box30328_22_gram274_run0 :=
  box30328_22_gram274_run0_eq

private def box30328_22_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram274_run0 0 0 0 5 (150992513048507) false).map Grid.toRows)
private def box30328_22_gram274_left : Option (Grid 12) := box30328_22_gram274_leftRows.map Grid.ofRows
private theorem box30328_22_gram274_left_eq : splitChild? row30328Orientation.signs box30328_22_gram274_run0 0 0 0 5 (150992513048507) false = box30328_22_gram274_left := by decide +kernel

private def box30328_22_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram274_run0 0 0 0 5 (150992513048507) true).map Grid.toRows)
private def box30328_22_gram274_right : Option (Grid 12) := box30328_22_gram274_rightRows.map Grid.ofRows
private theorem box30328_22_gram274_right_eq : splitChild? row30328Orientation.signs box30328_22_gram274_run0 0 0 0 5 (150992513048507) true = box30328_22_gram274_right := by decide +kernel

private def box30328_22_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram274_left.bind (run row30328Orientation.signs 32 0xa8b780738753a6725310321053b7b3a03170a372317271b072a032a0a372a072b071a05171b072a032a072b5a0b571a5a372a172b052b271a051a1b072a032a072b5a0b5b0a5a372b052b271a051a1b071b072a032a07120312072b5a0b571a5b0a5b052a051a1b0b2a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_22_gram275_run0 : Option (Grid 12) := box30328_22_gram275_run0Rows.map Grid.ofRows
private theorem box30328_22_gram275_run0_eq : (box30328_22_gram274_left.bind (run row30328Orientation.signs 32 0xa8b780738753a6725310321053b7b3a03170a372317271b072a032a0a372a072b071a05171b072a032a072b5a0b571a5a372a172b052b271a051a1b072a032a072b5a0b5b0a5a372b052b271a051a1b071b072a032a07120312072b5a0b571a5b0a5b052a051a1b0b2a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150)) = box30328_22_gram275_run0 := by decide +kernel

private def box30328_22_gram275_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram275_run0.bind (run row30328Orientation.signs 32 0xa8b780738753a6725310321053b7b3a03170a372317271b072a032a0a372a072b071a05171b072a032a072b5a0b571a5a372a172b052b271a051a1b072a032a072b5a0b5b0a5a372b052b271a051a1b071b072a032a071203120))).map Grid.toRows)
private def box30328_22_gram275_run32 : Option (Grid 12) := box30328_22_gram275_run32Rows.map Grid.ofRows
private theorem box30328_22_gram275_run32_eq : (box30328_22_gram275_run0.bind (run row30328Orientation.signs 32 0xa8b780738753a6725310321053b7b3a03170a372317271b072a032a0a372a072b071a05171b072a032a072b5a0b571a5a372a172b052b271a051a1b072a032a072b5a0b5b0a5a372b052b271a051a1b071b072a032a071203120)) = box30328_22_gram275_run32 := by decide +kernel

private def box30328_22_gram275_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram275_run32.bind (run row30328Orientation.signs 13 0xa8b780738753a6725310321053b7b3a03170a372317271b072a0))).map Grid.toRows)
private def box30328_22_gram275_run64 : Option (Grid 12) := box30328_22_gram275_run64Rows.map Grid.ofRows
private theorem box30328_22_gram275_run64_eq : (box30328_22_gram275_run32.bind (run row30328Orientation.signs 13 0xa8b780738753a6725310321053b7b3a03170a372317271b072a0)) = box30328_22_gram275_run64 := by decide +kernel

private theorem box30328_22_gram275_run : box30328_22_gram274_left.bind (run row30328Orientation.signs 77 0xa8b780738753a6725310321053b7b3a03170a372317271b072a032a0a372a072b071a05171b072a032a072b5a0b571a5a372a172b052b271a051a1b072a032a072b5a0b5b0a5a372b052b271a051a1b071b072a032a07120312072b5a0b571a5b0a5b052a051a1b0b2a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150) = box30328_22_gram275_run64 :=
  run_from_eq row30328Orientation.signs 32 45 0xa8b780738753a6725310321053b7b3a03170a372317271b072a032a0a372a072b071a05171b072a032a072b5a0b571a5a372a172b052b271a051a1b072a032a072b5a0b5b0a5a372b052b271a051a1b071b072a032a07120312072b5a0b571a5b0a5b052a051a1b0b2a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 box30328_22_gram275_run0_eq (run_from_eq row30328Orientation.signs 32 13 0xa8b780738753a6725310321053b7b3a03170a372317271b072a032a0a372a072b071a05171b072a032a072b5a0b571a5a372a172b052b271a051a1b072a032a072b5a0b5b0a5a372b052b271a051a1b071b072a032a071203120 box30328_22_gram275_run32_eq (box30328_22_gram275_run64_eq))

private def box30328_22_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram275_run64 0 0 0 7 (105357406632722) false).map Grid.toRows)
private def box30328_22_gram275_left : Option (Grid 12) := box30328_22_gram275_leftRows.map Grid.ofRows
private theorem box30328_22_gram275_left_eq : splitChild? row30328Orientation.signs box30328_22_gram275_run64 0 0 0 7 (105357406632722) false = box30328_22_gram275_left := by decide +kernel

private def box30328_22_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram275_run64 0 0 0 7 (105357406632722) true).map Grid.toRows)
private def box30328_22_gram275_right : Option (Grid 12) := box30328_22_gram275_rightRows.map Grid.ofRows
private theorem box30328_22_gram275_right_eq : splitChild? row30328Orientation.signs box30328_22_gram275_run64 0 0 0 7 (105357406632722) true = box30328_22_gram275_right := by decide +kernel

private def box30328_22_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram275_left.bind (run row30328Orientation.signs 32 0x80b660856583807386536572637260728762b07165b086a072a063b882b680a38673a8538753a25382536372a07260725310321082a3a853a37272a031708230))).map Grid.toRows)
private def box30328_22_gram276_run0 : Option (Grid 12) := box30328_22_gram276_run0Rows.map Grid.ofRows
private theorem box30328_22_gram276_run0_eq : (box30328_22_gram275_left.bind (run row30328Orientation.signs 32 0x80b660856583807386536572637260728762b07165b086a072a063b882b680a38673a8538753a25382536372a07260725310321082a3a853a37272a031708230)) = box30328_22_gram276_run0 := by decide +kernel

private theorem box30328_22_gram276_run : box30328_22_gram275_left.bind (run row30328Orientation.signs 32 0x80b660856583807386536572637260728762b07165b086a072a063b882b680a38673a8538753a25382536372a07260725310321082a3a853a37272a031708230) = box30328_22_gram276_run0 :=
  box30328_22_gram276_run0_eq

def box30328_22_gram276 : Tree 12 := .close 32 0x80b660856583807386536572637260728762b07165b086a072a063b882b680a38673a8538753a25382536372a07260725310321082a3a853a37272a031708230
private theorem box30328_22_gram276_checked : box30328_22_gram276.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram275_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram276_run (by decide +kernel)

private def box30328_22_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram275_right.bind (run row30328Orientation.signs 22 0x852082b68073865387628052653263b882b6637286a08073a85387538253a372823053103210807360723170))).map Grid.toRows)
private def box30328_22_gram277_run0 : Option (Grid 12) := box30328_22_gram277_run0Rows.map Grid.ofRows
private theorem box30328_22_gram277_run0_eq : (box30328_22_gram275_right.bind (run row30328Orientation.signs 22 0x852082b68073865387628052653263b882b6637286a08073a85387538253a372823053103210807360723170)) = box30328_22_gram277_run0 := by decide +kernel

private theorem box30328_22_gram277_run : box30328_22_gram275_right.bind (run row30328Orientation.signs 22 0x852082b68073865387628052653263b882b6637286a08073a85387538253a372823053103210807360723170) = box30328_22_gram277_run0 :=
  box30328_22_gram277_run0_eq

def box30328_22_gram277 : Tree 12 := .close 22 0x852082b68073865387628052653263b882b6637286a08073a85387538253a372823053103210807360723170
private theorem box30328_22_gram277_checked : box30328_22_gram277.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram275_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram277_run (by decide +kernel)

def box30328_22_gram275 : Tree 12 := .split 77 0xa8b780738753a6725310321053b7b3a03170a372317271b072a032a0a372a072b071a05171b072a032a072b5a0b571a5a372a172b052b271a051a1b072a032a072b5a0b5b0a5a372b052b271a051a1b071b072a032a07120312072b5a0b571a5b0a5b052a051a1b0b2a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a0512150 0 7 (105357406632722) box30328_22_gram276 box30328_22_gram277
private theorem box30328_22_gram275_checked : box30328_22_gram275.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram274_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram275_run box30328_22_gram275_left_eq box30328_22_gram275_right_eq box30328_22_gram276_checked box30328_22_gram277_checked

private def box30328_22_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram274_right.bind (run row30328Orientation.signs 32 0x317232a0a37232a0a37271b072a032a0a3726072b052a051a1b032a0a672a372b2a072a032a0a370712072b5a0b571a5b0a56372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b0522150))).map Grid.toRows)
private def box30328_22_gram278_run0 : Option (Grid 12) := box30328_22_gram278_run0Rows.map Grid.ofRows
private theorem box30328_22_gram278_run0_eq : (box30328_22_gram274_right.bind (run row30328Orientation.signs 32 0x317232a0a37232a0a37271b072a032a0a3726072b052a051a1b032a0a672a372b2a072a032a0a370712072b5a0b571a5b0a56372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b0522150)) = box30328_22_gram278_run0 := by decide +kernel

private def box30328_22_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram278_run0.bind (run row30328Orientation.signs 17 0x317232a0a37232a0a37271b072a032a0a3726072b052a051a1b032a0a672a372b2a0))).map Grid.toRows)
private def box30328_22_gram278_run32 : Option (Grid 12) := box30328_22_gram278_run32Rows.map Grid.ofRows
private theorem box30328_22_gram278_run32_eq : (box30328_22_gram278_run0.bind (run row30328Orientation.signs 17 0x317232a0a37232a0a37271b072a032a0a3726072b052a051a1b032a0a672a372b2a0)) = box30328_22_gram278_run32 := by decide +kernel

private theorem box30328_22_gram278_run : box30328_22_gram274_right.bind (run row30328Orientation.signs 49 0x317232a0a37232a0a37271b072a032a0a3726072b052a051a1b032a0a672a372b2a072a032a0a370712072b5a0b571a5b0a56372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b0522150) = box30328_22_gram278_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x317232a0a37232a0a37271b072a032a0a3726072b052a051a1b032a0a672a372b2a072a032a0a370712072b5a0b571a5b0a56372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b0522150 box30328_22_gram278_run0_eq (box30328_22_gram278_run32_eq)

private def box30328_22_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram278_run32 0 0 0 7 (105357406632722) false).map Grid.toRows)
private def box30328_22_gram278_left : Option (Grid 12) := box30328_22_gram278_leftRows.map Grid.ofRows
private theorem box30328_22_gram278_left_eq : splitChild? row30328Orientation.signs box30328_22_gram278_run32 0 0 0 7 (105357406632722) false = box30328_22_gram278_left := by decide +kernel

private def box30328_22_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram278_run32 0 0 0 7 (105357406632722) true).map Grid.toRows)
private def box30328_22_gram278_right : Option (Grid 12) := box30328_22_gram278_rightRows.map Grid.ofRows
private theorem box30328_22_gram278_right_eq : splitChild? row30328Orientation.signs box30328_22_gram278_run32 0 0 0 7 (105357406632722) true = box30328_22_gram278_right := by decide +kernel

private def box30328_22_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram278_left.bind (run row30328Orientation.signs 32 0x852082b68073867287628052873272a0873082b680b6a2b58673825363b88673827380738753b271b071a051b3a0637053103210a372a172a072607271b072a031707120))).map Grid.toRows)
private def box30328_22_gram279_run0 : Option (Grid 12) := box30328_22_gram279_run0Rows.map Grid.ofRows
private theorem box30328_22_gram279_run0_eq : (box30328_22_gram278_left.bind (run row30328Orientation.signs 32 0x852082b68073867287628052873272a0873082b680b6a2b58673825363b88673827380738753b271b071a051b3a0637053103210a372a172a072607271b072a031707120)) = box30328_22_gram279_run0 := by decide +kernel

private def box30328_22_gram279_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram279_run0.bind (run row30328Orientation.signs 2 0x852082b6))).map Grid.toRows)
private def box30328_22_gram279_run32 : Option (Grid 12) := box30328_22_gram279_run32Rows.map Grid.ofRows
private theorem box30328_22_gram279_run32_eq : (box30328_22_gram279_run0.bind (run row30328Orientation.signs 2 0x852082b6)) = box30328_22_gram279_run32 := by decide +kernel

private theorem box30328_22_gram279_run : box30328_22_gram278_left.bind (run row30328Orientation.signs 34 0x852082b68073867287628052873272a0873082b680b6a2b58673825363b88673827380738753b271b071a051b3a0637053103210a372a172a072607271b072a031707120) = box30328_22_gram279_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x852082b68073867287628052873272a0873082b680b6a2b58673825363b88673827380738753b271b071a051b3a0637053103210a372a172a072607271b072a031707120 box30328_22_gram279_run0_eq (box30328_22_gram279_run32_eq)

def box30328_22_gram279 : Tree 12 := .close 34 0x852082b68073867287628052873272a0873082b680b6a2b58673825363b88673827380738753b271b071a051b3a0637053103210a372a172a072607271b072a031707120
private theorem box30328_22_gram279_checked : box30328_22_gram279.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram278_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram279_run (by decide +kernel)

private def box30328_22_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram278_right.bind (run row30328Orientation.signs 28 0x652065878765607365326370873063b886728052873082b6805286a082b68253a8b0b3a086708230a8b78073a8538753a372531032103170))).map Grid.toRows)
private def box30328_22_gram280_run0 : Option (Grid 12) := box30328_22_gram280_run0Rows.map Grid.ofRows
private theorem box30328_22_gram280_run0_eq : (box30328_22_gram278_right.bind (run row30328Orientation.signs 28 0x652065878765607365326370873063b886728052873082b6805286a082b68253a8b0b3a086708230a8b78073a8538753a372531032103170)) = box30328_22_gram280_run0 := by decide +kernel

private theorem box30328_22_gram280_run : box30328_22_gram278_right.bind (run row30328Orientation.signs 28 0x652065878765607365326370873063b886728052873082b6805286a082b68253a8b0b3a086708230a8b78073a8538753a372531032103170) = box30328_22_gram280_run0 :=
  box30328_22_gram280_run0_eq

def box30328_22_gram280 : Tree 12 := .close 28 0x652065878765607365326370873063b886728052873082b6805286a082b68253a8b0b3a086708230a8b78073a8538753a372531032103170
private theorem box30328_22_gram280_checked : box30328_22_gram280.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram278_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram280_run (by decide +kernel)

def box30328_22_gram278 : Tree 12 := .split 49 0x317232a0a37232a0a37271b072a032a0a3726072b052a051a1b032a0a672a372b2a072a032a0a370712072b5a0b571a5b0a56372b052a051a1b0b2a072a032a0a370a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b0522150 0 7 (105357406632722) box30328_22_gram279 box30328_22_gram280
private theorem box30328_22_gram278_checked : box30328_22_gram278.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram274_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram278_run box30328_22_gram278_left_eq box30328_22_gram278_right_eq box30328_22_gram279_checked box30328_22_gram280_checked

def box30328_22_gram274 : Tree 12 := .split 3 0xa1b5b2a5ba75 0 5 (150992513048507) box30328_22_gram275 box30328_22_gram278
private theorem box30328_22_gram274_checked : box30328_22_gram274.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram273_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram274_run box30328_22_gram274_left_eq box30328_22_gram274_right_eq box30328_22_gram275_checked box30328_22_gram278_checked

private def box30328_22_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram273_right.bind (run row30328Orientation.signs 4 0x65a7b3a787b5ba75))).map Grid.toRows)
private def box30328_22_gram281_run0 : Option (Grid 12) := box30328_22_gram281_run0Rows.map Grid.ofRows
private theorem box30328_22_gram281_run0_eq : (box30328_22_gram273_right.bind (run row30328Orientation.signs 4 0x65a7b3a787b5ba75)) = box30328_22_gram281_run0 := by decide +kernel

private theorem box30328_22_gram281_run : box30328_22_gram273_right.bind (run row30328Orientation.signs 4 0x65a7b3a787b5ba75) = box30328_22_gram281_run0 :=
  box30328_22_gram281_run0_eq

private def box30328_22_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram281_run0 0 0 0 5 (150992513048507) false).map Grid.toRows)
private def box30328_22_gram281_left : Option (Grid 12) := box30328_22_gram281_leftRows.map Grid.ofRows
private theorem box30328_22_gram281_left_eq : splitChild? row30328Orientation.signs box30328_22_gram281_run0 0 0 0 5 (150992513048507) false = box30328_22_gram281_left := by decide +kernel

private def box30328_22_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram281_run0 0 0 0 5 (150992513048507) true).map Grid.toRows)
private def box30328_22_gram281_right : Option (Grid 12) := box30328_22_gram281_rightRows.map Grid.ofRows
private theorem box30328_22_gram281_right_eq : splitChild? row30328Orientation.signs box30328_22_gram281_run0 0 0 0 5 (150992513048507) true = box30328_22_gram281_right := by decide +kernel

private def box30328_22_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram281_left.bind (run row30328Orientation.signs 3 0x72a0a0b52150))).map Grid.toRows)
private def box30328_22_gram282_run0 : Option (Grid 12) := box30328_22_gram282_run0Rows.map Grid.ofRows
private theorem box30328_22_gram282_run0_eq : (box30328_22_gram281_left.bind (run row30328Orientation.signs 3 0x72a0a0b52150)) = box30328_22_gram282_run0 := by decide +kernel

private theorem box30328_22_gram282_run : box30328_22_gram281_left.bind (run row30328Orientation.signs 3 0x72a0a0b52150) = box30328_22_gram282_run0 :=
  box30328_22_gram282_run0_eq

private def box30328_22_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram282_run0 0 0 0 7 (105357406632722) false).map Grid.toRows)
private def box30328_22_gram282_left : Option (Grid 12) := box30328_22_gram282_leftRows.map Grid.ofRows
private theorem box30328_22_gram282_left_eq : splitChild? row30328Orientation.signs box30328_22_gram282_run0 0 0 0 7 (105357406632722) false = box30328_22_gram282_left := by decide +kernel

private def box30328_22_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram282_run0 0 0 0 7 (105357406632722) true).map Grid.toRows)
private def box30328_22_gram282_right : Option (Grid 12) := box30328_22_gram282_rightRows.map Grid.ofRows
private theorem box30328_22_gram282_right_eq : splitChild? row30328Orientation.signs box30328_22_gram282_run0 0 0 0 7 (105357406632722) true = box30328_22_gram282_right := by decide +kernel

private def box30328_22_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram282_left.bind (run row30328Orientation.signs 9 0xb0a7b075a075b052a051b210a1b7b0a77120))).map Grid.toRows)
private def box30328_22_gram283_run0 : Option (Grid 12) := box30328_22_gram283_run0Rows.map Grid.ofRows
private theorem box30328_22_gram283_run0_eq : (box30328_22_gram282_left.bind (run row30328Orientation.signs 9 0xb0a7b075a075b052a051b210a1b7b0a77120)) = box30328_22_gram283_run0 := by decide +kernel

private theorem box30328_22_gram283_run : box30328_22_gram282_left.bind (run row30328Orientation.signs 9 0xb0a7b075a075b052a051b210a1b7b0a77120) = box30328_22_gram283_run0 :=
  box30328_22_gram283_run0_eq

def box30328_22_gram283 : Tree 12 := .close 9 0xb0a7b075a075b052a051b210a1b7b0a77120
private theorem box30328_22_gram283_checked : box30328_22_gram283.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram282_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram283_run (by decide +kernel)

private def box30328_22_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram282_right.bind (run row30328Orientation.signs 32 0x6583865363727632653272a032a0531063b8a3b753b731b7a0b7a2b572b58675b2756572b05271b072a0b370b310b21031b7b0a7a2b572b5b1a571a5a175b052a05171b0b3a0b2a0a370a150a1207120a0b772b5b05272a03120b210b0a7a073))).map Grid.toRows)
private def box30328_22_gram284_run0 : Option (Grid 12) := box30328_22_gram284_run0Rows.map Grid.ofRows
private theorem box30328_22_gram284_run0_eq : (box30328_22_gram282_right.bind (run row30328Orientation.signs 32 0x6583865363727632653272a032a0531063b8a3b753b731b7a0b7a2b572b58675b2756572b05271b072a0b370b310b21031b7b0a7a2b572b5b1a571a5a175b052a05171b0b3a0b2a0a370a150a1207120a0b772b5b05272a03120b210b0a7a073)) = box30328_22_gram284_run0 := by decide +kernel

private def box30328_22_gram284_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram284_run0.bind (run row30328Orientation.signs 16 0x6583865363727632653272a032a0531063b8a3b753b731b7a0b7a2b572b58675))).map Grid.toRows)
private def box30328_22_gram284_run32 : Option (Grid 12) := box30328_22_gram284_run32Rows.map Grid.ofRows
private theorem box30328_22_gram284_run32_eq : (box30328_22_gram284_run0.bind (run row30328Orientation.signs 16 0x6583865363727632653272a032a0531063b8a3b753b731b7a0b7a2b572b58675)) = box30328_22_gram284_run32 := by decide +kernel

private theorem box30328_22_gram284_run : box30328_22_gram282_right.bind (run row30328Orientation.signs 48 0x6583865363727632653272a032a0531063b8a3b753b731b7a0b7a2b572b58675b2756572b05271b072a0b370b310b21031b7b0a7a2b572b5b1a571a5a175b052a05171b0b3a0b2a0a370a150a1207120a0b772b5b05272a03120b210b0a7a073) = box30328_22_gram284_run32 :=
  run_from_eq row30328Orientation.signs 32 16 0x6583865363727632653272a032a0531063b8a3b753b731b7a0b7a2b572b58675b2756572b05271b072a0b370b310b21031b7b0a7a2b572b5b1a571a5a175b052a05171b0b3a0b2a0a370a150a1207120a0b772b5b05272a03120b210b0a7a073 box30328_22_gram284_run0_eq (box30328_22_gram284_run32_eq)

def box30328_22_gram284 : Tree 12 := .close 48 0x6583865363727632653272a032a0531063b8a3b753b731b7a0b7a2b572b58675b2756572b05271b072a0b370b310b21031b7b0a7a2b572b5b1a571a5a175b052a05171b0b3a0b2a0a370a150a1207120a0b772b5b05272a03120b210b0a7a073
private theorem box30328_22_gram284_checked : box30328_22_gram284.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram282_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram284_run (by decide +kernel)

def box30328_22_gram282 : Tree 12 := .split 3 0x72a0a0b52150 0 7 (105357406632722) box30328_22_gram283 box30328_22_gram284
private theorem box30328_22_gram282_checked : box30328_22_gram282.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram281_left = true :=
  Tree.checkToFrom_split_eq box30328_22_gram282_run box30328_22_gram282_left_eq box30328_22_gram282_right_eq box30328_22_gram283_checked box30328_22_gram284_checked

private def box30328_22_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram281_right.bind (run row30328Orientation.signs 7 0xb05272a0b2a6a0b5a67272a02150))).map Grid.toRows)
private def box30328_22_gram285_run0 : Option (Grid 12) := box30328_22_gram285_run0Rows.map Grid.ofRows
private theorem box30328_22_gram285_run0_eq : (box30328_22_gram281_right.bind (run row30328Orientation.signs 7 0xb05272a0b2a6a0b5a67272a02150)) = box30328_22_gram285_run0 := by decide +kernel

private theorem box30328_22_gram285_run : box30328_22_gram281_right.bind (run row30328Orientation.signs 7 0xb05272a0b2a6a0b5a67272a02150) = box30328_22_gram285_run0 :=
  box30328_22_gram285_run0_eq

private def box30328_22_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram285_run0 0 0 0 7 (105357406632722) false).map Grid.toRows)
private def box30328_22_gram285_left : Option (Grid 12) := box30328_22_gram285_leftRows.map Grid.ofRows
private theorem box30328_22_gram285_left_eq : splitChild? row30328Orientation.signs box30328_22_gram285_run0 0 0 0 7 (105357406632722) false = box30328_22_gram285_left := by decide +kernel

private def box30328_22_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram285_run0 0 0 0 7 (105357406632722) true).map Grid.toRows)
private def box30328_22_gram285_right : Option (Grid 12) := box30328_22_gram285_rightRows.map Grid.ofRows
private theorem box30328_22_gram285_right_eq : splitChild? row30328Orientation.signs box30328_22_gram285_run0 0 0 0 7 (105357406632722) true = box30328_22_gram285_right := by decide +kernel

private def box30328_22_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram285_left.bind (run row30328Orientation.signs 32 0x652060b8658780b686758765807365726072b052873282a072a032a08730a8b7b0a782b680b6a2b58675b275876580736572a3726072b052b271a05172a032a0a370a1207120a0b7b0a7a2b572b571a5b052a051a1b0b210a0b7b0a7b052a051b2a0a120a0b7b052b210b0a7))).map Grid.toRows)
private def box30328_22_gram286_run0 : Option (Grid 12) := box30328_22_gram286_run0Rows.map Grid.ofRows
private theorem box30328_22_gram286_run0_eq : (box30328_22_gram285_left.bind (run row30328Orientation.signs 32 0x652060b8658780b686758765807365726072b052873282a072a032a08730a8b7b0a782b680b6a2b58675b275876580736572a3726072b052b271a05172a032a0a370a1207120a0b7b0a7a2b572b571a5b052a051a1b0b210a0b7b0a7b052a051b2a0a120a0b7b052b210b0a7)) = box30328_22_gram286_run0 := by decide +kernel

private def box30328_22_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram286_run0.bind (run row30328Orientation.signs 22 0x652060b8658780b686758765807365726072b052873282a072a032a08730a8b7b0a782b680b6a2b58675b275))).map Grid.toRows)
private def box30328_22_gram286_run32 : Option (Grid 12) := box30328_22_gram286_run32Rows.map Grid.ofRows
private theorem box30328_22_gram286_run32_eq : (box30328_22_gram286_run0.bind (run row30328Orientation.signs 22 0x652060b8658780b686758765807365726072b052873282a072a032a08730a8b7b0a782b680b6a2b58675b275)) = box30328_22_gram286_run32 := by decide +kernel

private theorem box30328_22_gram286_run : box30328_22_gram285_left.bind (run row30328Orientation.signs 54 0x652060b8658780b686758765807365726072b052873282a072a032a08730a8b7b0a782b680b6a2b58675b275876580736572a3726072b052b271a05172a032a0a370a1207120a0b7b0a7a2b572b571a5b052a051a1b0b210a0b7b0a7b052a051b2a0a120a0b7b052b210b0a7) = box30328_22_gram286_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x652060b8658780b686758765807365726072b052873282a072a032a08730a8b7b0a782b680b6a2b58675b275876580736572a3726072b052b271a05172a032a0a370a1207120a0b7b0a7a2b572b571a5b052a051a1b0b210a0b7b0a7b052a051b2a0a120a0b7b052b210b0a7 box30328_22_gram286_run0_eq (box30328_22_gram286_run32_eq)

def box30328_22_gram286 : Tree 12 := .close 54 0x652060b8658780b686758765807365726072b052873282a072a032a08730a8b7b0a782b680b6a2b58675b275876580736572a3726072b052b271a05172a032a0a370a1207120a0b7b0a7a2b572b571a5b052a051a1b0b210a0b7b0a7b052a051b2a0a120a0b7b052b210b0a7
private theorem box30328_22_gram286_checked : box30328_22_gram286.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram285_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram286_run (by decide +kernel)

private def box30328_22_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram285_right.bind (run row30328Orientation.signs 13 0xb2a7a17272a0a0b5b0527120b210b0a7a0738073637232707230))).map Grid.toRows)
private def box30328_22_gram287_run0 : Option (Grid 12) := box30328_22_gram287_run0Rows.map Grid.ofRows
private theorem box30328_22_gram287_run0_eq : (box30328_22_gram285_right.bind (run row30328Orientation.signs 13 0xb2a7a17272a0a0b5b0527120b210b0a7a0738073637232707230)) = box30328_22_gram287_run0 := by decide +kernel

private theorem box30328_22_gram287_run : box30328_22_gram285_right.bind (run row30328Orientation.signs 13 0xb2a7a17272a0a0b5b0527120b210b0a7a0738073637232707230) = box30328_22_gram287_run0 :=
  box30328_22_gram287_run0_eq

private def box30328_22_gram287_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram287_run0 0 0 5 7 (-134920206541857) false).map Grid.toRows)
private def box30328_22_gram287_left : Option (Grid 12) := box30328_22_gram287_leftRows.map Grid.ofRows
private theorem box30328_22_gram287_left_eq : splitChild? row30328Orientation.signs box30328_22_gram287_run0 0 0 5 7 (-134920206541857) false = box30328_22_gram287_left := by decide +kernel

private def box30328_22_gram287_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_22_gram287_run0 0 0 5 7 (-134920206541857) true).map Grid.toRows)
private def box30328_22_gram287_right : Option (Grid 12) := box30328_22_gram287_rightRows.map Grid.ofRows
private theorem box30328_22_gram287_right_eq : splitChild? row30328Orientation.signs box30328_22_gram287_run0 0 0 5 7 (-134920206541857) true = box30328_22_gram287_right := by decide +kernel

private def box30328_22_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram287_left.bind (run row30328Orientation.signs 32 0x763063b8607386536572607272a0b3706370b310531063b853b7b0a7a2b5b1a58675b275657231726072b052a051a1b071b0b3a0b2a072a032a0a370a0b7a2b572b5b1a571a5b052a051a1b0b2a0b3a7b0a7a0b5ba75b052))).map Grid.toRows)
private def box30328_22_gram288_run0 : Option (Grid 12) := box30328_22_gram288_run0Rows.map Grid.ofRows
private theorem box30328_22_gram288_run0_eq : (box30328_22_gram287_left.bind (run row30328Orientation.signs 32 0x763063b8607386536572607272a0b3706370b310531063b853b7b0a7a2b5b1a58675b275657231726072b052a051a1b071b0b3a0b2a072a032a0a370a0b7a2b572b5b1a571a5b052a051a1b0b2a0b3a7b0a7a0b5ba75b052)) = box30328_22_gram288_run0 := by decide +kernel

private def box30328_22_gram288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram288_run0.bind (run row30328Orientation.signs 12 0x763063b8607386536572607272a0b3706370b310531063b8))).map Grid.toRows)
private def box30328_22_gram288_run32 : Option (Grid 12) := box30328_22_gram288_run32Rows.map Grid.ofRows
private theorem box30328_22_gram288_run32_eq : (box30328_22_gram288_run0.bind (run row30328Orientation.signs 12 0x763063b8607386536572607272a0b3706370b310531063b8)) = box30328_22_gram288_run32 := by decide +kernel

private theorem box30328_22_gram288_run : box30328_22_gram287_left.bind (run row30328Orientation.signs 44 0x763063b8607386536572607272a0b3706370b310531063b853b7b0a7a2b5b1a58675b275657231726072b052a051a1b071b0b3a0b2a072a032a0a370a0b7a2b572b5b1a571a5b052a051a1b0b2a0b3a7b0a7a0b5ba75b052) = box30328_22_gram288_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x763063b8607386536572607272a0b3706370b310531063b853b7b0a7a2b5b1a58675b275657231726072b052a051a1b071b0b3a0b2a072a032a0a370a0b7a2b572b5b1a571a5b052a051a1b0b2a0b3a7b0a7a0b5ba75b052 box30328_22_gram288_run0_eq (box30328_22_gram288_run32_eq)

def box30328_22_gram288 : Tree 12 := .close 44 0x763063b8607386536572607272a0b3706370b310531063b853b7b0a7a2b5b1a58675b275657231726072b052a051a1b071b0b3a0b2a072a032a0a370a0b7a2b572b5b1a571a5b052a051a1b0b2a0b3a7b0a7a0b5ba75b052
private theorem box30328_22_gram288_checked : box30328_22_gram288.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram287_left = true :=
  Tree.checkToFrom_close_eq box30328_22_gram288_run (by decide +kernel)

private def box30328_22_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram287_right.bind (run row30328Orientation.signs 32 0x652060b8658780b686758765b0738073607363a260a2b05287326532a6b032a0b370a370825087308230b3105310721063b853b7a0b7b0a782b6a2b572b5b1a571a58675b275a1758765807365723172b05280526052a051a1b0b3a0b2a082a072a0a370327082307120a8b765b7a0b7b3a7b0a782b6a2b572b571a5ba75867587656572b052))).map Grid.toRows)
private def box30328_22_gram289_run0 : Option (Grid 12) := box30328_22_gram289_run0Rows.map Grid.ofRows
private theorem box30328_22_gram289_run0_eq : (box30328_22_gram287_right.bind (run row30328Orientation.signs 32 0x652060b8658780b686758765b0738073607363a260a2b05287326532a6b032a0b370a370825087308230b3105310721063b853b7a0b7b0a782b6a2b572b5b1a571a58675b275a1758765807365723172b05280526052a051a1b0b3a0b2a082a072a0a370327082307120a8b765b7a0b7b3a7b0a782b6a2b572b571a5ba75867587656572b052)) = box30328_22_gram289_run0 := by decide +kernel

private def box30328_22_gram289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram289_run0.bind (run row30328Orientation.signs 32 0x652060b8658780b686758765b0738073607363a260a2b05287326532a6b032a0b370a370825087308230b3105310721063b853b7a0b7b0a782b6a2b572b5b1a571a58675b275))).map Grid.toRows)
private def box30328_22_gram289_run32 : Option (Grid 12) := box30328_22_gram289_run32Rows.map Grid.ofRows
private theorem box30328_22_gram289_run32_eq : (box30328_22_gram289_run0.bind (run row30328Orientation.signs 32 0x652060b8658780b686758765b0738073607363a260a2b05287326532a6b032a0b370a370825087308230b3105310721063b853b7a0b7b0a782b6a2b572b5b1a571a58675b275)) = box30328_22_gram289_run32 := by decide +kernel

private def box30328_22_gram289_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_22_gram289_run32.bind (run row30328Orientation.signs 3 0x652060b86587))).map Grid.toRows)
private def box30328_22_gram289_run64 : Option (Grid 12) := box30328_22_gram289_run64Rows.map Grid.ofRows
private theorem box30328_22_gram289_run64_eq : (box30328_22_gram289_run32.bind (run row30328Orientation.signs 3 0x652060b86587)) = box30328_22_gram289_run64 := by decide +kernel

private theorem box30328_22_gram289_run : box30328_22_gram287_right.bind (run row30328Orientation.signs 67 0x652060b8658780b686758765b0738073607363a260a2b05287326532a6b032a0b370a370825087308230b3105310721063b853b7a0b7b0a782b6a2b572b5b1a571a58675b275a1758765807365723172b05280526052a051a1b0b3a0b2a082a072a0a370327082307120a8b765b7a0b7b3a7b0a782b6a2b572b571a5ba75867587656572b052) = box30328_22_gram289_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0x652060b8658780b686758765b0738073607363a260a2b05287326532a6b032a0b370a370825087308230b3105310721063b853b7a0b7b0a782b6a2b572b5b1a571a58675b275a1758765807365723172b05280526052a051a1b0b3a0b2a082a072a0a370327082307120a8b765b7a0b7b3a7b0a782b6a2b572b571a5ba75867587656572b052 box30328_22_gram289_run0_eq (run_from_eq row30328Orientation.signs 32 3 0x652060b8658780b686758765b0738073607363a260a2b05287326532a6b032a0b370a370825087308230b3105310721063b853b7a0b7b0a782b6a2b572b5b1a571a58675b275 box30328_22_gram289_run32_eq (box30328_22_gram289_run64_eq))

def box30328_22_gram289 : Tree 12 := .close 67 0x652060b8658780b686758765b0738073607363a260a2b05287326532a6b032a0b370a370825087308230b3105310721063b853b7a0b7b0a782b6a2b572b5b1a571a58675b275a1758765807365723172b05280526052a051a1b0b3a0b2a082a072a0a370327082307120a8b765b7a0b7b3a7b0a782b6a2b572b571a5ba75867587656572b052
private theorem box30328_22_gram289_checked : box30328_22_gram289.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram287_right = true :=
  Tree.checkToFrom_close_eq box30328_22_gram289_run (by decide +kernel)

def box30328_22_gram287 : Tree 12 := .split 13 0xb2a7a17272a0a0b5b0527120b210b0a7a0738073637232707230 5 7 (-134920206541857) box30328_22_gram288 box30328_22_gram289
private theorem box30328_22_gram287_checked : box30328_22_gram287.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram285_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram287_run box30328_22_gram287_left_eq box30328_22_gram287_right_eq box30328_22_gram288_checked box30328_22_gram289_checked

def box30328_22_gram285 : Tree 12 := .split 7 0xb05272a0b2a6a0b5a67272a02150 0 7 (105357406632722) box30328_22_gram286 box30328_22_gram287
private theorem box30328_22_gram285_checked : box30328_22_gram285.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram281_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram285_run box30328_22_gram285_left_eq box30328_22_gram285_right_eq box30328_22_gram286_checked box30328_22_gram287_checked

def box30328_22_gram281 : Tree 12 := .split 4 0x65a7b3a787b5ba75 0 5 (150992513048507) box30328_22_gram282 box30328_22_gram285
private theorem box30328_22_gram281_checked : box30328_22_gram281.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram273_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram281_run box30328_22_gram281_left_eq box30328_22_gram281_right_eq box30328_22_gram282_checked box30328_22_gram285_checked

def box30328_22_gram273 : Tree 12 := .split 0 0x0 5 7 (-145365376474197) box30328_22_gram274 box30328_22_gram281
theorem box30328_22_gram273_checked : box30328_22_gram273.checkToFrom row30328Orientation.signs (fun _ => false) box30328_22_gram265_right = true :=
  Tree.checkToFrom_split_eq box30328_22_gram273_run box30328_22_gram273_left_eq box30328_22_gram273_right_eq box30328_22_gram274_checked box30328_22_gram281_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
