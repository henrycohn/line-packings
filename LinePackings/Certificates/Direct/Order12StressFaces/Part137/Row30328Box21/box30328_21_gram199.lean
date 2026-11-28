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
private def box30328_21_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram198_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_21_gram199_run0 : Option (Grid 12) := box30328_21_gram199_run0Rows.map Grid.ofRows
private theorem box30328_21_gram199_run0_eq : (box30328_21_gram198_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_21_gram199_run0 := by decide +kernel

private theorem box30328_21_gram199_run : box30328_21_gram198_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_21_gram199_run0 :=
  box30328_21_gram199_run0_eq

private def box30328_21_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram199_run0 0 0 5 7 (-186837611313986) false).map Grid.toRows)
private def box30328_21_gram199_left : Option (Grid 12) := box30328_21_gram199_leftRows.map Grid.ofRows
private theorem box30328_21_gram199_left_eq : splitChild? row30328Orientation.signs box30328_21_gram199_run0 0 0 5 7 (-186837611313986) false = box30328_21_gram199_left := by decide +kernel

private def box30328_21_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram199_run0 0 0 5 7 (-186837611313986) true).map Grid.toRows)
private def box30328_21_gram199_right : Option (Grid 12) := box30328_21_gram199_rightRows.map Grid.ofRows
private theorem box30328_21_gram199_right_eq : splitChild? row30328Orientation.signs box30328_21_gram199_run0 0 0 5 7 (-186837611313986) true = box30328_21_gram199_right := by decide +kernel

private def box30328_21_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram199_left.bind (run row30328Orientation.signs 7 0xa0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_21_gram200_run0 : Option (Grid 12) := box30328_21_gram200_run0Rows.map Grid.ofRows
private theorem box30328_21_gram200_run0_eq : (box30328_21_gram199_left.bind (run row30328Orientation.signs 7 0xa0b5b0a5b052a051a1b5b2a5ba75)) = box30328_21_gram200_run0 := by decide +kernel

private theorem box30328_21_gram200_run : box30328_21_gram199_left.bind (run row30328Orientation.signs 7 0xa0b5b0a5b052a051a1b5b2a5ba75) = box30328_21_gram200_run0 :=
  box30328_21_gram200_run0_eq

private def box30328_21_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram200_run0 0 0 0 7 (104969822908416) false).map Grid.toRows)
private def box30328_21_gram200_left : Option (Grid 12) := box30328_21_gram200_leftRows.map Grid.ofRows
private theorem box30328_21_gram200_left_eq : splitChild? row30328Orientation.signs box30328_21_gram200_run0 0 0 0 7 (104969822908416) false = box30328_21_gram200_left := by decide +kernel

private def box30328_21_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram200_run0 0 0 0 7 (104969822908416) true).map Grid.toRows)
private def box30328_21_gram200_right : Option (Grid 12) := box30328_21_gram200_rightRows.map Grid.ofRows
private theorem box30328_21_gram200_right_eq : splitChild? row30328Orientation.signs box30328_21_gram200_run0 0 0 0 7 (104969822908416) true = box30328_21_gram200_right := by decide +kernel

private def box30328_21_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram200_left.bind (run row30328Orientation.signs 32 0x43b8b073b370b073b3a0b073a372a0723270b3a072a0a07272a0b052a051a1b0b2a071a5b073a072b052a051a1b0b3a0b2a072a0b073a372a072b3a072a0a3703270a07272a0))).map Grid.toRows)
private def box30328_21_gram201_run0 : Option (Grid 12) := box30328_21_gram201_run0Rows.map Grid.ofRows
private theorem box30328_21_gram201_run0_eq : (box30328_21_gram200_left.bind (run row30328Orientation.signs 32 0x43b8b073b370b073b3a0b073a372a0723270b3a072a0a07272a0b052a051a1b0b2a071a5b073a072b052a051a1b0b3a0b2a072a0b073a372a072b3a072a0a3703270a07272a0)) = box30328_21_gram201_run0 := by decide +kernel

private def box30328_21_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram201_run0.bind (run row30328Orientation.signs 3 0x43b8b073b370))).map Grid.toRows)
private def box30328_21_gram201_run32 : Option (Grid 12) := box30328_21_gram201_run32Rows.map Grid.ofRows
private theorem box30328_21_gram201_run32_eq : (box30328_21_gram201_run0.bind (run row30328Orientation.signs 3 0x43b8b073b370)) = box30328_21_gram201_run32 := by decide +kernel

private theorem box30328_21_gram201_run : box30328_21_gram200_left.bind (run row30328Orientation.signs 35 0x43b8b073b370b073b3a0b073a372a0723270b3a072a0a07272a0b052a051a1b0b2a071a5b073a072b052a051a1b0b3a0b2a072a0b073a372a072b3a072a0a3703270a07272a0) = box30328_21_gram201_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x43b8b073b370b073b3a0b073a372a0723270b3a072a0a07272a0b052a051a1b0b2a071a5b073a072b052a051a1b0b3a0b2a072a0b073a372a072b3a072a0a3703270a07272a0 box30328_21_gram201_run0_eq (box30328_21_gram201_run32_eq)

private def box30328_21_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram201_run32 0 0 0 5 (127832457398717) false).map Grid.toRows)
private def box30328_21_gram201_left : Option (Grid 12) := box30328_21_gram201_leftRows.map Grid.ofRows
private theorem box30328_21_gram201_left_eq : splitChild? row30328Orientation.signs box30328_21_gram201_run32 0 0 0 5 (127832457398717) false = box30328_21_gram201_left := by decide +kernel

private def box30328_21_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram201_run32 0 0 0 5 (127832457398717) true).map Grid.toRows)
private def box30328_21_gram201_right : Option (Grid 12) := box30328_21_gram201_rightRows.map Grid.ofRows
private theorem box30328_21_gram201_right_eq : splitChild? row30328Orientation.signs box30328_21_gram201_run32 0 0 0 5 (127832457398717) true = box30328_21_gram201_right := by decide +kernel

private def box30328_21_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram201_left.bind (run row30328Orientation.signs 7 0x71b0b3703120b052a051b2502150))).map Grid.toRows)
private def box30328_21_gram202_run0 : Option (Grid 12) := box30328_21_gram202_run0Rows.map Grid.ofRows
private theorem box30328_21_gram202_run0_eq : (box30328_21_gram201_left.bind (run row30328Orientation.signs 7 0x71b0b3703120b052a051b2502150)) = box30328_21_gram202_run0 := by decide +kernel

private theorem box30328_21_gram202_run : box30328_21_gram201_left.bind (run row30328Orientation.signs 7 0x71b0b3703120b052a051b2502150) = box30328_21_gram202_run0 :=
  box30328_21_gram202_run0_eq

private def box30328_21_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram202_run0 0 0 5 7 (-197344644714380) false).map Grid.toRows)
private def box30328_21_gram202_left : Option (Grid 12) := box30328_21_gram202_leftRows.map Grid.ofRows
private theorem box30328_21_gram202_left_eq : splitChild? row30328Orientation.signs box30328_21_gram202_run0 0 0 5 7 (-197344644714380) false = box30328_21_gram202_left := by decide +kernel

private def box30328_21_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram202_run0 0 0 5 7 (-197344644714380) true).map Grid.toRows)
private def box30328_21_gram202_right : Option (Grid 12) := box30328_21_gram202_rightRows.map Grid.ofRows
private theorem box30328_21_gram202_right_eq : splitChild? row30328Orientation.signs box30328_21_gram202_run0 0 0 5 7 (-197344644714380) true = box30328_21_gram202_right := by decide +kernel

private def box30328_21_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram202_left.bind (run row30328Orientation.signs 32 0x643131806370815061506520612064a9658780736073a653a48253824382a37280526052a83287328532a4324271652063b865878276876565837483607372638653a25387327632653263b882768672873282b6865386a063b8a8538253a372637242314210321086baa853a3724031a6b065b032a03170823031b771a58073875365a2a6726572a3726072a6b0a1b0321053b731b7a8b572b5a0b571a5ba75607272507150))).map Grid.toRows)
private def box30328_21_gram203_run0 : Option (Grid 12) := box30328_21_gram203_run0Rows.map Grid.ofRows
private theorem box30328_21_gram203_run0_eq : (box30328_21_gram202_left.bind (run row30328Orientation.signs 32 0x643131806370815061506520612064a9658780736073a653a48253824382a37280526052a83287328532a4324271652063b865878276876565837483607372638653a25387327632653263b882768672873282b6865386a063b8a8538253a372637242314210321086baa853a3724031a6b065b032a03170823031b771a58073875365a2a6726572a3726072a6b0a1b0321053b731b7a8b572b5a0b571a5ba75607272507150)) = box30328_21_gram203_run0 := by decide +kernel

private def box30328_21_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram203_run0.bind (run row30328Orientation.signs 32 0x643131806370815061506520612064a9658780736073a653a48253824382a37280526052a83287328532a4324271652063b865878276876565837483607372638653a25387327632653263b882768672873282b6865386a063b8a8538253a372637242314210))).map Grid.toRows)
private def box30328_21_gram203_run32 : Option (Grid 12) := box30328_21_gram203_run32Rows.map Grid.ofRows
private theorem box30328_21_gram203_run32_eq : (box30328_21_gram203_run0.bind (run row30328Orientation.signs 32 0x643131806370815061506520612064a9658780736073a653a48253824382a37280526052a83287328532a4324271652063b865878276876565837483607372638653a25387327632653263b882768672873282b6865386a063b8a8538253a372637242314210)) = box30328_21_gram203_run32 := by decide +kernel

private def box30328_21_gram203_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram203_run32.bind (run row30328Orientation.signs 19 0x643131806370815061506520612064a9658780736073a653a48253824382a37280526052a832))).map Grid.toRows)
private def box30328_21_gram203_run64 : Option (Grid 12) := box30328_21_gram203_run64Rows.map Grid.ofRows
private theorem box30328_21_gram203_run64_eq : (box30328_21_gram203_run32.bind (run row30328Orientation.signs 19 0x643131806370815061506520612064a9658780736073a653a48253824382a37280526052a832)) = box30328_21_gram203_run64 := by decide +kernel

private theorem box30328_21_gram203_run : box30328_21_gram202_left.bind (run row30328Orientation.signs 83 0x643131806370815061506520612064a9658780736073a653a48253824382a37280526052a83287328532a4324271652063b865878276876565837483607372638653a25387327632653263b882768672873282b6865386a063b8a8538253a372637242314210321086baa853a3724031a6b065b032a03170823031b771a58073875365a2a6726572a3726072a6b0a1b0321053b731b7a8b572b5a0b571a5ba75607272507150) = box30328_21_gram203_run64 :=
  run_from_eq row30328Orientation.signs 32 51 0x643131806370815061506520612064a9658780736073a653a48253824382a37280526052a83287328532a4324271652063b865878276876565837483607372638653a25387327632653263b882768672873282b6865386a063b8a8538253a372637242314210321086baa853a3724031a6b065b032a03170823031b771a58073875365a2a6726572a3726072a6b0a1b0321053b731b7a8b572b5a0b571a5ba75607272507150 box30328_21_gram203_run0_eq (run_from_eq row30328Orientation.signs 32 19 0x643131806370815061506520612064a9658780736073a653a48253824382a37280526052a83287328532a4324271652063b865878276876565837483607372638653a25387327632653263b882768672873282b6865386a063b8a8538253a372637242314210 box30328_21_gram203_run32_eq (box30328_21_gram203_run64_eq))

def box30328_21_gram203 : Tree 12 := .close 83 0x643131806370815061506520612064a9658780736073a653a48253824382a37280526052a83287328532a4324271652063b865878276876565837483607372638653a25387327632653263b882768672873282b6865386a063b8a8538253a372637242314210321086baa853a3724031a6b065b032a03170823031b771a58073875365a2a6726572a3726072a6b0a1b0321053b731b7a8b572b5a0b571a5ba75607272507150
private theorem box30328_21_gram203_checked : box30328_21_gram203.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram202_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram203_run (by decide +kernel)

private def box30328_21_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram202_right.bind (run row30328Orientation.signs 32 0x852080b6827660528732763263b860b882b680b66583807386536372876265b072a063b882b6a253825365a2a6b086a08230532032108073a8538753a672a07260723170a3b753b731b7a8b572b571a5ba75))).map Grid.toRows)
private def box30328_21_gram204_run0 : Option (Grid 12) := box30328_21_gram204_run0Rows.map Grid.ofRows
private theorem box30328_21_gram204_run0_eq : (box30328_21_gram202_right.bind (run row30328Orientation.signs 32 0x852080b6827660528732763263b860b882b680b66583807386536372876265b072a063b882b6a253825365a2a6b086a08230532032108073a8538753a672a07260723170a3b753b731b7a8b572b571a5ba75)) = box30328_21_gram204_run0 := by decide +kernel

private def box30328_21_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram204_run0.bind (run row30328Orientation.signs 9 0x852080b6827660528732763263b860b882b6))).map Grid.toRows)
private def box30328_21_gram204_run32 : Option (Grid 12) := box30328_21_gram204_run32Rows.map Grid.ofRows
private theorem box30328_21_gram204_run32_eq : (box30328_21_gram204_run0.bind (run row30328Orientation.signs 9 0x852080b6827660528732763263b860b882b6)) = box30328_21_gram204_run32 := by decide +kernel

private theorem box30328_21_gram204_run : box30328_21_gram202_right.bind (run row30328Orientation.signs 41 0x852080b6827660528732763263b860b882b680b66583807386536372876265b072a063b882b6a253825365a2a6b086a08230532032108073a8538753a672a07260723170a3b753b731b7a8b572b571a5ba75) = box30328_21_gram204_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x852080b6827660528732763263b860b882b680b66583807386536372876265b072a063b882b6a253825365a2a6b086a08230532032108073a8538753a672a07260723170a3b753b731b7a8b572b571a5ba75 box30328_21_gram204_run0_eq (box30328_21_gram204_run32_eq)

def box30328_21_gram204 : Tree 12 := .close 41 0x852080b6827660528732763263b860b882b680b66583807386536372876265b072a063b882b6a253825365a2a6b086a08230532032108073a8538753a672a07260723170a3b753b731b7a8b572b571a5ba75
private theorem box30328_21_gram204_checked : box30328_21_gram204.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram202_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram204_run (by decide +kernel)

def box30328_21_gram202 : Tree 12 := .split 7 0x71b0b3703120b052a051b2502150 5 7 (-197344644714380) box30328_21_gram203 box30328_21_gram204
private theorem box30328_21_gram202_checked : box30328_21_gram202.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram201_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram202_run box30328_21_gram202_left_eq box30328_21_gram202_right_eq box30328_21_gram203_checked box30328_21_gram204_checked

private def box30328_21_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram201_right.bind (run row30328Orientation.signs 6 0x71b0b3703120b052a0512150))).map Grid.toRows)
private def box30328_21_gram205_run0 : Option (Grid 12) := box30328_21_gram205_run0Rows.map Grid.ofRows
private theorem box30328_21_gram205_run0_eq : (box30328_21_gram201_right.bind (run row30328Orientation.signs 6 0x71b0b3703120b052a0512150)) = box30328_21_gram205_run0 := by decide +kernel

private theorem box30328_21_gram205_run : box30328_21_gram201_right.bind (run row30328Orientation.signs 6 0x71b0b3703120b052a0512150) = box30328_21_gram205_run0 :=
  box30328_21_gram205_run0_eq

private def box30328_21_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram205_run0 0 0 5 7 (-197344644714380) false).map Grid.toRows)
private def box30328_21_gram205_left : Option (Grid 12) := box30328_21_gram205_leftRows.map Grid.ofRows
private theorem box30328_21_gram205_left_eq : splitChild? row30328Orientation.signs box30328_21_gram205_run0 0 0 5 7 (-197344644714380) false = box30328_21_gram205_left := by decide +kernel

private def box30328_21_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram205_run0 0 0 5 7 (-197344644714380) true).map Grid.toRows)
private def box30328_21_gram205_right : Option (Grid 12) := box30328_21_gram205_rightRows.map Grid.ofRows
private theorem box30328_21_gram205_right_eq : splitChild? row30328Orientation.signs box30328_21_gram205_run0 0 0 5 7 (-197344644714380) true = box30328_21_gram205_right := by decide +kernel

private def box30328_21_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram205_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_21_gram206_run0 : Option (Grid 12) := box30328_21_gram206_run0Rows.map Grid.ofRows
private theorem box30328_21_gram206_run0_eq : (box30328_21_gram205_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_21_gram206_run0 := by decide +kernel

private theorem box30328_21_gram206_run : box30328_21_gram205_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_21_gram206_run0 :=
  box30328_21_gram206_run0_eq

def box30328_21_gram206 : Tree 12 := .close 1 0x7150
private theorem box30328_21_gram206_checked : box30328_21_gram206.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram205_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram206_run (by decide +kernel)

private def box30328_21_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram205_right.bind (run row30328Orientation.signs 32 0x60b880b7b087b086708676858765658370838073607386535382805260528732853263707630652063b865878276876560738653538260528732653263b882b665838653637265b065a072a063b8a2538253a372a6b086a08230321053b78073a8538753a6726572a372607272a032a0b3703170a3b753b731b7a8b572b5a0b571a5b0a5ba75))).map Grid.toRows)
private def box30328_21_gram207_run0 : Option (Grid 12) := box30328_21_gram207_run0Rows.map Grid.ofRows
private theorem box30328_21_gram207_run0_eq : (box30328_21_gram205_right.bind (run row30328Orientation.signs 32 0x60b880b7b087b086708676858765658370838073607386535382805260528732853263707630652063b865878276876560738653538260528732653263b882b665838653637265b065a072a063b8a2538253a372a6b086a08230321053b78073a8538753a6726572a372607272a032a0b3703170a3b753b731b7a8b572b5a0b571a5b0a5ba75)) = box30328_21_gram207_run0 := by decide +kernel

private def box30328_21_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram207_run0.bind (run row30328Orientation.signs 32 0x60b880b7b087b086708676858765658370838073607386535382805260528732853263707630652063b865878276876560738653538260528732653263b882b6658386536372))).map Grid.toRows)
private def box30328_21_gram207_run32 : Option (Grid 12) := box30328_21_gram207_run32Rows.map Grid.ofRows
private theorem box30328_21_gram207_run32_eq : (box30328_21_gram207_run0.bind (run row30328Orientation.signs 32 0x60b880b7b087b086708676858765658370838073607386535382805260528732853263707630652063b865878276876560738653538260528732653263b882b6658386536372)) = box30328_21_gram207_run32 := by decide +kernel

private def box30328_21_gram207_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram207_run32.bind (run row30328Orientation.signs 3 0x60b880b7b087))).map Grid.toRows)
private def box30328_21_gram207_run64 : Option (Grid 12) := box30328_21_gram207_run64Rows.map Grid.ofRows
private theorem box30328_21_gram207_run64_eq : (box30328_21_gram207_run32.bind (run row30328Orientation.signs 3 0x60b880b7b087)) = box30328_21_gram207_run64 := by decide +kernel

private theorem box30328_21_gram207_run : box30328_21_gram205_right.bind (run row30328Orientation.signs 67 0x60b880b7b087b086708676858765658370838073607386535382805260528732853263707630652063b865878276876560738653538260528732653263b882b665838653637265b065a072a063b8a2538253a372a6b086a08230321053b78073a8538753a6726572a372607272a032a0b3703170a3b753b731b7a8b572b5a0b571a5b0a5ba75) = box30328_21_gram207_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0x60b880b7b087b086708676858765658370838073607386535382805260528732853263707630652063b865878276876560738653538260528732653263b882b665838653637265b065a072a063b8a2538253a372a6b086a08230321053b78073a8538753a6726572a372607272a032a0b3703170a3b753b731b7a8b572b5a0b571a5b0a5ba75 box30328_21_gram207_run0_eq (run_from_eq row30328Orientation.signs 32 3 0x60b880b7b087b086708676858765658370838073607386535382805260528732853263707630652063b865878276876560738653538260528732653263b882b6658386536372 box30328_21_gram207_run32_eq (box30328_21_gram207_run64_eq))

def box30328_21_gram207 : Tree 12 := .close 67 0x60b880b7b087b086708676858765658370838073607386535382805260528732853263707630652063b865878276876560738653538260528732653263b882b665838653637265b065a072a063b8a2538253a372a6b086a08230321053b78073a8538753a6726572a372607272a032a0b3703170a3b753b731b7a8b572b5a0b571a5b0a5ba75
private theorem box30328_21_gram207_checked : box30328_21_gram207.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram205_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram207_run (by decide +kernel)

def box30328_21_gram205 : Tree 12 := .split 6 0x71b0b3703120b052a0512150 5 7 (-197344644714380) box30328_21_gram206 box30328_21_gram207
private theorem box30328_21_gram205_checked : box30328_21_gram205.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram201_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram205_run box30328_21_gram205_left_eq box30328_21_gram205_right_eq box30328_21_gram206_checked box30328_21_gram207_checked

def box30328_21_gram201 : Tree 12 := .split 35 0x43b8b073b370b073b3a0b073a372a0723270b3a072a0a07272a0b052a051a1b0b2a071a5b073a072b052a051a1b0b3a0b2a072a0b073a372a072b3a072a0a3703270a07272a0 0 5 (127832457398717) box30328_21_gram202 box30328_21_gram205
private theorem box30328_21_gram201_checked : box30328_21_gram201.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram200_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram201_run box30328_21_gram201_left_eq box30328_21_gram201_right_eq box30328_21_gram202_checked box30328_21_gram205_checked

private def box30328_21_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram200_right.bind (run row30328Orientation.signs 12 0xa1b0b073b3a0b2a0b073b3a2a3726372a072327072507230))).map Grid.toRows)
private def box30328_21_gram208_run0 : Option (Grid 12) := box30328_21_gram208_run0Rows.map Grid.ofRows
private theorem box30328_21_gram208_run0_eq : (box30328_21_gram200_right.bind (run row30328Orientation.signs 12 0xa1b0b073b3a0b2a0b073b3a2a3726372a072327072507230)) = box30328_21_gram208_run0 := by decide +kernel

private theorem box30328_21_gram208_run : box30328_21_gram200_right.bind (run row30328Orientation.signs 12 0xa1b0b073b3a0b2a0b073b3a2a3726372a072327072507230) = box30328_21_gram208_run0 :=
  box30328_21_gram208_run0_eq

private def box30328_21_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram208_run0 0 0 0 5 (127832457398717) false).map Grid.toRows)
private def box30328_21_gram208_left : Option (Grid 12) := box30328_21_gram208_leftRows.map Grid.ofRows
private theorem box30328_21_gram208_left_eq : splitChild? row30328Orientation.signs box30328_21_gram208_run0 0 0 0 5 (127832457398717) false = box30328_21_gram208_left := by decide +kernel

private def box30328_21_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram208_run0 0 0 0 5 (127832457398717) true).map Grid.toRows)
private def box30328_21_gram208_right : Option (Grid 12) := box30328_21_gram208_rightRows.map Grid.ofRows
private theorem box30328_21_gram208_right_eq : splitChild? row30328Orientation.signs box30328_21_gram208_run0 0 0 0 5 (127832457398717) true = box30328_21_gram208_right := by decide +kernel

private def box30328_21_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram208_left.bind (run row30328Orientation.signs 16 0xa372a07232a0637072b5a372607232a0b370b250312072b5b052a051b2502150))).map Grid.toRows)
private def box30328_21_gram209_run0 : Option (Grid 12) := box30328_21_gram209_run0Rows.map Grid.ofRows
private theorem box30328_21_gram209_run0_eq : (box30328_21_gram208_left.bind (run row30328Orientation.signs 16 0xa372a07232a0637072b5a372607232a0b370b250312072b5b052a051b2502150)) = box30328_21_gram209_run0 := by decide +kernel

private theorem box30328_21_gram209_run : box30328_21_gram208_left.bind (run row30328Orientation.signs 16 0xa372a07232a0637072b5a372607232a0b370b250312072b5b052a051b2502150) = box30328_21_gram209_run0 :=
  box30328_21_gram209_run0_eq

private def box30328_21_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram209_run0 0 0 5 7 (-197344644714380) false).map Grid.toRows)
private def box30328_21_gram209_left : Option (Grid 12) := box30328_21_gram209_leftRows.map Grid.ofRows
private theorem box30328_21_gram209_left_eq : splitChild? row30328Orientation.signs box30328_21_gram209_run0 0 0 5 7 (-197344644714380) false = box30328_21_gram209_left := by decide +kernel

private def box30328_21_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram209_run0 0 0 5 7 (-197344644714380) true).map Grid.toRows)
private def box30328_21_gram209_right : Option (Grid 12) := box30328_21_gram209_rightRows.map Grid.ofRows
private theorem box30328_21_gram209_right_eq : splitChild? row30328Orientation.signs box30328_21_gram209_run0 0 0 5 7 (-197344644714380) true = box30328_21_gram209_right := by decide +kernel

private def box30328_21_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram209_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_21_gram210_run0 : Option (Grid 12) := box30328_21_gram210_run0Rows.map Grid.ofRows
private theorem box30328_21_gram210_run0_eq : (box30328_21_gram209_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_21_gram210_run0 := by decide +kernel

private theorem box30328_21_gram210_run : box30328_21_gram209_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_21_gram210_run0 :=
  box30328_21_gram210_run0_eq

def box30328_21_gram210 : Tree 12 := .close 1 0x7150
private theorem box30328_21_gram210_checked : box30328_21_gram210.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram209_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram210_run (by decide +kernel)

private def box30328_21_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram209_right.bind (run row30328Orientation.signs 32 0x8753538287627632853263b87286827676b5658372638653825353826372873276326532321063b882b68653825365b06370317086508230321063b871a531a586738073875365a263a26052a6b0a1b053b7ba756572))).map Grid.toRows)
private def box30328_21_gram211_run0 : Option (Grid 12) := box30328_21_gram211_run0Rows.map Grid.ofRows
private theorem box30328_21_gram211_run0_eq : (box30328_21_gram209_right.bind (run row30328Orientation.signs 32 0x8753538287627632853263b87286827676b5658372638653825353826372873276326532321063b882b68653825365b06370317086508230321063b871a531a586738073875365a263a26052a6b0a1b053b7ba756572)) = box30328_21_gram211_run0 := by decide +kernel

private def box30328_21_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram211_run0.bind (run row30328Orientation.signs 11 0x8753538287627632853263b87286827676b565837263))).map Grid.toRows)
private def box30328_21_gram211_run32 : Option (Grid 12) := box30328_21_gram211_run32Rows.map Grid.ofRows
private theorem box30328_21_gram211_run32_eq : (box30328_21_gram211_run0.bind (run row30328Orientation.signs 11 0x8753538287627632853263b87286827676b565837263)) = box30328_21_gram211_run32 := by decide +kernel

private theorem box30328_21_gram211_run : box30328_21_gram209_right.bind (run row30328Orientation.signs 43 0x8753538287627632853263b87286827676b5658372638653825353826372873276326532321063b882b68653825365b06370317086508230321063b871a531a586738073875365a263a26052a6b0a1b053b7ba756572) = box30328_21_gram211_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x8753538287627632853263b87286827676b5658372638653825353826372873276326532321063b882b68653825365b06370317086508230321063b871a531a586738073875365a263a26052a6b0a1b053b7ba756572 box30328_21_gram211_run0_eq (box30328_21_gram211_run32_eq)

def box30328_21_gram211 : Tree 12 := .close 43 0x8753538287627632853263b87286827676b5658372638653825353826372873276326532321063b882b68653825365b06370317086508230321063b871a531a586738073875365a263a26052a6b0a1b053b7ba756572
private theorem box30328_21_gram211_checked : box30328_21_gram211.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram209_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram211_run (by decide +kernel)

def box30328_21_gram209 : Tree 12 := .split 16 0xa372a07232a0637072b5a372607232a0b370b250312072b5b052a051b2502150 5 7 (-197344644714380) box30328_21_gram210 box30328_21_gram211
private theorem box30328_21_gram209_checked : box30328_21_gram209.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram208_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram209_run box30328_21_gram209_left_eq box30328_21_gram209_right_eq box30328_21_gram210_checked box30328_21_gram211_checked

private def box30328_21_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram208_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_21_gram212_run0 : Option (Grid 12) := box30328_21_gram212_run0Rows.map Grid.ofRows
private theorem box30328_21_gram212_run0_eq : (box30328_21_gram208_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_21_gram212_run0 := by decide +kernel

private theorem box30328_21_gram212_run : box30328_21_gram208_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_21_gram212_run0 :=
  box30328_21_gram212_run0_eq

def box30328_21_gram212 : Tree 12 := .close 1 0x7150
private theorem box30328_21_gram212_checked : box30328_21_gram212.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram208_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram212_run (by decide +kernel)

def box30328_21_gram208 : Tree 12 := .split 12 0xa1b0b073b3a0b2a0b073b3a2a3726372a072327072507230 0 5 (127832457398717) box30328_21_gram209 box30328_21_gram212
private theorem box30328_21_gram208_checked : box30328_21_gram208.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram200_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram208_run box30328_21_gram208_left_eq box30328_21_gram208_right_eq box30328_21_gram209_checked box30328_21_gram212_checked

def box30328_21_gram200 : Tree 12 := .split 7 0xa0b5b0a5b052a051a1b5b2a5ba75 0 7 (104969822908416) box30328_21_gram201 box30328_21_gram208
private theorem box30328_21_gram200_checked : box30328_21_gram200.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram199_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram200_run box30328_21_gram200_left_eq box30328_21_gram200_right_eq box30328_21_gram201_checked box30328_21_gram208_checked

private def box30328_21_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram199_right.bind (run row30328Orientation.signs 7 0x72a0a0b5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_21_gram213_run0 : Option (Grid 12) := box30328_21_gram213_run0Rows.map Grid.ofRows
private theorem box30328_21_gram213_run0_eq : (box30328_21_gram199_right.bind (run row30328Orientation.signs 7 0x72a0a0b5b052a051a1b5b2a5ba75)) = box30328_21_gram213_run0 := by decide +kernel

private theorem box30328_21_gram213_run : box30328_21_gram199_right.bind (run row30328Orientation.signs 7 0x72a0a0b5b052a051a1b5b2a5ba75) = box30328_21_gram213_run0 :=
  box30328_21_gram213_run0_eq

private def box30328_21_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram213_run0 0 0 0 7 (104969822908416) false).map Grid.toRows)
private def box30328_21_gram213_left : Option (Grid 12) := box30328_21_gram213_leftRows.map Grid.ofRows
private theorem box30328_21_gram213_left_eq : splitChild? row30328Orientation.signs box30328_21_gram213_run0 0 0 0 7 (104969822908416) false = box30328_21_gram213_left := by decide +kernel

private def box30328_21_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram213_run0 0 0 0 7 (104969822908416) true).map Grid.toRows)
private def box30328_21_gram213_right : Option (Grid 12) := box30328_21_gram213_rightRows.map Grid.ofRows
private theorem box30328_21_gram213_right_eq : splitChild? row30328Orientation.signs box30328_21_gram213_run0 0 0 0 7 (104969822908416) true = box30328_21_gram213_right := by decide +kernel

private def box30328_21_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram213_left.bind (run row30328Orientation.signs 3 0x71a5a0727120))).map Grid.toRows)
private def box30328_21_gram214_run0 : Option (Grid 12) := box30328_21_gram214_run0Rows.map Grid.ofRows
private theorem box30328_21_gram214_run0_eq : (box30328_21_gram213_left.bind (run row30328Orientation.signs 3 0x71a5a0727120)) = box30328_21_gram214_run0 := by decide +kernel

private theorem box30328_21_gram214_run : box30328_21_gram213_left.bind (run row30328Orientation.signs 3 0x71a5a0727120) = box30328_21_gram214_run0 :=
  box30328_21_gram214_run0_eq

private def box30328_21_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram214_run0 0 0 0 5 (127832457398717) false).map Grid.toRows)
private def box30328_21_gram214_left : Option (Grid 12) := box30328_21_gram214_leftRows.map Grid.ofRows
private theorem box30328_21_gram214_left_eq : splitChild? row30328Orientation.signs box30328_21_gram214_run0 0 0 0 5 (127832457398717) false = box30328_21_gram214_left := by decide +kernel

private def box30328_21_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram214_run0 0 0 0 5 (127832457398717) true).map Grid.toRows)
private def box30328_21_gram214_right : Option (Grid 12) := box30328_21_gram214_rightRows.map Grid.ofRows
private theorem box30328_21_gram214_right_eq : splitChild? row30328Orientation.signs box30328_21_gram214_run0 0 0 0 5 (127832457398717) true = box30328_21_gram214_right := by decide +kernel

private def box30328_21_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram214_left.bind (run row30328Orientation.signs 32 0x86535382856263528532653263b882b66583865365b086ba63b88673a853825363a2a8b787b382738753a253a3726372b07165a0b37071305320321053b7a0726072b071b37031707120b31072b53172b052b271b071a051327071207210b0a772b571a5a172b271a05171203120721071a5a17272a02150))).map Grid.toRows)
private def box30328_21_gram215_run0 : Option (Grid 12) := box30328_21_gram215_run0Rows.map Grid.ofRows
private theorem box30328_21_gram215_run0_eq : (box30328_21_gram214_left.bind (run row30328Orientation.signs 32 0x86535382856263528532653263b882b66583865365b086ba63b88673a853825363a2a8b787b382738753a253a3726372b07165a0b37071305320321053b7a0726072b071b37031707120b31072b53172b052b271b071a051327071207210b0a772b571a5a172b271a05171203120721071a5a17272a02150)) = box30328_21_gram215_run0 := by decide +kernel

private def box30328_21_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram215_run0.bind (run row30328Orientation.signs 28 0x86535382856263528532653263b882b66583865365b086ba63b88673a853825363a2a8b787b382738753a253a3726372b07165a0b3707130))).map Grid.toRows)
private def box30328_21_gram215_run32 : Option (Grid 12) := box30328_21_gram215_run32Rows.map Grid.ofRows
private theorem box30328_21_gram215_run32_eq : (box30328_21_gram215_run0.bind (run row30328Orientation.signs 28 0x86535382856263528532653263b882b66583865365b086ba63b88673a853825363a2a8b787b382738753a253a3726372b07165a0b3707130)) = box30328_21_gram215_run32 := by decide +kernel

private theorem box30328_21_gram215_run : box30328_21_gram214_left.bind (run row30328Orientation.signs 60 0x86535382856263528532653263b882b66583865365b086ba63b88673a853825363a2a8b787b382738753a253a3726372b07165a0b37071305320321053b7a0726072b071b37031707120b31072b53172b052b271b071a051327071207210b0a772b571a5a172b271a05171203120721071a5a17272a02150) = box30328_21_gram215_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x86535382856263528532653263b882b66583865365b086ba63b88673a853825363a2a8b787b382738753a253a3726372b07165a0b37071305320321053b7a0726072b071b37031707120b31072b53172b052b271b071a051327071207210b0a772b571a5a172b271a05171203120721071a5a17272a02150 box30328_21_gram215_run0_eq (box30328_21_gram215_run32_eq)

def box30328_21_gram215 : Tree 12 := .close 60 0x86535382856263528532653263b882b66583865365b086ba63b88673a853825363a2a8b787b382738753a253a3726372b07165a0b37071305320321053b7a0726072b071b37031707120b31072b53172b052b271b071a051327071207210b0a772b571a5a172b271a05171203120721071a5a17272a02150
private theorem box30328_21_gram215_checked : box30328_21_gram215.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram214_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram215_run (by decide +kernel)

private def box30328_21_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram214_right.bind (run row30328Orientation.signs 32 0xa253a3725310321071b0b370317031b7a072b071a05171b0b3a072b571a5a372a172a072b052b271b071a0513270721072b571a5a172b27171b072a03120b0a5a072b052b271a05172a02150))).map Grid.toRows)
private def box30328_21_gram216_run0 : Option (Grid 12) := box30328_21_gram216_run0Rows.map Grid.ofRows
private theorem box30328_21_gram216_run0_eq : (box30328_21_gram214_right.bind (run row30328Orientation.signs 32 0xa253a3725310321071b0b370317031b7a072b071a05171b0b3a072b571a5a372a172a072b052b271b071a0513270721072b571a5a172b27171b072a03120b0a5a072b052b271a05172a02150)) = box30328_21_gram216_run0 := by decide +kernel

private def box30328_21_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram216_run0.bind (run row30328Orientation.signs 6 0xa253a3725310321071b0b370))).map Grid.toRows)
private def box30328_21_gram216_run32 : Option (Grid 12) := box30328_21_gram216_run32Rows.map Grid.ofRows
private theorem box30328_21_gram216_run32_eq : (box30328_21_gram216_run0.bind (run row30328Orientation.signs 6 0xa253a3725310321071b0b370)) = box30328_21_gram216_run32 := by decide +kernel

private theorem box30328_21_gram216_run : box30328_21_gram214_right.bind (run row30328Orientation.signs 38 0xa253a3725310321071b0b370317031b7a072b071a05171b0b3a072b571a5a372a172a072b052b271b071a0513270721072b571a5a172b27171b072a03120b0a5a072b052b271a05172a02150) = box30328_21_gram216_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0xa253a3725310321071b0b370317031b7a072b071a05171b0b3a072b571a5a372a172a072b052b271b071a0513270721072b571a5a172b27171b072a03120b0a5a072b052b271a05172a02150 box30328_21_gram216_run0_eq (box30328_21_gram216_run32_eq)

private def box30328_21_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram216_run32 0 0 5 7 (-176330577913592) false).map Grid.toRows)
private def box30328_21_gram216_left : Option (Grid 12) := box30328_21_gram216_leftRows.map Grid.ofRows
private theorem box30328_21_gram216_left_eq : splitChild? row30328Orientation.signs box30328_21_gram216_run32 0 0 5 7 (-176330577913592) false = box30328_21_gram216_left := by decide +kernel

private def box30328_21_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram216_run32 0 0 5 7 (-176330577913592) true).map Grid.toRows)
private def box30328_21_gram216_right : Option (Grid 12) := box30328_21_gram216_rightRows.map Grid.ofRows
private theorem box30328_21_gram216_right_eq : splitChild? row30328Orientation.signs box30328_21_gram216_run32 0 0 5 7 (-176330577913592) true = box30328_21_gram216_right := by decide +kernel

private def box30328_21_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram216_left.bind (run row30328Orientation.signs 32 0x65808520652060b882b680b665838073865363726072876265b086a072a0321063b882b686738073a8538753a2538253a672a3726372a07260726571b0713170a8b753b772b571a582738753617272a0))).map Grid.toRows)
private def box30328_21_gram217_run0 : Option (Grid 12) := box30328_21_gram217_run0Rows.map Grid.ofRows
private theorem box30328_21_gram217_run0_eq : (box30328_21_gram216_left.bind (run row30328Orientation.signs 32 0x65808520652060b882b680b665838073865363726072876265b086a072a0321063b882b686738073a8538753a2538253a672a3726372a07260726571b0713170a8b753b772b571a582738753617272a0)) = box30328_21_gram217_run0 := by decide +kernel

private def box30328_21_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram217_run0.bind (run row30328Orientation.signs 8 0x65808520652060b882b680b665838073))).map Grid.toRows)
private def box30328_21_gram217_run32 : Option (Grid 12) := box30328_21_gram217_run32Rows.map Grid.ofRows
private theorem box30328_21_gram217_run32_eq : (box30328_21_gram217_run0.bind (run row30328Orientation.signs 8 0x65808520652060b882b680b665838073)) = box30328_21_gram217_run32 := by decide +kernel

private theorem box30328_21_gram217_run : box30328_21_gram216_left.bind (run row30328Orientation.signs 40 0x65808520652060b882b680b665838073865363726072876265b086a072a0321063b882b686738073a8538753a2538253a672a3726372a07260726571b0713170a8b753b772b571a582738753617272a0) = box30328_21_gram217_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x65808520652060b882b680b665838073865363726072876265b086a072a0321063b882b686738073a8538753a2538253a672a3726372a07260726571b0713170a8b753b772b571a582738753617272a0 box30328_21_gram217_run0_eq (box30328_21_gram217_run32_eq)

def box30328_21_gram217 : Tree 12 := .close 40 0x65808520652060b882b680b665838073865363726072876265b086a072a0321063b882b686738073a8538753a2538253a672a3726372a07260726571b0713170a8b753b772b571a582738753617272a0
private theorem box30328_21_gram217_checked : box30328_21_gram217.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram216_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram217_run (by decide +kernel)

private def box30328_21_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram216_right.bind (run row30328Orientation.signs 30 0x76b57683658363728762873265b086a0321063b882b686738073a85387538253a67263726072b0713170823071207210a8b753b772b571a580738753))).map Grid.toRows)
private def box30328_21_gram218_run0 : Option (Grid 12) := box30328_21_gram218_run0Rows.map Grid.ofRows
private theorem box30328_21_gram218_run0_eq : (box30328_21_gram216_right.bind (run row30328Orientation.signs 30 0x76b57683658363728762873265b086a0321063b882b686738073a85387538253a67263726072b0713170823071207210a8b753b772b571a580738753)) = box30328_21_gram218_run0 := by decide +kernel

private theorem box30328_21_gram218_run : box30328_21_gram216_right.bind (run row30328Orientation.signs 30 0x76b57683658363728762873265b086a0321063b882b686738073a85387538253a67263726072b0713170823071207210a8b753b772b571a580738753) = box30328_21_gram218_run0 :=
  box30328_21_gram218_run0_eq

def box30328_21_gram218 : Tree 12 := .close 30 0x76b57683658363728762873265b086a0321063b882b686738073a85387538253a67263726072b0713170823071207210a8b753b772b571a580738753
private theorem box30328_21_gram218_checked : box30328_21_gram218.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram216_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram218_run (by decide +kernel)

def box30328_21_gram216 : Tree 12 := .split 38 0xa253a3725310321071b0b370317031b7a072b071a05171b0b3a072b571a5a372a172a072b052b271b071a0513270721072b571a5a172b27171b072a03120b0a5a072b052b271a05172a02150 5 7 (-176330577913592) box30328_21_gram217 box30328_21_gram218
private theorem box30328_21_gram216_checked : box30328_21_gram216.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram214_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram216_run box30328_21_gram216_left_eq box30328_21_gram216_right_eq box30328_21_gram217_checked box30328_21_gram218_checked

def box30328_21_gram214 : Tree 12 := .split 3 0x71a5a0727120 0 5 (127832457398717) box30328_21_gram215 box30328_21_gram216
private theorem box30328_21_gram214_checked : box30328_21_gram214.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram213_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram214_run box30328_21_gram214_left_eq box30328_21_gram214_right_eq box30328_21_gram215_checked box30328_21_gram216_checked

private def box30328_21_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram213_right.bind (run row30328Orientation.signs 32 0xb073b3a071a5a372a072b052a051a1b0b2a072a032a0b073a072b052a051a1b0b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a0b073a372a051b3a03270a120b073a372a07272a0b3a2a372a07232707230))).map Grid.toRows)
private def box30328_21_gram219_run0 : Option (Grid 12) := box30328_21_gram219_run0Rows.map Grid.ofRows
private theorem box30328_21_gram219_run0_eq : (box30328_21_gram213_right.bind (run row30328Orientation.signs 32 0xb073b3a071a5a372a072b052a051a1b0b2a072a032a0b073a072b052a051a1b0b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a0b073a372a051b3a03270a120b073a372a07272a0b3a2a372a07232707230)) = box30328_21_gram219_run0 := by decide +kernel

private def box30328_21_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram219_run0.bind (run row30328Orientation.signs 11 0xb073b3a071a5a372a072b052a051a1b0b2a072a032a0))).map Grid.toRows)
private def box30328_21_gram219_run32 : Option (Grid 12) := box30328_21_gram219_run32Rows.map Grid.ofRows
private theorem box30328_21_gram219_run32_eq : (box30328_21_gram219_run0.bind (run row30328Orientation.signs 11 0xb073b3a071a5a372a072b052a051a1b0b2a072a032a0)) = box30328_21_gram219_run32 := by decide +kernel

private theorem box30328_21_gram219_run : box30328_21_gram213_right.bind (run row30328Orientation.signs 43 0xb073b3a071a5a372a072b052a051a1b0b2a072a032a0b073a072b052a051a1b0b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a0b073a372a051b3a03270a120b073a372a07272a0b3a2a372a07232707230) = box30328_21_gram219_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0xb073b3a071a5a372a072b052a051a1b0b2a072a032a0b073a072b052a051a1b0b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a0b073a372a051b3a03270a120b073a372a07272a0b3a2a372a07232707230 box30328_21_gram219_run0_eq (box30328_21_gram219_run32_eq)

private def box30328_21_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram219_run32 0 0 0 5 (127832457398717) false).map Grid.toRows)
private def box30328_21_gram219_left : Option (Grid 12) := box30328_21_gram219_leftRows.map Grid.ofRows
private theorem box30328_21_gram219_left_eq : splitChild? row30328Orientation.signs box30328_21_gram219_run32 0 0 0 5 (127832457398717) false = box30328_21_gram219_left := by decide +kernel

private def box30328_21_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram219_run32 0 0 0 5 (127832457398717) true).map Grid.toRows)
private def box30328_21_gram219_right : Option (Grid 12) := box30328_21_gram219_rightRows.map Grid.ofRows
private theorem box30328_21_gram219_right_eq : splitChild? row30328Orientation.signs box30328_21_gram219_run32 0 0 0 5 (127832457398717) true = box30328_21_gram219_right := by decide +kernel

private def box30328_21_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram219_left.bind (run row30328Orientation.signs 32 0x70636352605263b86583865363a2637265b086a072a0a853a25365a2a672a372a072607272a0a8b780738753a25353203210317053b731b7b37071203120b052a0512150))).map Grid.toRows)
private def box30328_21_gram220_run0 : Option (Grid 12) := box30328_21_gram220_run0Rows.map Grid.ofRows
private theorem box30328_21_gram220_run0_eq : (box30328_21_gram219_left.bind (run row30328Orientation.signs 32 0x70636352605263b86583865363a2637265b086a072a0a853a25365a2a672a372a072607272a0a8b780738753a25353203210317053b731b7b37071203120b052a0512150)) = box30328_21_gram220_run0 := by decide +kernel

private def box30328_21_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram220_run0.bind (run row30328Orientation.signs 2 0x70636352))).map Grid.toRows)
private def box30328_21_gram220_run32 : Option (Grid 12) := box30328_21_gram220_run32Rows.map Grid.ofRows
private theorem box30328_21_gram220_run32_eq : (box30328_21_gram220_run0.bind (run row30328Orientation.signs 2 0x70636352)) = box30328_21_gram220_run32 := by decide +kernel

private theorem box30328_21_gram220_run : box30328_21_gram219_left.bind (run row30328Orientation.signs 34 0x70636352605263b86583865363a2637265b086a072a0a853a25365a2a672a372a072607272a0a8b780738753a25353203210317053b731b7b37071203120b052a0512150) = box30328_21_gram220_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x70636352605263b86583865363a2637265b086a072a0a853a25365a2a672a372a072607272a0a8b780738753a25353203210317053b731b7b37071203120b052a0512150 box30328_21_gram220_run0_eq (box30328_21_gram220_run32_eq)

def box30328_21_gram220 : Tree 12 := .close 34 0x70636352605263b86583865363a2637265b086a072a0a853a25365a2a672a372a072607272a0a8b780738753a25353203210317053b731b7b37071203120b052a0512150
private theorem box30328_21_gram220_checked : box30328_21_gram220.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram219_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram220_run (by decide +kernel)

private def box30328_21_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram219_right.bind (run row30328Orientation.signs 13 0x72a053b7a07271b072a032a0b3703120b052a051a1b0b2502150))).map Grid.toRows)
private def box30328_21_gram221_run0 : Option (Grid 12) := box30328_21_gram221_run0Rows.map Grid.ofRows
private theorem box30328_21_gram221_run0_eq : (box30328_21_gram219_right.bind (run row30328Orientation.signs 13 0x72a053b7a07271b072a032a0b3703120b052a051a1b0b2502150)) = box30328_21_gram221_run0 := by decide +kernel

private theorem box30328_21_gram221_run : box30328_21_gram219_right.bind (run row30328Orientation.signs 13 0x72a053b7a07271b072a032a0b3703120b052a051a1b0b2502150) = box30328_21_gram221_run0 :=
  box30328_21_gram221_run0_eq

private def box30328_21_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram221_run0 0 0 5 7 (-176330577913592) false).map Grid.toRows)
private def box30328_21_gram221_left : Option (Grid 12) := box30328_21_gram221_leftRows.map Grid.ofRows
private theorem box30328_21_gram221_left_eq : splitChild? row30328Orientation.signs box30328_21_gram221_run0 0 0 5 7 (-176330577913592) false = box30328_21_gram221_left := by decide +kernel

private def box30328_21_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram221_run0 0 0 5 7 (-176330577913592) true).map Grid.toRows)
private def box30328_21_gram221_right : Option (Grid 12) := box30328_21_gram221_rightRows.map Grid.ofRows
private theorem box30328_21_gram221_right_eq : splitChild? row30328Orientation.signs box30328_21_gram221_run0 0 0 5 7 (-176330577913592) true = box30328_21_gram221_right := by decide +kernel

private def box30328_21_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram221_left.bind (run row30328Orientation.signs 32 0x8753538287627632853263b8728682768765726386538253538263728732653265a0321063b882b6a6b086a031708073a85387538253a672a3723172605272a032a08230a3b753b7a8b5a0b571a5ba75807387536572))).map Grid.toRows)
private def box30328_21_gram222_run0 : Option (Grid 12) := box30328_21_gram222_run0Rows.map Grid.ofRows
private theorem box30328_21_gram222_run0_eq : (box30328_21_gram221_left.bind (run row30328Orientation.signs 32 0x8753538287627632853263b8728682768765726386538253538263728732653265a0321063b882b6a6b086a031708073a85387538253a672a3723172605272a032a08230a3b753b7a8b5a0b571a5ba75807387536572)) = box30328_21_gram222_run0 := by decide +kernel

private def box30328_21_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram222_run0.bind (run row30328Orientation.signs 11 0x8753538287627632853263b872868276876572638653))).map Grid.toRows)
private def box30328_21_gram222_run32 : Option (Grid 12) := box30328_21_gram222_run32Rows.map Grid.ofRows
private theorem box30328_21_gram222_run32_eq : (box30328_21_gram222_run0.bind (run row30328Orientation.signs 11 0x8753538287627632853263b872868276876572638653)) = box30328_21_gram222_run32 := by decide +kernel

private theorem box30328_21_gram222_run : box30328_21_gram221_left.bind (run row30328Orientation.signs 43 0x8753538287627632853263b8728682768765726386538253538263728732653265a0321063b882b6a6b086a031708073a85387538253a672a3723172605272a032a08230a3b753b7a8b5a0b571a5ba75807387536572) = box30328_21_gram222_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x8753538287627632853263b8728682768765726386538253538263728732653265a0321063b882b6a6b086a031708073a85387538253a672a3723172605272a032a08230a3b753b7a8b5a0b571a5ba75807387536572 box30328_21_gram222_run0_eq (box30328_21_gram222_run32_eq)

def box30328_21_gram222 : Tree 12 := .close 43 0x8753538287627632853263b8728682768765726386538253538263728732653265a0321063b882b6a6b086a031708073a85387538253a672a3723172605272a032a08230a3b753b7a8b5a0b571a5ba75807387536572
private theorem box30328_21_gram222_checked : box30328_21_gram222.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram221_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram222_run (by decide +kernel)

private def box30328_21_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram221_right.bind (run row30328Orientation.signs 30 0x80656583807387626052653263b882b665838253637286a08230531032108073a8538753a672657260723170a3b753b731b7a8b572b5a0b571a5ba75))).map Grid.toRows)
private def box30328_21_gram223_run0 : Option (Grid 12) := box30328_21_gram223_run0Rows.map Grid.ofRows
private theorem box30328_21_gram223_run0_eq : (box30328_21_gram221_right.bind (run row30328Orientation.signs 30 0x80656583807387626052653263b882b665838253637286a08230531032108073a8538753a672657260723170a3b753b731b7a8b572b5a0b571a5ba75)) = box30328_21_gram223_run0 := by decide +kernel

private theorem box30328_21_gram223_run : box30328_21_gram221_right.bind (run row30328Orientation.signs 30 0x80656583807387626052653263b882b665838253637286a08230531032108073a8538753a672657260723170a3b753b731b7a8b572b5a0b571a5ba75) = box30328_21_gram223_run0 :=
  box30328_21_gram223_run0_eq

def box30328_21_gram223 : Tree 12 := .close 30 0x80656583807387626052653263b882b665838253637286a08230531032108073a8538753a672657260723170a3b753b731b7a8b572b5a0b571a5ba75
private theorem box30328_21_gram223_checked : box30328_21_gram223.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram221_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram223_run (by decide +kernel)

def box30328_21_gram221 : Tree 12 := .split 13 0x72a053b7a07271b072a032a0b3703120b052a051a1b0b2502150 5 7 (-176330577913592) box30328_21_gram222 box30328_21_gram223
private theorem box30328_21_gram221_checked : box30328_21_gram221.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram219_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram221_run box30328_21_gram221_left_eq box30328_21_gram221_right_eq box30328_21_gram222_checked box30328_21_gram223_checked

def box30328_21_gram219 : Tree 12 := .split 43 0xb073b3a071a5a372a072b052a051a1b0b2a072a032a0b073a072b052a051a1b0b3a0b2a072a0b073a372a072b052a051a1b0b3a0b2a072a0b073a372a051b3a03270a120b073a372a07272a0b3a2a372a07232707230 0 5 (127832457398717) box30328_21_gram220 box30328_21_gram221
private theorem box30328_21_gram219_checked : box30328_21_gram219.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram213_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram219_run box30328_21_gram219_left_eq box30328_21_gram219_right_eq box30328_21_gram220_checked box30328_21_gram221_checked

def box30328_21_gram213 : Tree 12 := .split 7 0x72a0a0b5b052a051a1b5b2a5ba75 0 7 (104969822908416) box30328_21_gram214 box30328_21_gram219
private theorem box30328_21_gram213_checked : box30328_21_gram213.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram199_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram213_run box30328_21_gram213_left_eq box30328_21_gram213_right_eq box30328_21_gram214_checked box30328_21_gram219_checked

def box30328_21_gram199 : Tree 12 := .split 1 0x2150 5 7 (-186837611313986) box30328_21_gram200 box30328_21_gram213
theorem box30328_21_gram199_checked : box30328_21_gram199.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram198_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram199_run box30328_21_gram199_left_eq box30328_21_gram199_right_eq box30328_21_gram200_checked box30328_21_gram213_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
