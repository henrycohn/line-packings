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
private def box30328_31_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram403_right.bind (run row30328Orientation.signs 27 0x637272a032a0a370a051a1b0a0b5b0a5b052a051a1b0b2a0a051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b052b210b0a5b052a0512150))).map Grid.toRows)
private def box30328_31_gram419_run0 : Option (Grid 12) := box30328_31_gram419_run0Rows.map Grid.ofRows
private theorem box30328_31_gram419_run0_eq : (box30328_31_gram403_right.bind (run row30328Orientation.signs 27 0x637272a032a0a370a051a1b0a0b5b0a5b052a051a1b0b2a0a051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b052b210b0a5b052a0512150)) = box30328_31_gram419_run0 := by decide +kernel

private theorem box30328_31_gram419_run : box30328_31_gram403_right.bind (run row30328Orientation.signs 27 0x637272a032a0a370a051a1b0a0b5b0a5b052a051a1b0b2a0a051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b052b210b0a5b052a0512150) = box30328_31_gram419_run0 :=
  box30328_31_gram419_run0_eq

private def box30328_31_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram419_run0 0 0 0 7 (108857933793623) false).map Grid.toRows)
private def box30328_31_gram419_left : Option (Grid 12) := box30328_31_gram419_leftRows.map Grid.ofRows
private theorem box30328_31_gram419_left_eq : splitChild? row30328Orientation.signs box30328_31_gram419_run0 0 0 0 7 (108857933793623) false = box30328_31_gram419_left := by decide +kernel

private def box30328_31_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram419_run0 0 0 0 7 (108857933793623) true).map Grid.toRows)
private def box30328_31_gram419_right : Option (Grid 12) := box30328_31_gram419_rightRows.map Grid.ofRows
private theorem box30328_31_gram419_right_eq : splitChild? row30328Orientation.signs box30328_31_gram419_run0 0 0 0 7 (108857933793623) true = box30328_31_gram419_right := by decide +kernel

private def box30328_31_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram419_left.bind (run row30328Orientation.signs 25 0x71a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5))).map Grid.toRows)
private def box30328_31_gram420_run0 : Option (Grid 12) := box30328_31_gram420_run0Rows.map Grid.ofRows
private theorem box30328_31_gram420_run0_eq : (box30328_31_gram419_left.bind (run row30328Orientation.signs 25 0x71a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5)) = box30328_31_gram420_run0 := by decide +kernel

private theorem box30328_31_gram420_run : box30328_31_gram419_left.bind (run row30328Orientation.signs 25 0x71a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5) = box30328_31_gram420_run0 :=
  box30328_31_gram420_run0_eq

private def box30328_31_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram420_run0 0 0 5 7 (-180163008995152) false).map Grid.toRows)
private def box30328_31_gram420_left : Option (Grid 12) := box30328_31_gram420_leftRows.map Grid.ofRows
private theorem box30328_31_gram420_left_eq : splitChild? row30328Orientation.signs box30328_31_gram420_run0 0 0 5 7 (-180163008995152) false = box30328_31_gram420_left := by decide +kernel

private def box30328_31_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram420_run0 0 0 5 7 (-180163008995152) true).map Grid.toRows)
private def box30328_31_gram420_right : Option (Grid 12) := box30328_31_gram420_rightRows.map Grid.ofRows
private theorem box30328_31_gram420_right_eq : splitChild? row30328Orientation.signs box30328_31_gram420_run0 0 0 5 7 (-180163008995152) true = box30328_31_gram420_right := by decide +kernel

private def box30328_31_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram420_left.bind (run row30328Orientation.signs 22 0x6572a3b772b5b2a032a0b37071a5b0a5a051a1b0b3a0a370a8b5a0b5b0a5ba75b052b271a051a1b072507150))).map Grid.toRows)
private def box30328_31_gram421_run0 : Option (Grid 12) := box30328_31_gram421_run0Rows.map Grid.ofRows
private theorem box30328_31_gram421_run0_eq : (box30328_31_gram420_left.bind (run row30328Orientation.signs 22 0x6572a3b772b5b2a032a0b37071a5b0a5a051a1b0b3a0a370a8b5a0b5b0a5ba75b052b271a051a1b072507150)) = box30328_31_gram421_run0 := by decide +kernel

private theorem box30328_31_gram421_run : box30328_31_gram420_left.bind (run row30328Orientation.signs 22 0x6572a3b772b5b2a032a0b37071a5b0a5a051a1b0b3a0a370a8b5a0b5b0a5ba75b052b271a051a1b072507150) = box30328_31_gram421_run0 :=
  box30328_31_gram421_run0_eq

private def box30328_31_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram421_run0 0 0 0 5 (136869301531349) false).map Grid.toRows)
private def box30328_31_gram421_left : Option (Grid 12) := box30328_31_gram421_leftRows.map Grid.ofRows
private theorem box30328_31_gram421_left_eq : splitChild? row30328Orientation.signs box30328_31_gram421_run0 0 0 0 5 (136869301531349) false = box30328_31_gram421_left := by decide +kernel

private def box30328_31_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram421_run0 0 0 0 5 (136869301531349) true).map Grid.toRows)
private def box30328_31_gram421_right : Option (Grid 12) := box30328_31_gram421_rightRows.map Grid.ofRows
private theorem box30328_31_gram421_right_eq : splitChild? row30328Orientation.signs box30328_31_gram421_run0 0 0 0 5 (136869301531349) true = box30328_31_gram421_right := by decide +kernel

private def box30328_31_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram421_left.bind (run row30328Orientation.signs 18 0x63b886a082308073a8538753a672a3b753b731b7b3703120b0a56072b052a05171502150))).map Grid.toRows)
private def box30328_31_gram422_run0 : Option (Grid 12) := box30328_31_gram422_run0Rows.map Grid.ofRows
private theorem box30328_31_gram422_run0_eq : (box30328_31_gram421_left.bind (run row30328Orientation.signs 18 0x63b886a082308073a8538753a672a3b753b731b7b3703120b0a56072b052a05171502150)) = box30328_31_gram422_run0 := by decide +kernel

private theorem box30328_31_gram422_run : box30328_31_gram421_left.bind (run row30328Orientation.signs 18 0x63b886a082308073a8538753a672a3b753b731b7b3703120b0a56072b052a05171502150) = box30328_31_gram422_run0 :=
  box30328_31_gram422_run0_eq

private def box30328_31_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram422_run0 0 0 0 7 (103255660246078) false).map Grid.toRows)
private def box30328_31_gram422_left : Option (Grid 12) := box30328_31_gram422_leftRows.map Grid.ofRows
private theorem box30328_31_gram422_left_eq : splitChild? row30328Orientation.signs box30328_31_gram422_run0 0 0 0 7 (103255660246078) false = box30328_31_gram422_left := by decide +kernel

private def box30328_31_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram422_run0 0 0 0 7 (103255660246078) true).map Grid.toRows)
private def box30328_31_gram422_right : Option (Grid 12) := box30328_31_gram422_rightRows.map Grid.ofRows
private theorem box30328_31_gram422_right_eq : splitChild? row30328Orientation.signs box30328_31_gram422_run0 0 0 0 7 (103255660246078) true = box30328_31_gram422_right := by decide +kernel

private def box30328_31_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram422_left.bind (run row30328Orientation.signs 32 0x83208276327676856385728565838073865382535382637287628052873276328532653263b872868276865382535382637287628732653272a063b882b68653a2538253a37263725310321063b865b086a065a0317031b7607271b072a0))).map Grid.toRows)
private def box30328_31_gram423_run0 : Option (Grid 12) := box30328_31_gram423_run0Rows.map Grid.ofRows
private theorem box30328_31_gram423_run0_eq : (box30328_31_gram422_left.bind (run row30328Orientation.signs 32 0x83208276327676856385728565838073865382535382637287628052873276328532653263b872868276865382535382637287628732653272a063b882b68653a2538253a37263725310321063b865b086a065a0317031b7607271b072a0)) = box30328_31_gram423_run0 := by decide +kernel

private def box30328_31_gram423_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram423_run0.bind (run row30328Orientation.signs 15 0x832082763276768563857285658380738653825353826372876280528732))).map Grid.toRows)
private def box30328_31_gram423_run32 : Option (Grid 12) := box30328_31_gram423_run32Rows.map Grid.ofRows
private theorem box30328_31_gram423_run32_eq : (box30328_31_gram423_run0.bind (run row30328Orientation.signs 15 0x832082763276768563857285658380738653825353826372876280528732)) = box30328_31_gram423_run32 := by decide +kernel

private theorem box30328_31_gram423_run : box30328_31_gram422_left.bind (run row30328Orientation.signs 47 0x83208276327676856385728565838073865382535382637287628052873276328532653263b872868276865382535382637287628732653272a063b882b68653a2538253a37263725310321063b865b086a065a0317031b7607271b072a0) = box30328_31_gram423_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x83208276327676856385728565838073865382535382637287628052873276328532653263b872868276865382535382637287628732653272a063b882b68653a2538253a37263725310321063b865b086a065a0317031b7607271b072a0 box30328_31_gram423_run0_eq (box30328_31_gram423_run32_eq)

def box30328_31_gram423 : Tree 12 := .close 47 0x83208276327676856385728565838073865382535382637287628052873276328532653263b872868276865382535382637287628732653272a063b882b68653a2538253a37263725310321063b865b086a065a0317031b7607271b072a0
private theorem box30328_31_gram423_checked : box30328_31_gram423.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram422_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram423_run (by decide +kernel)

private def box30328_31_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram422_right.bind (run row30328Orientation.signs 32 0x50b6b08665838073607386535382637287628052605276328532653263b882b6658386538253637265b0321063b88673875363726072537032703170725071507230))).map Grid.toRows)
private def box30328_31_gram424_run0 : Option (Grid 12) := box30328_31_gram424_run0Rows.map Grid.ofRows
private theorem box30328_31_gram424_run0_eq : (box30328_31_gram422_right.bind (run row30328Orientation.signs 32 0x50b6b08665838073607386535382637287628052605276328532653263b882b6658386538253637265b0321063b88673875363726072537032703170725071507230)) = box30328_31_gram424_run0 := by decide +kernel

private def box30328_31_gram424_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram424_run0.bind (run row30328Orientation.signs 1 0x50b6))).map Grid.toRows)
private def box30328_31_gram424_run32 : Option (Grid 12) := box30328_31_gram424_run32Rows.map Grid.ofRows
private theorem box30328_31_gram424_run32_eq : (box30328_31_gram424_run0.bind (run row30328Orientation.signs 1 0x50b6)) = box30328_31_gram424_run32 := by decide +kernel

private theorem box30328_31_gram424_run : box30328_31_gram422_right.bind (run row30328Orientation.signs 33 0x50b6b08665838073607386535382637287628052605276328532653263b882b6658386538253637265b0321063b88673875363726072537032703170725071507230) = box30328_31_gram424_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x50b6b08665838073607386535382637287628052605276328532653263b882b6658386538253637265b0321063b88673875363726072537032703170725071507230 box30328_31_gram424_run0_eq (box30328_31_gram424_run32_eq)

def box30328_31_gram424 : Tree 12 := .close 33 0x50b6b08665838073607386535382637287628052605276328532653263b882b6658386538253637265b0321063b88673875363726072537032703170725071507230
private theorem box30328_31_gram424_checked : box30328_31_gram424.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram422_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram424_run (by decide +kernel)

def box30328_31_gram422 : Tree 12 := .split 18 0x63b886a082308073a8538753a672a3b753b731b7b3703120b0a56072b052a05171502150 0 7 (103255660246078) box30328_31_gram423 box30328_31_gram424
private theorem box30328_31_gram422_checked : box30328_31_gram422.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram421_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram422_run box30328_31_gram422_left_eq box30328_31_gram422_right_eq box30328_31_gram423_checked box30328_31_gram424_checked

private def box30328_31_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram421_right.bind (run row30328Orientation.signs 32 0x607376828672605263708250873063b8658772868276876580737263825353828672805260528532653287b0873063b86587827687658073875382535382867280528732653263b882b68653825363726532321063b853b786a065a0b3703170823031b7a0b5b0a58073a8538753a672b0526052a0515370725071502150))).map Grid.toRows)
private def box30328_31_gram425_run0 : Option (Grid 12) := box30328_31_gram425_run0Rows.map Grid.ofRows
private theorem box30328_31_gram425_run0_eq : (box30328_31_gram421_right.bind (run row30328Orientation.signs 32 0x607376828672605263708250873063b8658772868276876580737263825353828672805260528532653287b0873063b86587827687658073875382535382867280528732653263b882b68653825363726532321063b853b786a065a0b3703170823031b7a0b5b0a58073a8538753a672b0526052a0515370725071502150)) = box30328_31_gram425_run0 := by decide +kernel

private def box30328_31_gram425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram425_run0.bind (run row30328Orientation.signs 31 0x607376828672605263708250873063b8658772868276876580737263825353828672805260528532653287b0873063b86587827687658073875382535382))).map Grid.toRows)
private def box30328_31_gram425_run32 : Option (Grid 12) := box30328_31_gram425_run32Rows.map Grid.ofRows
private theorem box30328_31_gram425_run32_eq : (box30328_31_gram425_run0.bind (run row30328Orientation.signs 31 0x607376828672605263708250873063b8658772868276876580737263825353828672805260528532653287b0873063b86587827687658073875382535382)) = box30328_31_gram425_run32 := by decide +kernel

private theorem box30328_31_gram425_run : box30328_31_gram421_right.bind (run row30328Orientation.signs 63 0x607376828672605263708250873063b8658772868276876580737263825353828672805260528532653287b0873063b86587827687658073875382535382867280528732653263b882b68653825363726532321063b853b786a065a0b3703170823031b7a0b5b0a58073a8538753a672b0526052a0515370725071502150) = box30328_31_gram425_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x607376828672605263708250873063b8658772868276876580737263825353828672805260528532653287b0873063b86587827687658073875382535382867280528732653263b882b68653825363726532321063b853b786a065a0b3703170823031b7a0b5b0a58073a8538753a672b0526052a0515370725071502150 box30328_31_gram425_run0_eq (box30328_31_gram425_run32_eq)

def box30328_31_gram425 : Tree 12 := .close 63 0x607376828672605263708250873063b8658772868276876580737263825353828672805260528532653287b0873063b86587827687658073875382535382867280528732653263b882b68653825363726532321063b853b786a065a0b3703170823031b7a0b5b0a58073a8538753a672b0526052a0515370725071502150
private theorem box30328_31_gram425_checked : box30328_31_gram425.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram421_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram425_run (by decide +kernel)

def box30328_31_gram421 : Tree 12 := .split 22 0x6572a3b772b5b2a032a0b37071a5b0a5a051a1b0b3a0a370a8b5a0b5b0a5ba75b052b271a051a1b072507150 0 5 (136869301531349) box30328_31_gram422 box30328_31_gram425
private theorem box30328_31_gram421_checked : box30328_31_gram421.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram420_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram421_run box30328_31_gram421_left_eq box30328_31_gram421_right_eq box30328_31_gram422_checked box30328_31_gram425_checked

private def box30328_31_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram420_right.bind (run row30328Orientation.signs 13 0xa3726072327072b5a0b571a5b052a051a1b0b2a072a0a0b5ba75))).map Grid.toRows)
private def box30328_31_gram426_run0 : Option (Grid 12) := box30328_31_gram426_run0Rows.map Grid.ofRows
private theorem box30328_31_gram426_run0_eq : (box30328_31_gram420_right.bind (run row30328Orientation.signs 13 0xa3726072327072b5a0b571a5b052a051a1b0b2a072a0a0b5ba75)) = box30328_31_gram426_run0 := by decide +kernel

private theorem box30328_31_gram426_run : box30328_31_gram420_right.bind (run row30328Orientation.signs 13 0xa3726072327072b5a0b571a5b052a051a1b0b2a072a0a0b5ba75) = box30328_31_gram426_run0 :=
  box30328_31_gram426_run0_eq

private def box30328_31_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram426_run0 0 0 0 5 (136869301531349) false).map Grid.toRows)
private def box30328_31_gram426_left : Option (Grid 12) := box30328_31_gram426_leftRows.map Grid.ofRows
private theorem box30328_31_gram426_left_eq : splitChild? row30328Orientation.signs box30328_31_gram426_run0 0 0 0 5 (136869301531349) false = box30328_31_gram426_left := by decide +kernel

private def box30328_31_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram426_run0 0 0 0 5 (136869301531349) true).map Grid.toRows)
private def box30328_31_gram426_right : Option (Grid 12) := box30328_31_gram426_rightRows.map Grid.ofRows
private theorem box30328_31_gram426_right_eq : splitChild? row30328Orientation.signs box30328_31_gram426_run0 0 0 0 5 (136869301531349) true = box30328_31_gram426_right := by decide +kernel

private def box30328_31_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram426_left.bind (run row30328Orientation.signs 32 0x768086708760865087307630852063b865878276768586758765807360738762805260528732653263b882b66583865382536372653282305310321063b886a031708073a8538753317232a0a8b7a3b753b78753b3706370a67265726072b3a071203120721053b7a0b5b0a5a372b052a051b3a032a02150))).map Grid.toRows)
private def box30328_31_gram427_run0 : Option (Grid 12) := box30328_31_gram427_run0Rows.map Grid.ofRows
private theorem box30328_31_gram427_run0_eq : (box30328_31_gram426_left.bind (run row30328Orientation.signs 32 0x768086708760865087307630852063b865878276768586758765807360738762805260528732653263b882b66583865382536372653282305310321063b886a031708073a8538753317232a0a8b7a3b753b78753b3706370a67265726072b3a071203120721053b7a0b5b0a5a372b052a051b3a032a02150)) = box30328_31_gram427_run0 := by decide +kernel

private def box30328_31_gram427_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram427_run0.bind (run row30328Orientation.signs 28 0x768086708760865087307630852063b865878276768586758765807360738762805260528732653263b882b6658386538253637265328230))).map Grid.toRows)
private def box30328_31_gram427_run32 : Option (Grid 12) := box30328_31_gram427_run32Rows.map Grid.ofRows
private theorem box30328_31_gram427_run32_eq : (box30328_31_gram427_run0.bind (run row30328Orientation.signs 28 0x768086708760865087307630852063b865878276768586758765807360738762805260528732653263b882b6658386538253637265328230)) = box30328_31_gram427_run32 := by decide +kernel

private theorem box30328_31_gram427_run : box30328_31_gram426_left.bind (run row30328Orientation.signs 60 0x768086708760865087307630852063b865878276768586758765807360738762805260528732653263b882b66583865382536372653282305310321063b886a031708073a8538753317232a0a8b7a3b753b78753b3706370a67265726072b3a071203120721053b7a0b5b0a5a372b052a051b3a032a02150) = box30328_31_gram427_run32 :=
  run_from_eq row30328Orientation.signs 32 28 0x768086708760865087307630852063b865878276768586758765807360738762805260528732653263b882b66583865382536372653282305310321063b886a031708073a8538753317232a0a8b7a3b753b78753b3706370a67265726072b3a071203120721053b7a0b5b0a5a372b052a051b3a032a02150 box30328_31_gram427_run0_eq (box30328_31_gram427_run32_eq)

def box30328_31_gram427 : Tree 12 := .close 60 0x768086708760865087307630852063b865878276768586758765807360738762805260528732653263b882b66583865382536372653282305310321063b886a031708073a8538753317232a0a8b7a3b753b78753b3706370a67265726072b3a071203120721053b7a0b5b0a5a372b052a051b3a032a02150
private theorem box30328_31_gram427_checked : box30328_31_gram427.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram426_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram427_run (by decide +kernel)

private def box30328_31_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram426_right.bind (run row30328Orientation.signs 32 0x607376826052873263b865877286827687658653825353828732653272a063b882b68653a25382536372653282305310321063b865b086a031708073a8538753a67265723172607272a032a0a8b7a3b753b7875371b065a0b370312053b7a0b5b0a5b052a051b3a02150))).map Grid.toRows)
private def box30328_31_gram428_run0 : Option (Grid 12) := box30328_31_gram428_run0Rows.map Grid.ofRows
private theorem box30328_31_gram428_run0_eq : (box30328_31_gram426_right.bind (run row30328Orientation.signs 32 0x607376826052873263b865877286827687658653825353828732653272a063b882b68653a25382536372653282305310321063b865b086a031708073a8538753a67265723172607272a032a0a8b7a3b753b7875371b065a0b370312053b7a0b5b0a5b052a051b3a02150)) = box30328_31_gram428_run0 := by decide +kernel

private def box30328_31_gram428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram428_run0.bind (run row30328Orientation.signs 21 0x607376826052873263b865877286827687658653825353828732653272a063b882b68653a25382536372))).map Grid.toRows)
private def box30328_31_gram428_run32 : Option (Grid 12) := box30328_31_gram428_run32Rows.map Grid.ofRows
private theorem box30328_31_gram428_run32_eq : (box30328_31_gram428_run0.bind (run row30328Orientation.signs 21 0x607376826052873263b865877286827687658653825353828732653272a063b882b68653a25382536372)) = box30328_31_gram428_run32 := by decide +kernel

private theorem box30328_31_gram428_run : box30328_31_gram426_right.bind (run row30328Orientation.signs 53 0x607376826052873263b865877286827687658653825353828732653272a063b882b68653a25382536372653282305310321063b865b086a031708073a8538753a67265723172607272a032a0a8b7a3b753b7875371b065a0b370312053b7a0b5b0a5b052a051b3a02150) = box30328_31_gram428_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x607376826052873263b865877286827687658653825353828732653272a063b882b68653a25382536372653282305310321063b865b086a031708073a8538753a67265723172607272a032a0a8b7a3b753b7875371b065a0b370312053b7a0b5b0a5b052a051b3a02150 box30328_31_gram428_run0_eq (box30328_31_gram428_run32_eq)

def box30328_31_gram428 : Tree 12 := .close 53 0x607376826052873263b865877286827687658653825353828732653272a063b882b68653a25382536372653282305310321063b865b086a031708073a8538753a67265723172607272a032a0a8b7a3b753b7875371b065a0b370312053b7a0b5b0a5b052a051b3a02150
private theorem box30328_31_gram428_checked : box30328_31_gram428.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram426_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram428_run (by decide +kernel)

def box30328_31_gram426 : Tree 12 := .split 13 0xa3726072327072b5a0b571a5b052a051a1b0b2a072a0a0b5ba75 0 5 (136869301531349) box30328_31_gram427 box30328_31_gram428
private theorem box30328_31_gram426_checked : box30328_31_gram426.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram420_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram426_run box30328_31_gram426_left_eq box30328_31_gram426_right_eq box30328_31_gram427_checked box30328_31_gram428_checked

def box30328_31_gram420 : Tree 12 := .split 25 0x71a5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0b0a5 5 7 (-180163008995152) box30328_31_gram421 box30328_31_gram426
private theorem box30328_31_gram420_checked : box30328_31_gram420.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram419_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram420_run box30328_31_gram420_left_eq box30328_31_gram420_right_eq box30328_31_gram421_checked box30328_31_gram426_checked

private def box30328_31_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram419_right.bind (run row30328Orientation.signs 16 0xb052a051b2a0a0b5a172b052b2a071a5b0a5a051a672a1723270725071507230))).map Grid.toRows)
private def box30328_31_gram429_run0 : Option (Grid 12) := box30328_31_gram429_run0Rows.map Grid.ofRows
private theorem box30328_31_gram429_run0_eq : (box30328_31_gram419_right.bind (run row30328Orientation.signs 16 0xb052a051b2a0a0b5a172b052b2a071a5b0a5a051a672a1723270725071507230)) = box30328_31_gram429_run0 := by decide +kernel

private theorem box30328_31_gram429_run : box30328_31_gram419_right.bind (run row30328Orientation.signs 16 0xb052a051b2a0a0b5a172b052b2a071a5b0a5a051a672a1723270725071507230) = box30328_31_gram429_run0 :=
  box30328_31_gram429_run0_eq

private def box30328_31_gram429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram429_run0 0 0 5 7 (-180163008995152) false).map Grid.toRows)
private def box30328_31_gram429_left : Option (Grid 12) := box30328_31_gram429_leftRows.map Grid.ofRows
private theorem box30328_31_gram429_left_eq : splitChild? row30328Orientation.signs box30328_31_gram429_run0 0 0 5 7 (-180163008995152) false = box30328_31_gram429_left := by decide +kernel

private def box30328_31_gram429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram429_run0 0 0 5 7 (-180163008995152) true).map Grid.toRows)
private def box30328_31_gram429_right : Option (Grid 12) := box30328_31_gram429_rightRows.map Grid.ofRows
private theorem box30328_31_gram429_right_eq : splitChild? row30328Orientation.signs box30328_31_gram429_run0 0 0 5 7 (-180163008995152) true = box30328_31_gram429_right := by decide +kernel

private def box30328_31_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram429_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram430_run0 : Option (Grid 12) := box30328_31_gram430_run0Rows.map Grid.ofRows
private theorem box30328_31_gram430_run0_eq : (box30328_31_gram429_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram430_run0 := by decide +kernel

private theorem box30328_31_gram430_run : box30328_31_gram429_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram430_run0 :=
  box30328_31_gram430_run0_eq

def box30328_31_gram430 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram430_checked : box30328_31_gram430.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram429_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram430_run (by decide +kernel)

private def box30328_31_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram429_right.bind (run row30328Orientation.signs 32 0x80738052825082768765658380738653805263708730652063b882b687656073865380526370652063b882b6607386538253825063b880b6865386a0823063b88073a853875386a032a0a3b753b78073a8538753a37232a0b370a8b753b78753a37265a0b3a032a0637053b7a0b5b0a5a372b0526052a051a1b0b3a0b2a032a0a0b5ba756572a3725370))).map Grid.toRows)
private def box30328_31_gram431_run0 : Option (Grid 12) := box30328_31_gram431_run0Rows.map Grid.ofRows
private theorem box30328_31_gram431_run0_eq : (box30328_31_gram429_right.bind (run row30328Orientation.signs 32 0x80738052825082768765658380738653805263708730652063b882b687656073865380526370652063b882b6607386538253825063b880b6865386a0823063b88073a853875386a032a0a3b753b78073a8538753a37232a0b370a8b753b78753a37265a0b3a032a0637053b7a0b5b0a5a372b0526052a051a1b0b3a0b2a032a0a0b5ba756572a3725370)) = box30328_31_gram431_run0 := by decide +kernel

private def box30328_31_gram431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram431_run0.bind (run row30328Orientation.signs 32 0x80738052825082768765658380738653805263708730652063b882b687656073865380526370652063b882b6607386538253825063b880b6865386a0823063b88073a853875386a032a0))).map Grid.toRows)
private def box30328_31_gram431_run32 : Option (Grid 12) := box30328_31_gram431_run32Rows.map Grid.ofRows
private theorem box30328_31_gram431_run32_eq : (box30328_31_gram431_run0.bind (run row30328Orientation.signs 32 0x80738052825082768765658380738653805263708730652063b882b687656073865380526370652063b882b6607386538253825063b880b6865386a0823063b88073a853875386a032a0)) = box30328_31_gram431_run32 := by decide +kernel

private def box30328_31_gram431_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram431_run32.bind (run row30328Orientation.signs 5 0x80738052825082768765))).map Grid.toRows)
private def box30328_31_gram431_run64 : Option (Grid 12) := box30328_31_gram431_run64Rows.map Grid.ofRows
private theorem box30328_31_gram431_run64_eq : (box30328_31_gram431_run32.bind (run row30328Orientation.signs 5 0x80738052825082768765)) = box30328_31_gram431_run64 := by decide +kernel

private theorem box30328_31_gram431_run : box30328_31_gram429_right.bind (run row30328Orientation.signs 69 0x80738052825082768765658380738653805263708730652063b882b687656073865380526370652063b882b6607386538253825063b880b6865386a0823063b88073a853875386a032a0a3b753b78073a8538753a37232a0b370a8b753b78753a37265a0b3a032a0637053b7a0b5b0a5a372b0526052a051a1b0b3a0b2a032a0a0b5ba756572a3725370) = box30328_31_gram431_run64 :=
  run_from_eq row30328Orientation.signs 32 37 0x80738052825082768765658380738653805263708730652063b882b687656073865380526370652063b882b6607386538253825063b880b6865386a0823063b88073a853875386a032a0a3b753b78073a8538753a37232a0b370a8b753b78753a37265a0b3a032a0637053b7a0b5b0a5a372b0526052a051a1b0b3a0b2a032a0a0b5ba756572a3725370 box30328_31_gram431_run0_eq (run_from_eq row30328Orientation.signs 32 5 0x80738052825082768765658380738653805263708730652063b882b687656073865380526370652063b882b6607386538253825063b880b6865386a0823063b88073a853875386a032a0 box30328_31_gram431_run32_eq (box30328_31_gram431_run64_eq))

def box30328_31_gram431 : Tree 12 := .close 69 0x80738052825082768765658380738653805263708730652063b882b687656073865380526370652063b882b6607386538253825063b880b6865386a0823063b88073a853875386a032a0a3b753b78073a8538753a37232a0b370a8b753b78753a37265a0b3a032a0637053b7a0b5b0a5a372b0526052a051a1b0b3a0b2a032a0a0b5ba756572a3725370
private theorem box30328_31_gram431_checked : box30328_31_gram431.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram429_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram431_run (by decide +kernel)

def box30328_31_gram429 : Tree 12 := .split 16 0xb052a051b2a0a0b5a172b052b2a071a5b0a5a051a672a1723270725071507230 5 7 (-180163008995152) box30328_31_gram430 box30328_31_gram431
private theorem box30328_31_gram429_checked : box30328_31_gram429.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram419_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram429_run box30328_31_gram429_left_eq box30328_31_gram429_right_eq box30328_31_gram430_checked box30328_31_gram431_checked

def box30328_31_gram419 : Tree 12 := .split 27 0x637272a032a0a370a051a1b0a0b5b0a5b052a051a1b0b2a0a051a1b0a0b5b0a5b052a051a1b0b2a0a0b5b052b210b0a5b052a0512150 0 7 (108857933793623) box30328_31_gram420 box30328_31_gram429
theorem box30328_31_gram419_checked : box30328_31_gram419.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram403_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram419_run box30328_31_gram419_left_eq box30328_31_gram419_right_eq box30328_31_gram420_checked box30328_31_gram429_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
