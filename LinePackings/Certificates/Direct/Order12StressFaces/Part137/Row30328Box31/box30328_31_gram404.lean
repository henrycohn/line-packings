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
private def box30328_31_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram403_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_31_gram404_run0 : Option (Grid 12) := box30328_31_gram404_run0Rows.map Grid.ofRows
private theorem box30328_31_gram404_run0_eq : (box30328_31_gram403_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_31_gram404_run0 := by decide +kernel

private theorem box30328_31_gram404_run : box30328_31_gram403_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_31_gram404_run0 :=
  box30328_31_gram404_run0_eq

private def box30328_31_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram404_run0 0 0 0 7 (108857933793623) false).map Grid.toRows)
private def box30328_31_gram404_left : Option (Grid 12) := box30328_31_gram404_leftRows.map Grid.ofRows
private theorem box30328_31_gram404_left_eq : splitChild? row30328Orientation.signs box30328_31_gram404_run0 0 0 0 7 (108857933793623) false = box30328_31_gram404_left := by decide +kernel

private def box30328_31_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram404_run0 0 0 0 7 (108857933793623) true).map Grid.toRows)
private def box30328_31_gram404_right : Option (Grid 12) := box30328_31_gram404_rightRows.map Grid.ofRows
private theorem box30328_31_gram404_right_eq : splitChild? row30328Orientation.signs box30328_31_gram404_run0 0 0 0 7 (108857933793623) true = box30328_31_gram404_right := by decide +kernel

private def box30328_31_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram404_left.bind (run row30328Orientation.signs 27 0xa172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a0a172a072a05171a56372327072507120))).map Grid.toRows)
private def box30328_31_gram405_run0 : Option (Grid 12) := box30328_31_gram405_run0Rows.map Grid.ofRows
private theorem box30328_31_gram405_run0_eq : (box30328_31_gram404_left.bind (run row30328Orientation.signs 27 0xa172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a0a172a072a05171a56372327072507120)) = box30328_31_gram405_run0 := by decide +kernel

private theorem box30328_31_gram405_run : box30328_31_gram404_left.bind (run row30328Orientation.signs 27 0xa172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a0a172a072a05171a56372327072507120) = box30328_31_gram405_run0 :=
  box30328_31_gram405_run0_eq

private def box30328_31_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram405_run0 0 0 5 7 (-180163008995152) false).map Grid.toRows)
private def box30328_31_gram405_left : Option (Grid 12) := box30328_31_gram405_leftRows.map Grid.ofRows
private theorem box30328_31_gram405_left_eq : splitChild? row30328Orientation.signs box30328_31_gram405_run0 0 0 5 7 (-180163008995152) false = box30328_31_gram405_left := by decide +kernel

private def box30328_31_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram405_run0 0 0 5 7 (-180163008995152) true).map Grid.toRows)
private def box30328_31_gram405_right : Option (Grid 12) := box30328_31_gram405_rightRows.map Grid.ofRows
private theorem box30328_31_gram405_right_eq : splitChild? row30328Orientation.signs box30328_31_gram405_run0 0 0 5 7 (-180163008995152) true = box30328_31_gram405_right := by decide +kernel

private def box30328_31_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram405_left.bind (run row30328Orientation.signs 27 0x71a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051b2a0a120a0b5b0a5b052a051b210a8b5b0a5ba75a172b052a05172a0))).map Grid.toRows)
private def box30328_31_gram406_run0 : Option (Grid 12) := box30328_31_gram406_run0Rows.map Grid.ofRows
private theorem box30328_31_gram406_run0_eq : (box30328_31_gram405_left.bind (run row30328Orientation.signs 27 0x71a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051b2a0a120a0b5b0a5b052a051b210a8b5b0a5ba75a172b052a05172a0)) = box30328_31_gram406_run0 := by decide +kernel

private theorem box30328_31_gram406_run : box30328_31_gram405_left.bind (run row30328Orientation.signs 27 0x71a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051b2a0a120a0b5b0a5b052a051b210a8b5b0a5ba75a172b052a05172a0) = box30328_31_gram406_run0 :=
  box30328_31_gram406_run0_eq

private def box30328_31_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram406_run0 0 0 0 5 (125664754436259) false).map Grid.toRows)
private def box30328_31_gram406_left : Option (Grid 12) := box30328_31_gram406_leftRows.map Grid.ofRows
private theorem box30328_31_gram406_left_eq : splitChild? row30328Orientation.signs box30328_31_gram406_run0 0 0 0 5 (125664754436259) false = box30328_31_gram406_left := by decide +kernel

private def box30328_31_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram406_run0 0 0 0 5 (125664754436259) true).map Grid.toRows)
private def box30328_31_gram406_right : Option (Grid 12) := box30328_31_gram406_rightRows.map Grid.ofRows
private theorem box30328_31_gram406_right_eq : splitChild? row30328Orientation.signs box30328_31_gram406_run0 0 0 0 5 (125664754436259) true = box30328_31_gram406_right := by decide +kernel

private def box30328_31_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram406_left.bind (run row30328Orientation.signs 25 0x63b886a08073a8538753a3b753b731b7b370b073b3a0b073a672a3726072b3a0a370327071207210a0b5b052a051a1502150))).map Grid.toRows)
private def box30328_31_gram407_run0 : Option (Grid 12) := box30328_31_gram407_run0Rows.map Grid.ofRows
private theorem box30328_31_gram407_run0_eq : (box30328_31_gram406_left.bind (run row30328Orientation.signs 25 0x63b886a08073a8538753a3b753b731b7b370b073b3a0b073a672a3726072b3a0a370327071207210a0b5b052a051a1502150)) = box30328_31_gram407_run0 := by decide +kernel

private theorem box30328_31_gram407_run : box30328_31_gram406_left.bind (run row30328Orientation.signs 25 0x63b886a08073a8538753a3b753b731b7b370b073b3a0b073a672a3726072b3a0a370327071207210a0b5b052a051a1502150) = box30328_31_gram407_run0 :=
  box30328_31_gram407_run0_eq

private def box30328_31_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram407_run0 0 0 0 7 (103255660246078) false).map Grid.toRows)
private def box30328_31_gram407_left : Option (Grid 12) := box30328_31_gram407_leftRows.map Grid.ofRows
private theorem box30328_31_gram407_left_eq : splitChild? row30328Orientation.signs box30328_31_gram407_run0 0 0 0 7 (103255660246078) false = box30328_31_gram407_left := by decide +kernel

private def box30328_31_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram407_run0 0 0 0 7 (103255660246078) true).map Grid.toRows)
private def box30328_31_gram407_right : Option (Grid 12) := box30328_31_gram407_rightRows.map Grid.ofRows
private theorem box30328_31_gram407_right_eq : splitChild? row30328Orientation.signs box30328_31_gram407_run0 0 0 0 7 (103255660246078) true = box30328_31_gram407_right := by decide +kernel

private def box30328_31_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram407_left.bind (run row30328Orientation.signs 32 0x768086708760763063b860b880b68765807360738672876260528732653263b882b6658386538253637265b086a08230532032106572a0726072b271b071317071207210))).map Grid.toRows)
private def box30328_31_gram408_run0 : Option (Grid 12) := box30328_31_gram408_run0Rows.map Grid.ofRows
private theorem box30328_31_gram408_run0_eq : (box30328_31_gram407_left.bind (run row30328Orientation.signs 32 0x768086708760763063b860b880b68765807360738672876260528732653263b882b6658386538253637265b086a08230532032106572a0726072b271b071317071207210)) = box30328_31_gram408_run0 := by decide +kernel

private def box30328_31_gram408_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram408_run0.bind (run row30328Orientation.signs 2 0x76808670))).map Grid.toRows)
private def box30328_31_gram408_run32 : Option (Grid 12) := box30328_31_gram408_run32Rows.map Grid.ofRows
private theorem box30328_31_gram408_run32_eq : (box30328_31_gram408_run0.bind (run row30328Orientation.signs 2 0x76808670)) = box30328_31_gram408_run32 := by decide +kernel

private theorem box30328_31_gram408_run : box30328_31_gram407_left.bind (run row30328Orientation.signs 34 0x768086708760763063b860b880b68765807360738672876260528732653263b882b6658386538253637265b086a08230532032106572a0726072b271b071317071207210) = box30328_31_gram408_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x768086708760763063b860b880b68765807360738672876260528732653263b882b6658386538253637265b086a08230532032106572a0726072b271b071317071207210 box30328_31_gram408_run0_eq (box30328_31_gram408_run32_eq)

def box30328_31_gram408 : Tree 12 := .close 34 0x768086708760763063b860b880b68765807360738672876260528732653263b882b6658386538253637265b086a08230532032106572a0726072b271b071317071207210
private theorem box30328_31_gram408_checked : box30328_31_gram408.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram407_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram408_run (by decide +kernel)

private def box30328_31_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram407_right.bind (run row30328Orientation.signs 22 0x8520827680737263867287628732763263b882b686538253637265b086a0823053203210b073607231707230))).map Grid.toRows)
private def box30328_31_gram409_run0 : Option (Grid 12) := box30328_31_gram409_run0Rows.map Grid.ofRows
private theorem box30328_31_gram409_run0_eq : (box30328_31_gram407_right.bind (run row30328Orientation.signs 22 0x8520827680737263867287628732763263b882b686538253637265b086a0823053203210b073607231707230)) = box30328_31_gram409_run0 := by decide +kernel

private theorem box30328_31_gram409_run : box30328_31_gram407_right.bind (run row30328Orientation.signs 22 0x8520827680737263867287628732763263b882b686538253637265b086a0823053203210b073607231707230) = box30328_31_gram409_run0 :=
  box30328_31_gram409_run0_eq

def box30328_31_gram409 : Tree 12 := .close 22 0x8520827680737263867287628732763263b882b686538253637265b086a0823053203210b073607231707230
private theorem box30328_31_gram409_checked : box30328_31_gram409.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram407_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram409_run (by decide +kernel)

def box30328_31_gram407 : Tree 12 := .split 25 0x63b886a08073a8538753a3b753b731b7b370b073b3a0b073a672a3726072b3a0a370327071207210a0b5b052a051a1502150 0 7 (103255660246078) box30328_31_gram408 box30328_31_gram409
private theorem box30328_31_gram407_checked : box30328_31_gram407.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram406_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram407_run box30328_31_gram407_left_eq box30328_31_gram407_right_eq box30328_31_gram408_checked box30328_31_gram409_checked

private def box30328_31_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram406_right.bind (run row30328Orientation.signs 21 0x63b886a08073a8538753a3b753b7b370a6726072b3a0a37031207210a0b5b0a5b052a051b250a1502150))).map Grid.toRows)
private def box30328_31_gram410_run0 : Option (Grid 12) := box30328_31_gram410_run0Rows.map Grid.ofRows
private theorem box30328_31_gram410_run0_eq : (box30328_31_gram406_right.bind (run row30328Orientation.signs 21 0x63b886a08073a8538753a3b753b7b370a6726072b3a0a37031207210a0b5b0a5b052a051b250a1502150)) = box30328_31_gram410_run0 := by decide +kernel

private theorem box30328_31_gram410_run : box30328_31_gram406_right.bind (run row30328Orientation.signs 21 0x63b886a08073a8538753a3b753b7b370a6726072b3a0a37031207210a0b5b0a5b052a051b250a1502150) = box30328_31_gram410_run0 :=
  box30328_31_gram410_run0_eq

private def box30328_31_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram410_run0 0 0 0 7 (103255660246078) false).map Grid.toRows)
private def box30328_31_gram410_left : Option (Grid 12) := box30328_31_gram410_leftRows.map Grid.ofRows
private theorem box30328_31_gram410_left_eq : splitChild? row30328Orientation.signs box30328_31_gram410_run0 0 0 0 7 (103255660246078) false = box30328_31_gram410_left := by decide +kernel

private def box30328_31_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram410_run0 0 0 0 7 (103255660246078) true).map Grid.toRows)
private def box30328_31_gram410_right : Option (Grid 12) := box30328_31_gram410_rightRows.map Grid.ofRows
private theorem box30328_31_gram410_right_eq : splitChild? row30328Orientation.signs box30328_31_gram410_run0 0 0 0 7 (103255660246078) true = box30328_31_gram410_right := by decide +kernel

private def box30328_31_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram410_left.bind (run row30328Orientation.signs 32 0x706363826052637065878276768563858765658360737263865382535382605287328532653263b882b68653653263b86583867387538253637253205310321063b886a03170823065723172a0726072327071207210))).map Grid.toRows)
private def box30328_31_gram411_run0 : Option (Grid 12) := box30328_31_gram411_run0Rows.map Grid.ofRows
private theorem box30328_31_gram411_run0_eq : (box30328_31_gram410_left.bind (run row30328Orientation.signs 32 0x706363826052637065878276768563858765658360737263865382535382605287328532653263b882b68653653263b86583867387538253637253205310321063b886a03170823065723172a0726072327071207210)) = box30328_31_gram411_run0 := by decide +kernel

private def box30328_31_gram411_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram411_run0.bind (run row30328Orientation.signs 11 0x70636382605263706587827676856385876565836073))).map Grid.toRows)
private def box30328_31_gram411_run32 : Option (Grid 12) := box30328_31_gram411_run32Rows.map Grid.ofRows
private theorem box30328_31_gram411_run32_eq : (box30328_31_gram411_run0.bind (run row30328Orientation.signs 11 0x70636382605263706587827676856385876565836073)) = box30328_31_gram411_run32 := by decide +kernel

private theorem box30328_31_gram411_run : box30328_31_gram410_left.bind (run row30328Orientation.signs 43 0x706363826052637065878276768563858765658360737263865382535382605287328532653263b882b68653653263b86583867387538253637253205310321063b886a03170823065723172a0726072327071207210) = box30328_31_gram411_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x706363826052637065878276768563858765658360737263865382535382605287328532653263b882b68653653263b86583867387538253637253205310321063b886a03170823065723172a0726072327071207210 box30328_31_gram411_run0_eq (box30328_31_gram411_run32_eq)

def box30328_31_gram411 : Tree 12 := .close 43 0x706363826052637065878276768563858765658360737263865382535382605287328532653263b882b68653653263b86583867387538253637253205310321063b886a03170823065723172a0726072327071207210
private theorem box30328_31_gram411_checked : box30328_31_gram411.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram410_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram411_run (by decide +kernel)

private def box30328_31_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram410_right.bind (run row30328Orientation.signs 32 0x528772868276768572858765658372638653825353826372873276328532653263b8827665837263865382536372873265325310321063b882b6865365b086a065a0637031708230712053b78073a67231726072b370327072507230))).map Grid.toRows)
private def box30328_31_gram412_run0 : Option (Grid 12) := box30328_31_gram412_run0Rows.map Grid.ofRows
private theorem box30328_31_gram412_run0_eq : (box30328_31_gram410_right.bind (run row30328Orientation.signs 32 0x528772868276768572858765658372638653825353826372873276328532653263b8827665837263865382536372873265325310321063b882b6865365b086a065a0637031708230712053b78073a67231726072b370327072507230)) = box30328_31_gram412_run0 := by decide +kernel

private def box30328_31_gram412_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram412_run0.bind (run row30328Orientation.signs 14 0x52877286827676857285876565837263865382535382637287327632))).map Grid.toRows)
private def box30328_31_gram412_run32 : Option (Grid 12) := box30328_31_gram412_run32Rows.map Grid.ofRows
private theorem box30328_31_gram412_run32_eq : (box30328_31_gram412_run0.bind (run row30328Orientation.signs 14 0x52877286827676857285876565837263865382535382637287327632)) = box30328_31_gram412_run32 := by decide +kernel

private theorem box30328_31_gram412_run : box30328_31_gram410_right.bind (run row30328Orientation.signs 46 0x528772868276768572858765658372638653825353826372873276328532653263b8827665837263865382536372873265325310321063b882b6865365b086a065a0637031708230712053b78073a67231726072b370327072507230) = box30328_31_gram412_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x528772868276768572858765658372638653825353826372873276328532653263b8827665837263865382536372873265325310321063b882b6865365b086a065a0637031708230712053b78073a67231726072b370327072507230 box30328_31_gram412_run0_eq (box30328_31_gram412_run32_eq)

def box30328_31_gram412 : Tree 12 := .close 46 0x528772868276768572858765658372638653825353826372873276328532653263b8827665837263865382536372873265325310321063b882b6865365b086a065a0637031708230712053b78073a67231726072b370327072507230
private theorem box30328_31_gram412_checked : box30328_31_gram412.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram410_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram412_run (by decide +kernel)

def box30328_31_gram410 : Tree 12 := .split 21 0x63b886a08073a8538753a3b753b7b370a6726072b3a0a37031207210a0b5b0a5b052a051b250a1502150 0 7 (103255660246078) box30328_31_gram411 box30328_31_gram412
private theorem box30328_31_gram410_checked : box30328_31_gram410.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram406_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram410_run box30328_31_gram410_left_eq box30328_31_gram410_right_eq box30328_31_gram411_checked box30328_31_gram412_checked

def box30328_31_gram406 : Tree 12 := .split 27 0x71a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051b2a0a120a0b5b0a5b052a051b210a8b5b0a5ba75a172b052a05172a0 0 5 (125664754436259) box30328_31_gram407 box30328_31_gram410
private theorem box30328_31_gram406_checked : box30328_31_gram406.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram405_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram406_run box30328_31_gram406_left_eq box30328_31_gram406_right_eq box30328_31_gram407_checked box30328_31_gram410_checked

private def box30328_31_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram405_right.bind (run row30328Orientation.signs 32 0x85608650852065878276807676858675876560528732653263b882b6658380738653876265b086ba63b882b68673a85387538253a3726372b071823071305320321080738753317053b731b7b3a0a372a0726072b071a05132707120721072b571a5a172b052b2713120721065a7b0a7a8b571a5ba75a17272a0))).map Grid.toRows)
private def box30328_31_gram413_run0 : Option (Grid 12) := box30328_31_gram413_run0Rows.map Grid.ofRows
private theorem box30328_31_gram413_run0_eq : (box30328_31_gram405_right.bind (run row30328Orientation.signs 32 0x85608650852065878276807676858675876560528732653263b882b6658380738653876265b086ba63b882b68673a85387538253a3726372b071823071305320321080738753317053b731b7b3a0a372a0726072b071a05132707120721072b571a5a172b052b2713120721065a7b0a7a8b571a5ba75a17272a0)) = box30328_31_gram413_run0 := by decide +kernel

private def box30328_31_gram413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram413_run0.bind (run row30328Orientation.signs 29 0x85608650852065878276807676858675876560528732653263b882b6658380738653876265b086ba63b882b68673a85387538253a3726372b071))).map Grid.toRows)
private def box30328_31_gram413_run32 : Option (Grid 12) := box30328_31_gram413_run32Rows.map Grid.ofRows
private theorem box30328_31_gram413_run32_eq : (box30328_31_gram413_run0.bind (run row30328Orientation.signs 29 0x85608650852065878276807676858675876560528732653263b882b6658380738653876265b086ba63b882b68673a85387538253a3726372b071)) = box30328_31_gram413_run32 := by decide +kernel

private theorem box30328_31_gram413_run : box30328_31_gram405_right.bind (run row30328Orientation.signs 61 0x85608650852065878276807676858675876560528732653263b882b6658380738653876265b086ba63b882b68673a85387538253a3726372b071823071305320321080738753317053b731b7b3a0a372a0726072b071a05132707120721072b571a5a172b052b2713120721065a7b0a7a8b571a5ba75a17272a0) = box30328_31_gram413_run32 :=
  run_from_eq row30328Orientation.signs 32 29 0x85608650852065878276807676858675876560528732653263b882b6658380738653876265b086ba63b882b68673a85387538253a3726372b071823071305320321080738753317053b731b7b3a0a372a0726072b071a05132707120721072b571a5a172b052b2713120721065a7b0a7a8b571a5ba75a17272a0 box30328_31_gram413_run0_eq (box30328_31_gram413_run32_eq)

def box30328_31_gram413 : Tree 12 := .close 61 0x85608650852065878276807676858675876560528732653263b882b6658380738653876265b086ba63b882b68673a85387538253a3726372b071823071305320321080738753317053b731b7b3a0a372a0726072b071a05132707120721072b571a5a172b052b2713120721065a7b0a7a8b571a5ba75a17272a0
private theorem box30328_31_gram413_checked : box30328_31_gram413.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram405_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram413_run (by decide +kernel)

def box30328_31_gram405 : Tree 12 := .split 27 0xa172a072a05172a071a5a172a072a05172a071a5a172a072a05172a071a5a172a072a05172a0a172a072a05171a56372327072507120 5 7 (-180163008995152) box30328_31_gram406 box30328_31_gram413
private theorem box30328_31_gram405_checked : box30328_31_gram405.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram404_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram405_run box30328_31_gram405_left_eq box30328_31_gram405_right_eq box30328_31_gram406_checked box30328_31_gram413_checked

private def box30328_31_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram404_right.bind (run row30328Orientation.signs 32 0xb073a172b3a072a0b052a051b21071a5b073a372a172a072b3a072a032a071a5b073a372a072b052a051b3a072a032a0b210b073a372a172a072b052a051b3a072a032a0b21071a5b073a372a172a072a051b3a072a03270a372a172a072b052a05172a0b21071a5b073a17271a5b0a5a051a1207120b3a7a3726372a072327072507230))).map Grid.toRows)
private def box30328_31_gram414_run0 : Option (Grid 12) := box30328_31_gram414_run0Rows.map Grid.ofRows
private theorem box30328_31_gram414_run0_eq : (box30328_31_gram404_right.bind (run row30328Orientation.signs 32 0xb073a172b3a072a0b052a051b21071a5b073a372a172a072b3a072a032a071a5b073a372a072b052a051b3a072a032a0b210b073a372a172a072b052a051b3a072a032a0b21071a5b073a372a172a072a051b3a072a03270a372a172a072b052a05172a0b21071a5b073a17271a5b0a5a051a1207120b3a7a3726372a072327072507230)) = box30328_31_gram414_run0 := by decide +kernel

private def box30328_31_gram414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram414_run0.bind (run row30328Orientation.signs 32 0xb073a172b3a072a0b052a051b21071a5b073a372a172a072b3a072a032a071a5b073a372a072b052a051b3a072a032a0b210b073a372a172a072b052a051b3a072a032a0))).map Grid.toRows)
private def box30328_31_gram414_run32 : Option (Grid 12) := box30328_31_gram414_run32Rows.map Grid.ofRows
private theorem box30328_31_gram414_run32_eq : (box30328_31_gram414_run0.bind (run row30328Orientation.signs 32 0xb073a172b3a072a0b052a051b21071a5b073a372a172a072b3a072a032a071a5b073a372a072b052a051b3a072a032a0b210b073a372a172a072b052a051b3a072a032a0)) = box30328_31_gram414_run32 := by decide +kernel

private def box30328_31_gram414_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram414_run32.bind (run row30328Orientation.signs 2 0xb073a172))).map Grid.toRows)
private def box30328_31_gram414_run64 : Option (Grid 12) := box30328_31_gram414_run64Rows.map Grid.ofRows
private theorem box30328_31_gram414_run64_eq : (box30328_31_gram414_run32.bind (run row30328Orientation.signs 2 0xb073a172)) = box30328_31_gram414_run64 := by decide +kernel

private theorem box30328_31_gram414_run : box30328_31_gram404_right.bind (run row30328Orientation.signs 66 0xb073a172b3a072a0b052a051b21071a5b073a372a172a072b3a072a032a071a5b073a372a072b052a051b3a072a032a0b210b073a372a172a072b052a051b3a072a032a0b21071a5b073a372a172a072a051b3a072a03270a372a172a072b052a05172a0b21071a5b073a17271a5b0a5a051a1207120b3a7a3726372a072327072507230) = box30328_31_gram414_run64 :=
  run_from_eq row30328Orientation.signs 32 34 0xb073a172b3a072a0b052a051b21071a5b073a372a172a072b3a072a032a071a5b073a372a072b052a051b3a072a032a0b210b073a372a172a072b052a051b3a072a032a0b21071a5b073a372a172a072a051b3a072a03270a372a172a072b052a05172a0b21071a5b073a17271a5b0a5a051a1207120b3a7a3726372a072327072507230 box30328_31_gram414_run0_eq (run_from_eq row30328Orientation.signs 32 2 0xb073a172b3a072a0b052a051b21071a5b073a372a172a072b3a072a032a071a5b073a372a072b052a051b3a072a032a0b210b073a372a172a072b052a051b3a072a032a0 box30328_31_gram414_run32_eq (box30328_31_gram414_run64_eq))

private def box30328_31_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram414_run64 0 0 5 7 (-180163008995152) false).map Grid.toRows)
private def box30328_31_gram414_left : Option (Grid 12) := box30328_31_gram414_leftRows.map Grid.ofRows
private theorem box30328_31_gram414_left_eq : splitChild? row30328Orientation.signs box30328_31_gram414_run64 0 0 5 7 (-180163008995152) false = box30328_31_gram414_left := by decide +kernel

private def box30328_31_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram414_run64 0 0 5 7 (-180163008995152) true).map Grid.toRows)
private def box30328_31_gram414_right : Option (Grid 12) := box30328_31_gram414_rightRows.map Grid.ofRows
private theorem box30328_31_gram414_right_eq : splitChild? row30328Orientation.signs box30328_31_gram414_run64 0 0 5 7 (-180163008995152) true = box30328_31_gram414_right := by decide +kernel

private def box30328_31_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram414_left.bind (run row30328Orientation.signs 32 0x7063605263b86587b387867587658730652080736073805263b882b6876586536370652063b8607386538250823063b880b6865332a063b880738753a37286a032a053b78073a8538753a37265a032a0b370637053b7b073a372b0526052a051b3a0b2a032a0a8b5b0a5ba75a6726572a372a172a072b052a051537032707250b210))).map Grid.toRows)
private def box30328_31_gram415_run0 : Option (Grid 12) := box30328_31_gram415_run0Rows.map Grid.ofRows
private theorem box30328_31_gram415_run0_eq : (box30328_31_gram414_left.bind (run row30328Orientation.signs 32 0x7063605263b86587b387867587658730652080736073805263b882b6876586536370652063b8607386538250823063b880b6865332a063b880738753a37286a032a053b78073a8538753a37265a032a0b370637053b7b073a372b0526052a051b3a0b2a032a0a8b5b0a5ba75a6726572a372a172a072b052a051537032707250b210)) = box30328_31_gram415_run0 := by decide +kernel

private def box30328_31_gram415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram415_run0.bind (run row30328Orientation.signs 32 0x7063605263b86587b387867587658730652080736073805263b882b6876586536370652063b8607386538250823063b880b6865332a063b880738753a37286a032a0))).map Grid.toRows)
private def box30328_31_gram415_run32 : Option (Grid 12) := box30328_31_gram415_run32Rows.map Grid.ofRows
private theorem box30328_31_gram415_run32_eq : (box30328_31_gram415_run0.bind (run row30328Orientation.signs 32 0x7063605263b86587b387867587658730652080736073805263b882b6876586536370652063b8607386538250823063b880b6865332a063b880738753a37286a032a0)) = box30328_31_gram415_run32 := by decide +kernel

private def box30328_31_gram415_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram415_run32.bind (run row30328Orientation.signs 1 0x7063))).map Grid.toRows)
private def box30328_31_gram415_run64 : Option (Grid 12) := box30328_31_gram415_run64Rows.map Grid.ofRows
private theorem box30328_31_gram415_run64_eq : (box30328_31_gram415_run32.bind (run row30328Orientation.signs 1 0x7063)) = box30328_31_gram415_run64 := by decide +kernel

private theorem box30328_31_gram415_run : box30328_31_gram414_left.bind (run row30328Orientation.signs 65 0x7063605263b86587b387867587658730652080736073805263b882b6876586536370652063b8607386538250823063b880b6865332a063b880738753a37286a032a053b78073a8538753a37265a032a0b370637053b7b073a372b0526052a051b3a0b2a032a0a8b5b0a5ba75a6726572a372a172a072b052a051537032707250b210) = box30328_31_gram415_run64 :=
  run_from_eq row30328Orientation.signs 32 33 0x7063605263b86587b387867587658730652080736073805263b882b6876586536370652063b8607386538250823063b880b6865332a063b880738753a37286a032a053b78073a8538753a37265a032a0b370637053b7b073a372b0526052a051b3a0b2a032a0a8b5b0a5ba75a6726572a372a172a072b052a051537032707250b210 box30328_31_gram415_run0_eq (run_from_eq row30328Orientation.signs 32 1 0x7063605263b86587b387867587658730652080736073805263b882b6876586536370652063b8607386538250823063b880b6865332a063b880738753a37286a032a0 box30328_31_gram415_run32_eq (box30328_31_gram415_run64_eq))

def box30328_31_gram415 : Tree 12 := .close 65 0x7063605263b86587b387867587658730652080736073805263b882b6876586536370652063b8607386538250823063b880b6865332a063b880738753a37286a032a053b78073a8538753a37265a032a0b370637053b7b073a372b0526052a051b3a0b2a032a0a8b5b0a5ba75a6726572a372a172a072b052a051537032707250b210
private theorem box30328_31_gram415_checked : box30328_31_gram415.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram414_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram415_run (by decide +kernel)

private def box30328_31_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram414_right.bind (run row30328Orientation.signs 32 0x53b7a372b052b3a032a0b210b073a372a072b052b3a072a032a0b210b073a372a072b052a051b3a072a032a0b21071a5b073a372a172a072b052a051b3a032a0b21065a771a5ba75))).map Grid.toRows)
private def box30328_31_gram416_run0 : Option (Grid 12) := box30328_31_gram416_run0Rows.map Grid.ofRows
private theorem box30328_31_gram416_run0_eq : (box30328_31_gram414_right.bind (run row30328Orientation.signs 32 0x53b7a372b052b3a032a0b210b073a372a072b052b3a072a032a0b210b073a372a072b052a051b3a072a032a0b21071a5b073a372a172a072b052a051b3a032a0b21065a771a5ba75)) = box30328_31_gram416_run0 := by decide +kernel

private def box30328_31_gram416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram416_run0.bind (run row30328Orientation.signs 4 0x53b7a372b052b3a0))).map Grid.toRows)
private def box30328_31_gram416_run32 : Option (Grid 12) := box30328_31_gram416_run32Rows.map Grid.ofRows
private theorem box30328_31_gram416_run32_eq : (box30328_31_gram416_run0.bind (run row30328Orientation.signs 4 0x53b7a372b052b3a0)) = box30328_31_gram416_run32 := by decide +kernel

private theorem box30328_31_gram416_run : box30328_31_gram414_right.bind (run row30328Orientation.signs 36 0x53b7a372b052b3a032a0b210b073a372a072b052b3a072a032a0b210b073a372a072b052a051b3a072a032a0b21071a5b073a372a172a072b052a051b3a032a0b21065a771a5ba75) = box30328_31_gram416_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x53b7a372b052b3a032a0b210b073a372a072b052b3a072a032a0b210b073a372a072b052a051b3a072a032a0b21071a5b073a372a172a072b052a051b3a032a0b21065a771a5ba75 box30328_31_gram416_run0_eq (box30328_31_gram416_run32_eq)

private def box30328_31_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram416_run32 0 0 0 7 (114460207341168) false).map Grid.toRows)
private def box30328_31_gram416_left : Option (Grid 12) := box30328_31_gram416_leftRows.map Grid.ofRows
private theorem box30328_31_gram416_left_eq : splitChild? row30328Orientation.signs box30328_31_gram416_run32 0 0 0 7 (114460207341168) false = box30328_31_gram416_left := by decide +kernel

private def box30328_31_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram416_run32 0 0 0 7 (114460207341168) true).map Grid.toRows)
private def box30328_31_gram416_right : Option (Grid 12) := box30328_31_gram416_rightRows.map Grid.ofRows
private theorem box30328_31_gram416_right_eq : splitChild? row30328Orientation.signs box30328_31_gram416_run32 0 0 0 7 (114460207341168) true = box30328_31_gram416_right := by decide +kernel

private def box30328_31_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram416_left.bind (run row30328Orientation.signs 32 0x80656583807385638653876263526052653263b882b6658386538253637265b086a082305320321063b853b7b0738073a8538753b3a0317086505320a8b753b780738753a6726572a3723172a0726072b3a05370327071207210))).map Grid.toRows)
private def box30328_31_gram417_run0 : Option (Grid 12) := box30328_31_gram417_run0Rows.map Grid.ofRows
private theorem box30328_31_gram417_run0_eq : (box30328_31_gram416_left.bind (run row30328Orientation.signs 32 0x80656583807385638653876263526052653263b882b6658386538253637265b086a082305320321063b853b7b0738073a8538753b3a0317086505320a8b753b780738753a6726572a3723172a0726072b3a05370327071207210)) = box30328_31_gram417_run0 := by decide +kernel

private def box30328_31_gram417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram417_run0.bind (run row30328Orientation.signs 13 0x80656583807385638653876263526052653263b882b665838653))).map Grid.toRows)
private def box30328_31_gram417_run32 : Option (Grid 12) := box30328_31_gram417_run32Rows.map Grid.ofRows
private theorem box30328_31_gram417_run32_eq : (box30328_31_gram417_run0.bind (run row30328Orientation.signs 13 0x80656583807385638653876263526052653263b882b665838653)) = box30328_31_gram417_run32 := by decide +kernel

private theorem box30328_31_gram417_run : box30328_31_gram416_left.bind (run row30328Orientation.signs 45 0x80656583807385638653876263526052653263b882b6658386538253637265b086a082305320321063b853b7b0738073a8538753b3a0317086505320a8b753b780738753a6726572a3723172a0726072b3a05370327071207210) = box30328_31_gram417_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x80656583807385638653876263526052653263b882b6658386538253637265b086a082305320321063b853b7b0738073a8538753b3a0317086505320a8b753b780738753a6726572a3723172a0726072b3a05370327071207210 box30328_31_gram417_run0_eq (box30328_31_gram417_run32_eq)

def box30328_31_gram417 : Tree 12 := .close 45 0x80656583807385638653876263526052653263b882b6658386538253637265b086a082305320321063b853b7b0738073a8538753b3a0317086505320a8b753b780738753a6726572a3723172a0726072b3a05370327071207210
private theorem box30328_31_gram417_checked : box30328_31_gram417.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram416_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram417_run (by decide +kernel)

private def box30328_31_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram416_right.bind (run row30328Orientation.signs 26 0x7063605263b865838653637265b05320321063b853b7b073b3a072a0317086507120807387536572a3723172a072607232707230))).map Grid.toRows)
private def box30328_31_gram418_run0 : Option (Grid 12) := box30328_31_gram418_run0Rows.map Grid.ofRows
private theorem box30328_31_gram418_run0_eq : (box30328_31_gram416_right.bind (run row30328Orientation.signs 26 0x7063605263b865838653637265b05320321063b853b7b073b3a072a0317086507120807387536572a3723172a072607232707230)) = box30328_31_gram418_run0 := by decide +kernel

private theorem box30328_31_gram418_run : box30328_31_gram416_right.bind (run row30328Orientation.signs 26 0x7063605263b865838653637265b05320321063b853b7b073b3a072a0317086507120807387536572a3723172a072607232707230) = box30328_31_gram418_run0 :=
  box30328_31_gram418_run0_eq

def box30328_31_gram418 : Tree 12 := .close 26 0x7063605263b865838653637265b05320321063b853b7b073b3a072a0317086507120807387536572a3723172a072607232707230
private theorem box30328_31_gram418_checked : box30328_31_gram418.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram416_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram418_run (by decide +kernel)

def box30328_31_gram416 : Tree 12 := .split 36 0x53b7a372b052b3a032a0b210b073a372a072b052b3a072a032a0b210b073a372a072b052a051b3a072a032a0b21071a5b073a372a172a072b052a051b3a032a0b21065a771a5ba75 0 7 (114460207341168) box30328_31_gram417 box30328_31_gram418
private theorem box30328_31_gram416_checked : box30328_31_gram416.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram414_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram416_run box30328_31_gram416_left_eq box30328_31_gram416_right_eq box30328_31_gram417_checked box30328_31_gram418_checked

def box30328_31_gram414 : Tree 12 := .split 66 0xb073a172b3a072a0b052a051b21071a5b073a372a172a072b3a072a032a071a5b073a372a072b052a051b3a072a032a0b210b073a372a172a072b052a051b3a072a032a0b21071a5b073a372a172a072a051b3a072a03270a372a172a072b052a05172a0b21071a5b073a17271a5b0a5a051a1207120b3a7a3726372a072327072507230 5 7 (-180163008995152) box30328_31_gram415 box30328_31_gram416
private theorem box30328_31_gram414_checked : box30328_31_gram414.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram404_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram414_run box30328_31_gram414_left_eq box30328_31_gram414_right_eq box30328_31_gram415_checked box30328_31_gram416_checked

def box30328_31_gram404 : Tree 12 := .split 1 0x2150 0 7 (108857933793623) box30328_31_gram405 box30328_31_gram414
theorem box30328_31_gram404_checked : box30328_31_gram404.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram403_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram404_run box30328_31_gram404_left_eq box30328_31_gram404_right_eq box30328_31_gram405_checked box30328_31_gram414_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
