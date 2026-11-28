module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

/-! # Gram checks for row 30328 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_23_gram379_run : box30328_23_gram378_left.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram378_left :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram378_left

private def box30328_23_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram378_left 0 0 0 5 (185448702706801) false).map Grid.toRows)
private def box30328_23_gram379_left : Option (Grid 12) := box30328_23_gram379_leftRows.map Grid.ofRows
private theorem box30328_23_gram379_left_eq : splitChild? row30328Orientation.signs box30328_23_gram378_left 0 0 0 5 (185448702706801) false = box30328_23_gram379_left := by decide +kernel

private def box30328_23_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram378_left 0 0 0 5 (185448702706801) true).map Grid.toRows)
private def box30328_23_gram379_right : Option (Grid 12) := box30328_23_gram379_rightRows.map Grid.ofRows
private theorem box30328_23_gram379_right_eq : splitChild? row30328Orientation.signs box30328_23_gram378_left 0 0 0 5 (185448702706801) true = box30328_23_gram379_right := by decide +kernel

private theorem box30328_23_gram380_run : box30328_23_gram379_left.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram379_left :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram379_left

private def box30328_23_gram380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram379_left 0 0 0 7 (94359057447178) false).map Grid.toRows)
private def box30328_23_gram380_left : Option (Grid 12) := box30328_23_gram380_leftRows.map Grid.ofRows
private theorem box30328_23_gram380_left_eq : splitChild? row30328Orientation.signs box30328_23_gram379_left 0 0 0 7 (94359057447178) false = box30328_23_gram380_left := by decide +kernel

private def box30328_23_gram380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram379_left 0 0 0 7 (94359057447178) true).map Grid.toRows)
private def box30328_23_gram380_right : Option (Grid 12) := box30328_23_gram380_rightRows.map Grid.ofRows
private theorem box30328_23_gram380_right_eq : splitChild? row30328Orientation.signs box30328_23_gram379_left 0 0 0 7 (94359057447178) true = box30328_23_gram380_right := by decide +kernel

private theorem box30328_23_gram381_run : box30328_23_gram380_left.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram380_left :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram380_left

private def box30328_23_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram380_left 0 0 5 7 (-187456383755066) false).map Grid.toRows)
private def box30328_23_gram381_left : Option (Grid 12) := box30328_23_gram381_leftRows.map Grid.ofRows
private theorem box30328_23_gram381_left_eq : splitChild? row30328Orientation.signs box30328_23_gram380_left 0 0 5 7 (-187456383755066) false = box30328_23_gram381_left := by decide +kernel

private def box30328_23_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram380_left 0 0 5 7 (-187456383755066) true).map Grid.toRows)
private def box30328_23_gram381_right : Option (Grid 12) := box30328_23_gram381_rightRows.map Grid.ofRows
private theorem box30328_23_gram381_right_eq : splitChild? row30328Orientation.signs box30328_23_gram380_left 0 0 5 7 (-187456383755066) true = box30328_23_gram381_right := by decide +kernel

private def box30328_23_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram381_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_23_gram382_run0 : Option (Grid 12) := box30328_23_gram382_run0Rows.map Grid.ofRows
private theorem box30328_23_gram382_run0_eq : (box30328_23_gram381_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_23_gram382_run0 := by decide +kernel

private theorem box30328_23_gram382_run : box30328_23_gram381_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_23_gram382_run0 :=
  box30328_23_gram382_run0_eq

def box30328_23_gram382 : Tree 12 := .close 1 0x7150
private theorem box30328_23_gram382_checked : box30328_23_gram382.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram381_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram382_run (by decide +kernel)

private def box30328_23_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram381_right.bind (run row30328Orientation.signs 27 0x72b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75))).map Grid.toRows)
private def box30328_23_gram383_run0 : Option (Grid 12) := box30328_23_gram383_run0Rows.map Grid.ofRows
private theorem box30328_23_gram383_run0_eq : (box30328_23_gram381_right.bind (run row30328Orientation.signs 27 0x72b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75)) = box30328_23_gram383_run0 := by decide +kernel

private theorem box30328_23_gram383_run : box30328_23_gram381_right.bind (run row30328Orientation.signs 27 0x72b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75) = box30328_23_gram383_run0 :=
  box30328_23_gram383_run0_eq

private def box30328_23_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram383_run0 0 0 0 5 (174062497049348) false).map Grid.toRows)
private def box30328_23_gram383_left : Option (Grid 12) := box30328_23_gram383_leftRows.map Grid.ofRows
private theorem box30328_23_gram383_left_eq : splitChild? row30328Orientation.signs box30328_23_gram383_run0 0 0 0 5 (174062497049348) false = box30328_23_gram383_left := by decide +kernel

private def box30328_23_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram383_run0 0 0 0 5 (174062497049348) true).map Grid.toRows)
private def box30328_23_gram383_right : Option (Grid 12) := box30328_23_gram383_rightRows.map Grid.ofRows
private theorem box30328_23_gram383_right_eq : splitChild? row30328Orientation.signs box30328_23_gram383_run0 0 0 0 5 (174062497049348) true = box30328_23_gram383_right := by decide +kernel

private def box30328_23_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram383_left.bind (run row30328Orientation.signs 23 0x6072a051a1b072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a56372b052a051a1b0b2a0a0b5b0a5b052a05132702150))).map Grid.toRows)
private def box30328_23_gram384_run0 : Option (Grid 12) := box30328_23_gram384_run0Rows.map Grid.ofRows
private theorem box30328_23_gram384_run0_eq : (box30328_23_gram383_left.bind (run row30328Orientation.signs 23 0x6072a051a1b072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a56372b052a051a1b0b2a0a0b5b0a5b052a05132702150)) = box30328_23_gram384_run0 := by decide +kernel

private theorem box30328_23_gram384_run : box30328_23_gram383_left.bind (run row30328Orientation.signs 23 0x6072a051a1b072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a56372b052a051a1b0b2a0a0b5b0a5b052a05132702150) = box30328_23_gram384_run0 :=
  box30328_23_gram384_run0_eq

private def box30328_23_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram384_run0 0 0 0 7 (82972851789725) false).map Grid.toRows)
private def box30328_23_gram384_left : Option (Grid 12) := box30328_23_gram384_leftRows.map Grid.ofRows
private theorem box30328_23_gram384_left_eq : splitChild? row30328Orientation.signs box30328_23_gram384_run0 0 0 0 7 (82972851789725) false = box30328_23_gram384_left := by decide +kernel

private def box30328_23_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram384_run0 0 0 0 7 (82972851789725) true).map Grid.toRows)
private def box30328_23_gram384_right : Option (Grid 12) := box30328_23_gram384_rightRows.map Grid.ofRows
private theorem box30328_23_gram384_right_eq : splitChild? row30328Orientation.signs box30328_23_gram384_run0 0 0 0 7 (82972851789725) true = box30328_23_gram384_right := by decide +kernel

private def box30328_23_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram384_left.bind (run row30328Orientation.signs 32 0x852082b6b26565838073865382535382876280528532653272a06370321063b882b68653a2538253a372607265323170321063b853b7b3a586738273875371b072a0b3706370b310531031703172a0726072b052b271b071327071b072a0))).map Grid.toRows)
private def box30328_23_gram385_run0 : Option (Grid 12) := box30328_23_gram385_run0Rows.map Grid.ofRows
private theorem box30328_23_gram385_run0_eq : (box30328_23_gram384_left.bind (run row30328Orientation.signs 32 0x852082b6b26565838073865382535382876280528532653272a06370321063b882b68653a2538253a372607265323170321063b853b7b3a586738273875371b072a0b3706370b310531031703172a0726072b052b271b071327071b072a0)) = box30328_23_gram385_run0 := by decide +kernel

private def box30328_23_gram385_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram385_run0.bind (run row30328Orientation.signs 15 0x852082b6b26565838073865382535382876280528532653272a063703210))).map Grid.toRows)
private def box30328_23_gram385_run32 : Option (Grid 12) := box30328_23_gram385_run32Rows.map Grid.ofRows
private theorem box30328_23_gram385_run32_eq : (box30328_23_gram385_run0.bind (run row30328Orientation.signs 15 0x852082b6b26565838073865382535382876280528532653272a063703210)) = box30328_23_gram385_run32 := by decide +kernel

private theorem box30328_23_gram385_run : box30328_23_gram384_left.bind (run row30328Orientation.signs 47 0x852082b6b26565838073865382535382876280528532653272a06370321063b882b68653a2538253a372607265323170321063b853b7b3a586738273875371b072a0b3706370b310531031703172a0726072b052b271b071327071b072a0) = box30328_23_gram385_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x852082b6b26565838073865382535382876280528532653272a06370321063b882b68653a2538253a372607265323170321063b853b7b3a586738273875371b072a0b3706370b310531031703172a0726072b052b271b071327071b072a0 box30328_23_gram385_run0_eq (box30328_23_gram385_run32_eq)

def box30328_23_gram385 : Tree 12 := .close 47 0x852082b6b26565838073865382535382876280528532653272a06370321063b882b68653a2538253a372607265323170321063b853b7b3a586738273875371b072a0b3706370b310531031703172a0726072b052b271b071327071b072a0
private theorem box30328_23_gram385_checked : box30328_23_gram385.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram384_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram385_run (by decide +kernel)

private def box30328_23_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram384_right.bind (run row30328Orientation.signs 32 0x7086807676858765658380736073706386535382605287b0637082508730652063b865878276807360738052605287b08670b370873063b86587b38782768073805287b08670873082b680738672805287b0873082b680738672805287b0873082b68673805263b882b6867363b88673825382a0823063b8a8b786738073a8538753b3a0a370637053703270))).map Grid.toRows)
private def box30328_23_gram386_run0 : Option (Grid 12) := box30328_23_gram386_run0Rows.map Grid.ofRows
private theorem box30328_23_gram386_run0_eq : (box30328_23_gram384_right.bind (run row30328Orientation.signs 32 0x7086807676858765658380736073706386535382605287b0637082508730652063b865878276807360738052605287b08670b370873063b86587b38782768073805287b08670873082b680738672805287b0873082b680738672805287b0873082b68673805263b882b6867363b88673825382a0823063b8a8b786738073a8538753b3a0a370637053703270)) = box30328_23_gram386_run0 := by decide +kernel

private def box30328_23_gram386_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram386_run0.bind (run row30328Orientation.signs 32 0x7086807676858765658380736073706386535382605287b0637082508730652063b865878276807360738052605287b08670b370873063b86587b38782768073805287b08670873082b68073))).map Grid.toRows)
private def box30328_23_gram386_run32 : Option (Grid 12) := box30328_23_gram386_run32Rows.map Grid.ofRows
private theorem box30328_23_gram386_run32_eq : (box30328_23_gram386_run0.bind (run row30328Orientation.signs 32 0x7086807676858765658380736073706386535382605287b0637082508730652063b865878276807360738052605287b08670b370873063b86587b38782768073805287b08670873082b68073)) = box30328_23_gram386_run32 := by decide +kernel

private def box30328_23_gram386_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram386_run32.bind (run row30328Orientation.signs 6 0x708680767685876565838073))).map Grid.toRows)
private def box30328_23_gram386_run64 : Option (Grid 12) := box30328_23_gram386_run64Rows.map Grid.ofRows
private theorem box30328_23_gram386_run64_eq : (box30328_23_gram386_run32.bind (run row30328Orientation.signs 6 0x708680767685876565838073)) = box30328_23_gram386_run64 := by decide +kernel

private theorem box30328_23_gram386_run : box30328_23_gram384_right.bind (run row30328Orientation.signs 70 0x7086807676858765658380736073706386535382605287b0637082508730652063b865878276807360738052605287b08670b370873063b86587b38782768073805287b08670873082b680738672805287b0873082b680738672805287b0873082b68673805263b882b6867363b88673825382a0823063b8a8b786738073a8538753b3a0a370637053703270) = box30328_23_gram386_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0x7086807676858765658380736073706386535382605287b0637082508730652063b865878276807360738052605287b08670b370873063b86587b38782768073805287b08670873082b680738672805287b0873082b680738672805287b0873082b68673805263b882b6867363b88673825382a0823063b8a8b786738073a8538753b3a0a370637053703270 box30328_23_gram386_run0_eq (run_from_eq row30328Orientation.signs 32 6 0x7086807676858765658380736073706386535382605287b0637082508730652063b865878276807360738052605287b08670b370873063b86587b38782768073805287b08670873082b68073 box30328_23_gram386_run32_eq (box30328_23_gram386_run64_eq))

def box30328_23_gram386 : Tree 12 := .close 70 0x7086807676858765658380736073706386535382605287b0637082508730652063b865878276807360738052605287b08670b370873063b86587b38782768073805287b08670873082b680738672805287b0873082b680738672805287b0873082b68673805263b882b6867363b88673825382a0823063b8a8b786738073a8538753b3a0a370637053703270
private theorem box30328_23_gram386_checked : box30328_23_gram386.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram384_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram386_run (by decide +kernel)

def box30328_23_gram384 : Tree 12 := .split 23 0x6072a051a1b072a0a0b5b0a5b052a051a1b0b2a0a0b5b0a56372b052a051a1b0b2a0a0b5b0a5b052a05132702150 0 7 (82972851789725) box30328_23_gram385 box30328_23_gram386
private theorem box30328_23_gram384_checked : box30328_23_gram384.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram383_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram384_run box30328_23_gram384_left_eq box30328_23_gram384_right_eq box30328_23_gram385_checked box30328_23_gram386_checked

private def box30328_23_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram383_right.bind (run row30328Orientation.signs 29 0xb0a5b052a051ba21a1b0b2a0a8b7a0b5b0a5b052a051a1b0b2a0a0b5b0a582738073a853875363726072b052b271a05153703270725071502150))).map Grid.toRows)
private def box30328_23_gram387_run0 : Option (Grid 12) := box30328_23_gram387_run0Rows.map Grid.ofRows
private theorem box30328_23_gram387_run0_eq : (box30328_23_gram383_right.bind (run row30328Orientation.signs 29 0xb0a5b052a051ba21a1b0b2a0a8b7a0b5b0a5b052a051a1b0b2a0a0b5b0a582738073a853875363726072b052b271a05153703270725071502150)) = box30328_23_gram387_run0 := by decide +kernel

private theorem box30328_23_gram387_run : box30328_23_gram383_right.bind (run row30328Orientation.signs 29 0xb0a5b052a051ba21a1b0b2a0a8b7a0b5b0a5b052a051a1b0b2a0a0b5b0a582738073a853875363726072b052b271a05153703270725071502150) = box30328_23_gram387_run0 :=
  box30328_23_gram387_run0_eq

private def box30328_23_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram387_run0 0 0 0 7 (82972851789725) false).map Grid.toRows)
private def box30328_23_gram387_left : Option (Grid 12) := box30328_23_gram387_leftRows.map Grid.ofRows
private theorem box30328_23_gram387_left_eq : splitChild? row30328Orientation.signs box30328_23_gram387_run0 0 0 0 7 (82972851789725) false = box30328_23_gram387_left := by decide +kernel

private def box30328_23_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram387_run0 0 0 0 7 (82972851789725) true).map Grid.toRows)
private def box30328_23_gram387_right : Option (Grid 12) := box30328_23_gram387_rightRows.map Grid.ofRows
private theorem box30328_23_gram387_right_eq : splitChild? row30328Orientation.signs box30328_23_gram387_run0 0 0 0 7 (82972851789725) true = box30328_23_gram387_right := by decide +kernel

private def box30328_23_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram387_left.bind (run row30328Orientation.signs 32 0x508250628052853232707260763063b8658782b6328580736073875386538253538285326532873063b882b6b3a586738073875382538052b3708730b3105310321063b882b6b0a586538672b352b0528052a051a1b0b2a0b370637031706520312063b882b6a0b5b0a5867380738753825365726072b352b052a051a1b0b2a082a0b37063705370327072507150))).map Grid.toRows)
private def box30328_23_gram388_run0 : Option (Grid 12) := box30328_23_gram388_run0Rows.map Grid.ofRows
private theorem box30328_23_gram388_run0_eq : (box30328_23_gram387_left.bind (run row30328Orientation.signs 32 0x508250628052853232707260763063b8658782b6328580736073875386538253538285326532873063b882b6b3a586738073875382538052b3708730b3105310321063b882b6b0a586538672b352b0528052a051a1b0b2a0b370637031706520312063b882b6a0b5b0a5867380738753825365726072b352b052a051a1b0b2a082a0b37063705370327072507150)) = box30328_23_gram388_run0 := by decide +kernel

private def box30328_23_gram388_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram388_run0.bind (run row30328Orientation.signs 32 0x508250628052853232707260763063b8658782b6328580736073875386538253538285326532873063b882b6b3a586738073875382538052b3708730b3105310321063b882b6b0a586538672b352))).map Grid.toRows)
private def box30328_23_gram388_run32 : Option (Grid 12) := box30328_23_gram388_run32Rows.map Grid.ofRows
private theorem box30328_23_gram388_run32_eq : (box30328_23_gram388_run0.bind (run row30328Orientation.signs 32 0x508250628052853232707260763063b8658782b6328580736073875386538253538285326532873063b882b6b3a586738073875382538052b3708730b3105310321063b882b6b0a586538672b352)) = box30328_23_gram388_run32 := by decide +kernel

private def box30328_23_gram388_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram388_run32.bind (run row30328Orientation.signs 7 0x5082506280528532327072607630))).map Grid.toRows)
private def box30328_23_gram388_run64 : Option (Grid 12) := box30328_23_gram388_run64Rows.map Grid.ofRows
private theorem box30328_23_gram388_run64_eq : (box30328_23_gram388_run32.bind (run row30328Orientation.signs 7 0x5082506280528532327072607630)) = box30328_23_gram388_run64 := by decide +kernel

private theorem box30328_23_gram388_run : box30328_23_gram387_left.bind (run row30328Orientation.signs 71 0x508250628052853232707260763063b8658782b6328580736073875386538253538285326532873063b882b6b3a586738073875382538052b3708730b3105310321063b882b6b0a586538672b352b0528052a051a1b0b2a0b370637031706520312063b882b6a0b5b0a5867380738753825365726072b352b052a051a1b0b2a082a0b37063705370327072507150) = box30328_23_gram388_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x508250628052853232707260763063b8658782b6328580736073875386538253538285326532873063b882b6b3a586738073875382538052b3708730b3105310321063b882b6b0a586538672b352b0528052a051a1b0b2a0b370637031706520312063b882b6a0b5b0a5867380738753825365726072b352b052a051a1b0b2a082a0b37063705370327072507150 box30328_23_gram388_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x508250628052853232707260763063b8658782b6328580736073875386538253538285326532873063b882b6b3a586738073875382538052b3708730b3105310321063b882b6b0a586538672b352 box30328_23_gram388_run32_eq (box30328_23_gram388_run64_eq))

def box30328_23_gram388 : Tree 12 := .close 71 0x508250628052853232707260763063b8658782b6328580736073875386538253538285326532873063b882b6b3a586738073875382538052b3708730b3105310321063b882b6b0a586538672b352b0528052a051a1b0b2a0b370637031706520312063b882b6a0b5b0a5867380738753825365726072b352b052a051a1b0b2a082a0b37063705370327072507150
private theorem box30328_23_gram388_checked : box30328_23_gram388.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram387_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram388_run (by decide +kernel)

private def box30328_23_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram387_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_23_gram389_run0 : Option (Grid 12) := box30328_23_gram389_run0Rows.map Grid.ofRows
private theorem box30328_23_gram389_run0_eq : (box30328_23_gram387_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_23_gram389_run0 := by decide +kernel

private theorem box30328_23_gram389_run : box30328_23_gram387_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_23_gram389_run0 :=
  box30328_23_gram389_run0_eq

def box30328_23_gram389 : Tree 12 := .close 1 0x7150
private theorem box30328_23_gram389_checked : box30328_23_gram389.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram387_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram389_run (by decide +kernel)

def box30328_23_gram387 : Tree 12 := .split 29 0xb0a5b052a051ba21a1b0b2a0a8b7a0b5b0a5b052a051a1b0b2a0a0b5b0a582738073a853875363726072b052b271a05153703270725071502150 0 7 (82972851789725) box30328_23_gram388 box30328_23_gram389
private theorem box30328_23_gram387_checked : box30328_23_gram387.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram383_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram387_run box30328_23_gram387_left_eq box30328_23_gram387_right_eq box30328_23_gram388_checked box30328_23_gram389_checked

def box30328_23_gram383 : Tree 12 := .split 27 0x72b571a5a1b0b2a0a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b5b2a5ba75 0 5 (174062497049348) box30328_23_gram384 box30328_23_gram387
private theorem box30328_23_gram383_checked : box30328_23_gram383.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram381_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram383_run box30328_23_gram383_left_eq box30328_23_gram383_right_eq box30328_23_gram384_checked box30328_23_gram387_checked

def box30328_23_gram381 : Tree 12 := .split 0 0x0 5 7 (-187456383755066) box30328_23_gram382 box30328_23_gram383
private theorem box30328_23_gram381_checked : box30328_23_gram381.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram380_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram381_run box30328_23_gram381_left_eq box30328_23_gram381_right_eq box30328_23_gram382_checked box30328_23_gram383_checked

private def box30328_23_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram380_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_23_gram390_run0 : Option (Grid 12) := box30328_23_gram390_run0Rows.map Grid.ofRows
private theorem box30328_23_gram390_run0_eq : (box30328_23_gram380_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_23_gram390_run0 := by decide +kernel

private theorem box30328_23_gram390_run : box30328_23_gram380_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_23_gram390_run0 :=
  box30328_23_gram390_run0_eq

def box30328_23_gram390 : Tree 12 := .close 1 0x7150
private theorem box30328_23_gram390_checked : box30328_23_gram390.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram380_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram390_run (by decide +kernel)

def box30328_23_gram380 : Tree 12 := .split 0 0x0 0 7 (94359057447178) box30328_23_gram381 box30328_23_gram390
private theorem box30328_23_gram380_checked : box30328_23_gram380.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram379_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram380_run box30328_23_gram380_left_eq box30328_23_gram380_right_eq box30328_23_gram381_checked box30328_23_gram390_checked

private def box30328_23_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram379_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_23_gram391_run0 : Option (Grid 12) := box30328_23_gram391_run0Rows.map Grid.ofRows
private theorem box30328_23_gram391_run0_eq : (box30328_23_gram379_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_23_gram391_run0 := by decide +kernel

private theorem box30328_23_gram391_run : box30328_23_gram379_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_23_gram391_run0 :=
  box30328_23_gram391_run0_eq

def box30328_23_gram391 : Tree 12 := .close 1 0x7150
private theorem box30328_23_gram391_checked : box30328_23_gram391.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram379_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram391_run (by decide +kernel)

def box30328_23_gram379 : Tree 12 := .split 0 0x0 0 5 (185448702706801) box30328_23_gram380 box30328_23_gram391
theorem box30328_23_gram379_checked : box30328_23_gram379.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram378_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram379_run box30328_23_gram379_left_eq box30328_23_gram379_right_eq box30328_23_gram380_checked box30328_23_gram391_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
