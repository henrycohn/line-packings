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
private def box30328_19_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram327_left.bind (run row30328Orientation.signs 10 0xb0a772b571a5b2a0a1b5a0b5b2a5b0a5ba75b075))).map Grid.toRows)
private def box30328_19_gram328_run0 : Option (Grid 12) := box30328_19_gram328_run0Rows.map Grid.ofRows
private theorem box30328_19_gram328_run0_eq : (box30328_19_gram327_left.bind (run row30328Orientation.signs 10 0xb0a772b571a5b2a0a1b5a0b5b2a5b0a5ba75b075)) = box30328_19_gram328_run0 := by decide +kernel

private theorem box30328_19_gram328_run : box30328_19_gram327_left.bind (run row30328Orientation.signs 10 0xb0a772b571a5b2a0a1b5a0b5b2a5b0a5ba75b075) = box30328_19_gram328_run0 :=
  box30328_19_gram328_run0_eq

private def box30328_19_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram328_run0 0 0 0 5 (196005934596148) false).map Grid.toRows)
private def box30328_19_gram328_left : Option (Grid 12) := box30328_19_gram328_leftRows.map Grid.ofRows
private theorem box30328_19_gram328_left_eq : splitChild? row30328Orientation.signs box30328_19_gram328_run0 0 0 0 5 (196005934596148) false = box30328_19_gram328_left := by decide +kernel

private def box30328_19_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram328_run0 0 0 0 5 (196005934596148) true).map Grid.toRows)
private def box30328_19_gram328_right : Option (Grid 12) := box30328_19_gram328_rightRows.map Grid.ofRows
private theorem box30328_19_gram328_right_eq : splitChild? row30328Orientation.signs box30328_19_gram328_run0 0 0 0 5 (196005934596148) true = box30328_19_gram328_right := by decide +kernel

private def box30328_19_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram328_left.bind (run row30328Orientation.signs 29 0xa0b5b0a5b052a051a1b0b2a072b5a0b571a5b0a56372b052a051a1b0b2a03270721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b052b2a02150))).map Grid.toRows)
private def box30328_19_gram329_run0 : Option (Grid 12) := box30328_19_gram329_run0Rows.map Grid.ofRows
private theorem box30328_19_gram329_run0_eq : (box30328_19_gram328_left.bind (run row30328Orientation.signs 29 0xa0b5b0a5b052a051a1b0b2a072b5a0b571a5b0a56372b052a051a1b0b2a03270721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b052b2a02150)) = box30328_19_gram329_run0 := by decide +kernel

private theorem box30328_19_gram329_run : box30328_19_gram328_left.bind (run row30328Orientation.signs 29 0xa0b5b0a5b052a051a1b0b2a072b5a0b571a5b0a56372b052a051a1b0b2a03270721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b052b2a02150) = box30328_19_gram329_run0 :=
  box30328_19_gram329_run0_eq

private def box30328_19_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram329_run0 0 0 0 7 (81242858479228) false).map Grid.toRows)
private def box30328_19_gram329_left : Option (Grid 12) := box30328_19_gram329_leftRows.map Grid.ofRows
private theorem box30328_19_gram329_left_eq : splitChild? row30328Orientation.signs box30328_19_gram329_run0 0 0 0 7 (81242858479228) false = box30328_19_gram329_left := by decide +kernel

private def box30328_19_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram329_run0 0 0 0 7 (81242858479228) true).map Grid.toRows)
private def box30328_19_gram329_right : Option (Grid 12) := box30328_19_gram329_rightRows.map Grid.ofRows
private theorem box30328_19_gram329_right_eq : splitChild? row30328Orientation.signs box30328_19_gram329_run0 0 0 0 7 (81242858479228) true = box30328_19_gram329_right := by decide +kernel

private def box30328_19_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram329_left.bind (run row30328Orientation.signs 32 0x7086807676858765867380736073876360728732653272a06370827087608730652063b882b680b6a2b5b3a58673807387536072b052a051a1b0b2a072a06370b3105310321063b8a2b5b1a586738753a0726072b052b071a051a1b071b0b2a072a0b37063703170b310531063b8a2b5b1a5867387533172a0726072b052b071a051a1b071b0b2a072a0b37063703270b3105310a2b5b1a5a1723172a0726072b052b271b071a051a1b071b072a032707210))).map Grid.toRows)
private def box30328_19_gram330_run0 : Option (Grid 12) := box30328_19_gram330_run0Rows.map Grid.ofRows
private theorem box30328_19_gram330_run0_eq : (box30328_19_gram329_left.bind (run row30328Orientation.signs 32 0x7086807676858765867380736073876360728732653272a06370827087608730652063b882b680b6a2b5b3a58673807387536072b052a051a1b0b2a072a06370b3105310321063b8a2b5b1a586738753a0726072b052b071a051a1b071b0b2a072a0b37063703170b310531063b8a2b5b1a5867387533172a0726072b052b071a051a1b071b0b2a072a0b37063703270b3105310a2b5b1a5a1723172a0726072b052b271b071a051a1b071b072a032707210)) = box30328_19_gram330_run0 := by decide +kernel

private def box30328_19_gram330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram330_run0.bind (run row30328Orientation.signs 32 0x7086807676858765867380736073876360728732653272a06370827087608730652063b882b680b6a2b5b3a58673807387536072b052a051a1b0b2a072a06370b3105310321063b8a2b5b1a586738753a0726072b052b071a051a1b071b0b2a072a0b37063703170b310531063b8a2b5b1a5))).map Grid.toRows)
private def box30328_19_gram330_run32 : Option (Grid 12) := box30328_19_gram330_run32Rows.map Grid.ofRows
private theorem box30328_19_gram330_run32_eq : (box30328_19_gram330_run0.bind (run row30328Orientation.signs 32 0x7086807676858765867380736073876360728732653272a06370827087608730652063b882b680b6a2b5b3a58673807387536072b052a051a1b0b2a072a06370b3105310321063b8a2b5b1a586738753a0726072b052b071a051a1b071b0b2a072a0b37063703170b310531063b8a2b5b1a5)) = box30328_19_gram330_run32 := by decide +kernel

private def box30328_19_gram330_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram330_run32.bind (run row30328Orientation.signs 25 0x7086807676858765867380736073876360728732653272a06370827087608730652063b882b680b6a2b5b3a5867380738753))).map Grid.toRows)
private def box30328_19_gram330_run64 : Option (Grid 12) := box30328_19_gram330_run64Rows.map Grid.ofRows
private theorem box30328_19_gram330_run64_eq : (box30328_19_gram330_run32.bind (run row30328Orientation.signs 25 0x7086807676858765867380736073876360728732653272a06370827087608730652063b882b680b6a2b5b3a5867380738753)) = box30328_19_gram330_run64 := by decide +kernel

private theorem box30328_19_gram330_run : box30328_19_gram329_left.bind (run row30328Orientation.signs 89 0x7086807676858765867380736073876360728732653272a06370827087608730652063b882b680b6a2b5b3a58673807387536072b052a051a1b0b2a072a06370b3105310321063b8a2b5b1a586738753a0726072b052b071a051a1b071b0b2a072a0b37063703170b310531063b8a2b5b1a5867387533172a0726072b052b071a051a1b071b0b2a072a0b37063703270b3105310a2b5b1a5a1723172a0726072b052b271b071a051a1b071b072a032707210) = box30328_19_gram330_run64 :=
  run_from_eq row30328Orientation.signs 32 57 0x7086807676858765867380736073876360728732653272a06370827087608730652063b882b680b6a2b5b3a58673807387536072b052a051a1b0b2a072a06370b3105310321063b8a2b5b1a586738753a0726072b052b071a051a1b071b0b2a072a0b37063703170b310531063b8a2b5b1a5867387533172a0726072b052b071a051a1b071b0b2a072a0b37063703270b3105310a2b5b1a5a1723172a0726072b052b271b071a051a1b071b072a032707210 box30328_19_gram330_run0_eq (run_from_eq row30328Orientation.signs 32 25 0x7086807676858765867380736073876360728732653272a06370827087608730652063b882b680b6a2b5b3a58673807387536072b052a051a1b0b2a072a06370b3105310321063b8a2b5b1a586738753a0726072b052b071a051a1b071b0b2a072a0b37063703170b310531063b8a2b5b1a5 box30328_19_gram330_run32_eq (box30328_19_gram330_run64_eq))

def box30328_19_gram330 : Tree 12 := .close 89 0x7086807676858765867380736073876360728732653272a06370827087608730652063b882b680b6a2b5b3a58673807387536072b052a051a1b0b2a072a06370b3105310321063b8a2b5b1a586738753a0726072b052b071a051a1b071b0b2a072a0b37063703170b310531063b8a2b5b1a5867387533172a0726072b052b071a051a1b071b0b2a072a0b37063703270b3105310a2b5b1a5a1723172a0726072b052b271b071a051a1b071b072a032707210
private theorem box30328_19_gram330_checked : box30328_19_gram330.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram329_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram330_run (by decide +kernel)

private def box30328_19_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram329_right.bind (run row30328Orientation.signs 32 0x852082b68673807380528760873063b882b6b3a586738073875382538052b3105310321063b882b68253b052b2a082a08670637031708230a8b78073a8538753b3a2a372317260725370327072507150))).map Grid.toRows)
private def box30328_19_gram331_run0 : Option (Grid 12) := box30328_19_gram331_run0Rows.map Grid.ofRows
private theorem box30328_19_gram331_run0_eq : (box30328_19_gram329_right.bind (run row30328Orientation.signs 32 0x852082b68673807380528760873063b882b6b3a586738073875382538052b3105310321063b882b68253b052b2a082a08670637031708230a8b78073a8538753b3a2a372317260725370327072507150)) = box30328_19_gram331_run0 := by decide +kernel

private def box30328_19_gram331_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram331_run0.bind (run row30328Orientation.signs 8 0x852082b68673807380528760873063b8))).map Grid.toRows)
private def box30328_19_gram331_run32 : Option (Grid 12) := box30328_19_gram331_run32Rows.map Grid.ofRows
private theorem box30328_19_gram331_run32_eq : (box30328_19_gram331_run0.bind (run row30328Orientation.signs 8 0x852082b68673807380528760873063b8)) = box30328_19_gram331_run32 := by decide +kernel

private theorem box30328_19_gram331_run : box30328_19_gram329_right.bind (run row30328Orientation.signs 40 0x852082b68673807380528760873063b882b6b3a586738073875382538052b3105310321063b882b68253b052b2a082a08670637031708230a8b78073a8538753b3a2a372317260725370327072507150) = box30328_19_gram331_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x852082b68673807380528760873063b882b6b3a586738073875382538052b3105310321063b882b68253b052b2a082a08670637031708230a8b78073a8538753b3a2a372317260725370327072507150 box30328_19_gram331_run0_eq (box30328_19_gram331_run32_eq)

def box30328_19_gram331 : Tree 12 := .close 40 0x852082b68673807380528760873063b882b6b3a586738073875382538052b3105310321063b882b68253b052b2a082a08670637031708230a8b78073a8538753b3a2a372317260725370327072507150
private theorem box30328_19_gram331_checked : box30328_19_gram331.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram329_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram331_run (by decide +kernel)

def box30328_19_gram329 : Tree 12 := .split 29 0xa0b5b0a5b052a051a1b0b2a072b5a0b571a5b0a56372b052a051a1b0b2a03270721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b052b2a02150 0 7 (81242858479228) box30328_19_gram330 box30328_19_gram331
private theorem box30328_19_gram329_checked : box30328_19_gram329.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram328_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram329_run box30328_19_gram329_left_eq box30328_19_gram329_right_eq box30328_19_gram330_checked box30328_19_gram331_checked

private def box30328_19_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram328_right.bind (run row30328Orientation.signs 32 0x63b8b376865363b8865382a063b882b6b376867363b8b376867363b8b376867363b8b376867363b8a8b7b3a58073a8538753a0518670637065205310b3a7a0b5a372a17231726072b052327072b571a5807387536372a172b27153703270725071502150))).map Grid.toRows)
private def box30328_19_gram332_run0 : Option (Grid 12) := box30328_19_gram332_run0Rows.map Grid.ofRows
private theorem box30328_19_gram332_run0_eq : (box30328_19_gram328_right.bind (run row30328Orientation.signs 32 0x63b8b376865363b8865382a063b882b6b376867363b8b376867363b8b376867363b8b376867363b8a8b7b3a58073a8538753a0518670637065205310b3a7a0b5a372a17231726072b052327072b571a5807387536372a172b27153703270725071502150)) = box30328_19_gram332_run0 := by decide +kernel

private def box30328_19_gram332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram332_run0.bind (run row30328Orientation.signs 18 0x63b8b376865363b8865382a063b882b6b376867363b8b376867363b8b376867363b8b376))).map Grid.toRows)
private def box30328_19_gram332_run32 : Option (Grid 12) := box30328_19_gram332_run32Rows.map Grid.ofRows
private theorem box30328_19_gram332_run32_eq : (box30328_19_gram332_run0.bind (run row30328Orientation.signs 18 0x63b8b376865363b8865382a063b882b6b376867363b8b376867363b8b376867363b8b376)) = box30328_19_gram332_run32 := by decide +kernel

private theorem box30328_19_gram332_run : box30328_19_gram328_right.bind (run row30328Orientation.signs 50 0x63b8b376865363b8865382a063b882b6b376867363b8b376867363b8b376867363b8b376867363b8a8b7b3a58073a8538753a0518670637065205310b3a7a0b5a372a17231726072b052327072b571a5807387536372a172b27153703270725071502150) = box30328_19_gram332_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x63b8b376865363b8865382a063b882b6b376867363b8b376867363b8b376867363b8b376867363b8a8b7b3a58073a8538753a0518670637065205310b3a7a0b5a372a17231726072b052327072b571a5807387536372a172b27153703270725071502150 box30328_19_gram332_run0_eq (box30328_19_gram332_run32_eq)

private def box30328_19_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram332_run32 0 0 0 7 (81242858479228) false).map Grid.toRows)
private def box30328_19_gram332_left : Option (Grid 12) := box30328_19_gram332_leftRows.map Grid.ofRows
private theorem box30328_19_gram332_left_eq : splitChild? row30328Orientation.signs box30328_19_gram332_run32 0 0 0 7 (81242858479228) false = box30328_19_gram332_left := by decide +kernel

private def box30328_19_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_19_gram332_run32 0 0 0 7 (81242858479228) true).map Grid.toRows)
private def box30328_19_gram332_right : Option (Grid 12) := box30328_19_gram332_rightRows.map Grid.ofRows
private theorem box30328_19_gram332_right_eq : splitChild? row30328Orientation.signs box30328_19_gram332_run32 0 0 0 7 (81242858479228) true = box30328_19_gram332_right := by decide +kernel

private def box30328_19_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram332_left.bind (run row30328Orientation.signs 32 0x8730872082b67086768386738073875380528730531063b882b6b376867380526370317063b882b6b3a58073875386538253b3a26572a37231726072b2716370537032707250))).map Grid.toRows)
private def box30328_19_gram333_run0 : Option (Grid 12) := box30328_19_gram333_run0Rows.map Grid.ofRows
private theorem box30328_19_gram333_run0_eq : (box30328_19_gram332_left.bind (run row30328Orientation.signs 32 0x8730872082b67086768386738073875380528730531063b882b6b376867380526370317063b882b6b3a58073875386538253b3a26572a37231726072b2716370537032707250)) = box30328_19_gram333_run0 := by decide +kernel

private def box30328_19_gram333_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram333_run0.bind (run row30328Orientation.signs 3 0x8730872082b6))).map Grid.toRows)
private def box30328_19_gram333_run32 : Option (Grid 12) := box30328_19_gram333_run32Rows.map Grid.ofRows
private theorem box30328_19_gram333_run32_eq : (box30328_19_gram333_run0.bind (run row30328Orientation.signs 3 0x8730872082b6)) = box30328_19_gram333_run32 := by decide +kernel

private theorem box30328_19_gram333_run : box30328_19_gram332_left.bind (run row30328Orientation.signs 35 0x8730872082b67086768386738073875380528730531063b882b6b376867380526370317063b882b6b3a58073875386538253b3a26572a37231726072b2716370537032707250) = box30328_19_gram333_run32 :=
  run_from_eq row30328Orientation.signs 32 3 0x8730872082b67086768386738073875380528730531063b882b6b376867380526370317063b882b6b3a58073875386538253b3a26572a37231726072b2716370537032707250 box30328_19_gram333_run0_eq (box30328_19_gram333_run32_eq)

def box30328_19_gram333 : Tree 12 := .close 35 0x8730872082b67086768386738073875380528730531063b882b6b376867380526370317063b882b6b3a58073875386538253b3a26572a37231726072b2716370537032707250
private theorem box30328_19_gram333_checked : box30328_19_gram333.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram332_left = true :=
  Tree.checkToFrom_close_eq box30328_19_gram333_run (by decide +kernel)

private def box30328_19_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_19_gram332_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_19_gram334_run0 : Option (Grid 12) := box30328_19_gram334_run0Rows.map Grid.ofRows
private theorem box30328_19_gram334_run0_eq : (box30328_19_gram332_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_19_gram334_run0 := by decide +kernel

private theorem box30328_19_gram334_run : box30328_19_gram332_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_19_gram334_run0 :=
  box30328_19_gram334_run0_eq

def box30328_19_gram334 : Tree 12 := .close 1 0x7150
private theorem box30328_19_gram334_checked : box30328_19_gram334.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram332_right = true :=
  Tree.checkToFrom_close_eq box30328_19_gram334_run (by decide +kernel)

def box30328_19_gram332 : Tree 12 := .split 50 0x63b8b376865363b8865382a063b882b6b376867363b8b376867363b8b376867363b8b376867363b8a8b7b3a58073a8538753a0518670637065205310b3a7a0b5a372a17231726072b052327072b571a5807387536372a172b27153703270725071502150 0 7 (81242858479228) box30328_19_gram333 box30328_19_gram334
private theorem box30328_19_gram332_checked : box30328_19_gram332.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram328_right = true :=
  Tree.checkToFrom_split_eq box30328_19_gram332_run box30328_19_gram332_left_eq box30328_19_gram332_right_eq box30328_19_gram333_checked box30328_19_gram334_checked

def box30328_19_gram328 : Tree 12 := .split 10 0xb0a772b571a5b2a0a1b5a0b5b2a5b0a5ba75b075 0 5 (196005934596148) box30328_19_gram329 box30328_19_gram332
theorem box30328_19_gram328_checked : box30328_19_gram328.checkToFrom row30328Orientation.signs (fun _ => false) box30328_19_gram327_left = true :=
  Tree.checkToFrom_split_eq box30328_19_gram328_run box30328_19_gram328_left_eq box30328_19_gram328_right_eq box30328_19_gram329_checked box30328_19_gram332_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
