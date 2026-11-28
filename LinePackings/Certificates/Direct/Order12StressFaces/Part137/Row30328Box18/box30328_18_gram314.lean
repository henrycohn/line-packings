module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

/-! # Gram checks for row 30328 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_18_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram313_left.bind (run row30328Orientation.signs 10 0xb0a772b571a5b2a0a1b5a0b5b2a5b0a5ba75b075))).map Grid.toRows)
private def box30328_18_gram314_run0 : Option (Grid 12) := box30328_18_gram314_run0Rows.map Grid.ofRows
private theorem box30328_18_gram314_run0_eq : (box30328_18_gram313_left.bind (run row30328Orientation.signs 10 0xb0a772b571a5b2a0a1b5a0b5b2a5b0a5ba75b075)) = box30328_18_gram314_run0 := by decide +kernel

private theorem box30328_18_gram314_run : box30328_18_gram313_left.bind (run row30328Orientation.signs 10 0xb0a772b571a5b2a0a1b5a0b5b2a5b0a5ba75b075) = box30328_18_gram314_run0 :=
  box30328_18_gram314_run0_eq

private def box30328_18_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram314_run0 0 0 0 5 (195798766917345) false).map Grid.toRows)
private def box30328_18_gram314_left : Option (Grid 12) := box30328_18_gram314_leftRows.map Grid.ofRows
private theorem box30328_18_gram314_left_eq : splitChild? row30328Orientation.signs box30328_18_gram314_run0 0 0 0 5 (195798766917345) false = box30328_18_gram314_left := by decide +kernel

private def box30328_18_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram314_run0 0 0 0 5 (195798766917345) true).map Grid.toRows)
private def box30328_18_gram314_right : Option (Grid 12) := box30328_18_gram314_rightRows.map Grid.ofRows
private theorem box30328_18_gram314_right_eq : splitChild? row30328Orientation.signs box30328_18_gram314_run0 0 0 0 5 (195798766917345) true = box30328_18_gram314_right := by decide +kernel

private def box30328_18_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram314_left.bind (run row30328Orientation.signs 32 0xa2b5a0b5b1a5b0a5b052a051a1b0b2a0a2b5a0b5b1a5b052a051a1b0b2a0a2b5a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072b5a0b571a5b0a56372b052a051a1b0b2a03270721072b5a0b571a5b052a051a1b0b2a0a0b5b052b2a02150))).map Grid.toRows)
private def box30328_18_gram315_run0 : Option (Grid 12) := box30328_18_gram315_run0Rows.map Grid.ofRows
private theorem box30328_18_gram315_run0_eq : (box30328_18_gram314_left.bind (run row30328Orientation.signs 32 0xa2b5a0b5b1a5b0a5b052a051a1b0b2a0a2b5a0b5b1a5b052a051a1b0b2a0a2b5a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072b5a0b571a5b0a56372b052a051a1b0b2a03270721072b5a0b571a5b052a051a1b0b2a0a0b5b052b2a02150)) = box30328_18_gram315_run0 := by decide +kernel

private def box30328_18_gram315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram315_run0.bind (run row30328Orientation.signs 22 0xa2b5a0b5b1a5b0a5b052a051a1b0b2a0a2b5a0b5b1a5b052a051a1b0b2a0a2b5a0b5b0a5b052a051a1b0b2a0))).map Grid.toRows)
private def box30328_18_gram315_run32 : Option (Grid 12) := box30328_18_gram315_run32Rows.map Grid.ofRows
private theorem box30328_18_gram315_run32_eq : (box30328_18_gram315_run0.bind (run row30328Orientation.signs 22 0xa2b5a0b5b1a5b0a5b052a051a1b0b2a0a2b5a0b5b1a5b052a051a1b0b2a0a2b5a0b5b0a5b052a051a1b0b2a0)) = box30328_18_gram315_run32 := by decide +kernel

private theorem box30328_18_gram315_run : box30328_18_gram314_left.bind (run row30328Orientation.signs 54 0xa2b5a0b5b1a5b0a5b052a051a1b0b2a0a2b5a0b5b1a5b052a051a1b0b2a0a2b5a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072b5a0b571a5b0a56372b052a051a1b0b2a03270721072b5a0b571a5b052a051a1b0b2a0a0b5b052b2a02150) = box30328_18_gram315_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0xa2b5a0b5b1a5b0a5b052a051a1b0b2a0a2b5a0b5b1a5b052a051a1b0b2a0a2b5a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072b5a0b571a5b0a56372b052a051a1b0b2a03270721072b5a0b571a5b052a051a1b0b2a0a0b5b052b2a02150 box30328_18_gram315_run0_eq (box30328_18_gram315_run32_eq)

private def box30328_18_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram315_run32 0 0 0 7 (80811193547057) false).map Grid.toRows)
private def box30328_18_gram315_left : Option (Grid 12) := box30328_18_gram315_leftRows.map Grid.ofRows
private theorem box30328_18_gram315_left_eq : splitChild? row30328Orientation.signs box30328_18_gram315_run32 0 0 0 7 (80811193547057) false = box30328_18_gram315_left := by decide +kernel

private def box30328_18_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram315_run32 0 0 0 7 (80811193547057) true).map Grid.toRows)
private def box30328_18_gram315_right : Option (Grid 12) := box30328_18_gram315_rightRows.map Grid.ofRows
private theorem box30328_18_gram315_right_eq : splitChild? row30328Orientation.signs box30328_18_gram315_run32 0 0 0 7 (80811193547057) true = box30328_18_gram315_right := by decide +kernel

private def box30328_18_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram315_left.bind (run row30328Orientation.signs 32 0x8076768587658673807360738763657260728732653272a06370876087307630652063b882b680b6a2b5b3a58673807387536072b052b071a051a1b0b2a072a06370b3105310321063b8a2b5b1a586738753a0726072b052b071a051a1b071b0b2a072a0b37063703170b3105310a2b5b1a5a1723172a0726072b052b271b071a051a1b071b072a032707210))).map Grid.toRows)
private def box30328_18_gram316_run0 : Option (Grid 12) := box30328_18_gram316_run0Rows.map Grid.ofRows
private theorem box30328_18_gram316_run0_eq : (box30328_18_gram315_left.bind (run row30328Orientation.signs 32 0x8076768587658673807360738763657260728732653272a06370876087307630652063b882b680b6a2b5b3a58673807387536072b052b071a051a1b0b2a072a06370b3105310321063b8a2b5b1a586738753a0726072b052b071a051a1b071b0b2a072a0b37063703170b3105310a2b5b1a5a1723172a0726072b052b271b071a051a1b071b072a032707210)) = box30328_18_gram316_run0 := by decide +kernel

private def box30328_18_gram316_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram316_run0.bind (run row30328Orientation.signs 32 0x8076768587658673807360738763657260728732653272a06370876087307630652063b882b680b6a2b5b3a58673807387536072b052b071a051a1b0b2a072a06370b3105310321063b8a2b5))).map Grid.toRows)
private def box30328_18_gram316_run32 : Option (Grid 12) := box30328_18_gram316_run32Rows.map Grid.ofRows
private theorem box30328_18_gram316_run32_eq : (box30328_18_gram316_run0.bind (run row30328Orientation.signs 32 0x8076768587658673807360738763657260728732653272a06370876087307630652063b882b680b6a2b5b3a58673807387536072b052b071a051a1b0b2a072a06370b3105310321063b8a2b5)) = box30328_18_gram316_run32 := by decide +kernel

private def box30328_18_gram316_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram316_run32.bind (run row30328Orientation.signs 6 0x807676858765867380736073))).map Grid.toRows)
private def box30328_18_gram316_run64 : Option (Grid 12) := box30328_18_gram316_run64Rows.map Grid.ofRows
private theorem box30328_18_gram316_run64_eq : (box30328_18_gram316_run32.bind (run row30328Orientation.signs 6 0x807676858765867380736073)) = box30328_18_gram316_run64 := by decide +kernel

private theorem box30328_18_gram316_run : box30328_18_gram315_left.bind (run row30328Orientation.signs 70 0x8076768587658673807360738763657260728732653272a06370876087307630652063b882b680b6a2b5b3a58673807387536072b052b071a051a1b0b2a072a06370b3105310321063b8a2b5b1a586738753a0726072b052b071a051a1b071b0b2a072a0b37063703170b3105310a2b5b1a5a1723172a0726072b052b271b071a051a1b071b072a032707210) = box30328_18_gram316_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0x8076768587658673807360738763657260728732653272a06370876087307630652063b882b680b6a2b5b3a58673807387536072b052b071a051a1b0b2a072a06370b3105310321063b8a2b5b1a586738753a0726072b052b071a051a1b071b0b2a072a0b37063703170b3105310a2b5b1a5a1723172a0726072b052b271b071a051a1b071b072a032707210 box30328_18_gram316_run0_eq (run_from_eq row30328Orientation.signs 32 6 0x8076768587658673807360738763657260728732653272a06370876087307630652063b882b680b6a2b5b3a58673807387536072b052b071a051a1b0b2a072a06370b3105310321063b8a2b5 box30328_18_gram316_run32_eq (box30328_18_gram316_run64_eq))

def box30328_18_gram316 : Tree 12 := .close 70 0x8076768587658673807360738763657260728732653272a06370876087307630652063b882b680b6a2b5b3a58673807387536072b052b071a051a1b0b2a072a06370b3105310321063b8a2b5b1a586738753a0726072b052b071a051a1b071b0b2a072a0b37063703170b3105310a2b5b1a5a1723172a0726072b052b271b071a051a1b071b072a032707210
private theorem box30328_18_gram316_checked : box30328_18_gram316.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram315_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram316_run (by decide +kernel)

private def box30328_18_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram315_right.bind (run row30328Orientation.signs 32 0x65206587607360526532873063b86587b3878073805287b08670873082b68073805287b08670873082b6b0a5867380738253805287b082a0873063b8a8b782b6b376a2b5a0b586738073b0528052a05187b0a1b0b2a082a0873063b882b6b376a2b5a0b5b1a5b0a58673b0528052a051a1b0b2a082a063b882b6a2b5a0b5b1a58673b0528052a051a1b0b2a082a0b31063b882b6a2b5a0b5b1a5b0a5b052a051a1b0b2a08670637082306520b310a8b7a2b5a0b5b3a5b1a5b0a58073a8538753a37231726072b052a051a1b0b2a05370327072507150))).map Grid.toRows)
private def box30328_18_gram317_run0 : Option (Grid 12) := box30328_18_gram317_run0Rows.map Grid.ofRows
private theorem box30328_18_gram317_run0_eq : (box30328_18_gram315_right.bind (run row30328Orientation.signs 32 0x65206587607360526532873063b86587b3878073805287b08670873082b68073805287b08670873082b6b0a5867380738253805287b082a0873063b8a8b782b6b376a2b5a0b586738073b0528052a05187b0a1b0b2a082a0873063b882b6b376a2b5a0b5b1a5b0a58673b0528052a051a1b0b2a082a063b882b6a2b5a0b5b1a58673b0528052a051a1b0b2a082a0b31063b882b6a2b5a0b5b1a5b0a5b052a051a1b0b2a08670637082306520b310a8b7a2b5a0b5b3a5b1a5b0a58073a8538753a37231726072b052a051a1b0b2a05370327072507150)) = box30328_18_gram317_run0 := by decide +kernel

private def box30328_18_gram317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram317_run0.bind (run row30328Orientation.signs 32 0x65206587607360526532873063b86587b3878073805287b08670873082b68073805287b08670873082b6b0a5867380738253805287b082a0873063b8a8b782b6b376a2b5a0b586738073b0528052a05187b0a1b0b2a082a0873063b882b6b376a2b5a0b5b1a5b0a58673b0528052a051a1b0b2a082a063b882b6a2b5a0b5b1a58673b0528052a051a1b0b2a082a0b31063b882b6a2b5))).map Grid.toRows)
private def box30328_18_gram317_run32 : Option (Grid 12) := box30328_18_gram317_run32Rows.map Grid.ofRows
private theorem box30328_18_gram317_run32_eq : (box30328_18_gram317_run0.bind (run row30328Orientation.signs 32 0x65206587607360526532873063b86587b3878073805287b08670873082b68073805287b08670873082b6b0a5867380738253805287b082a0873063b8a8b782b6b376a2b5a0b586738073b0528052a05187b0a1b0b2a082a0873063b882b6b376a2b5a0b5b1a5b0a58673b0528052a051a1b0b2a082a063b882b6a2b5a0b5b1a58673b0528052a051a1b0b2a082a0b31063b882b6a2b5)) = box30328_18_gram317_run32 := by decide +kernel

private def box30328_18_gram317_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram317_run32.bind (run row30328Orientation.signs 32 0x65206587607360526532873063b86587b3878073805287b08670873082b68073805287b08670873082b6b0a5867380738253805287b082a0873063b8a8b782b6b376a2b5a0b586738073b0528052a05187b0a1b0b2a0))).map Grid.toRows)
private def box30328_18_gram317_run64 : Option (Grid 12) := box30328_18_gram317_run64Rows.map Grid.ofRows
private theorem box30328_18_gram317_run64_eq : (box30328_18_gram317_run32.bind (run row30328Orientation.signs 32 0x65206587607360526532873063b86587b3878073805287b08670873082b68073805287b08670873082b6b0a5867380738253805287b082a0873063b8a8b782b6b376a2b5a0b586738073b0528052a05187b0a1b0b2a0)) = box30328_18_gram317_run64 := by decide +kernel

private def box30328_18_gram317_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram317_run64.bind (run row30328Orientation.signs 11 0x65206587607360526532873063b86587b38780738052))).map Grid.toRows)
private def box30328_18_gram317_run96 : Option (Grid 12) := box30328_18_gram317_run96Rows.map Grid.ofRows
private theorem box30328_18_gram317_run96_eq : (box30328_18_gram317_run64.bind (run row30328Orientation.signs 11 0x65206587607360526532873063b86587b38780738052)) = box30328_18_gram317_run96 := by decide +kernel

private theorem box30328_18_gram317_run : box30328_18_gram315_right.bind (run row30328Orientation.signs 107 0x65206587607360526532873063b86587b3878073805287b08670873082b68073805287b08670873082b6b0a5867380738253805287b082a0873063b8a8b782b6b376a2b5a0b586738073b0528052a05187b0a1b0b2a082a0873063b882b6b376a2b5a0b5b1a5b0a58673b0528052a051a1b0b2a082a063b882b6a2b5a0b5b1a58673b0528052a051a1b0b2a082a0b31063b882b6a2b5a0b5b1a5b0a5b052a051a1b0b2a08670637082306520b310a8b7a2b5a0b5b3a5b1a5b0a58073a8538753a37231726072b052a051a1b0b2a05370327072507150) = box30328_18_gram317_run96 :=
  run_from_eq row30328Orientation.signs 32 75 0x65206587607360526532873063b86587b3878073805287b08670873082b68073805287b08670873082b6b0a5867380738253805287b082a0873063b8a8b782b6b376a2b5a0b586738073b0528052a05187b0a1b0b2a082a0873063b882b6b376a2b5a0b5b1a5b0a58673b0528052a051a1b0b2a082a063b882b6a2b5a0b5b1a58673b0528052a051a1b0b2a082a0b31063b882b6a2b5a0b5b1a5b0a5b052a051a1b0b2a08670637082306520b310a8b7a2b5a0b5b3a5b1a5b0a58073a8538753a37231726072b052a051a1b0b2a05370327072507150 box30328_18_gram317_run0_eq (run_from_eq row30328Orientation.signs 32 43 0x65206587607360526532873063b86587b3878073805287b08670873082b68073805287b08670873082b6b0a5867380738253805287b082a0873063b8a8b782b6b376a2b5a0b586738073b0528052a05187b0a1b0b2a082a0873063b882b6b376a2b5a0b5b1a5b0a58673b0528052a051a1b0b2a082a063b882b6a2b5a0b5b1a58673b0528052a051a1b0b2a082a0b31063b882b6a2b5 box30328_18_gram317_run32_eq (run_from_eq row30328Orientation.signs 32 11 0x65206587607360526532873063b86587b3878073805287b08670873082b68073805287b08670873082b6b0a5867380738253805287b082a0873063b8a8b782b6b376a2b5a0b586738073b0528052a05187b0a1b0b2a0 box30328_18_gram317_run64_eq (box30328_18_gram317_run96_eq)))

def box30328_18_gram317 : Tree 12 := .close 107 0x65206587607360526532873063b86587b3878073805287b08670873082b68073805287b08670873082b6b0a5867380738253805287b082a0873063b8a8b782b6b376a2b5a0b586738073b0528052a05187b0a1b0b2a082a0873063b882b6b376a2b5a0b5b1a5b0a58673b0528052a051a1b0b2a082a063b882b6a2b5a0b5b1a58673b0528052a051a1b0b2a082a0b31063b882b6a2b5a0b5b1a5b0a5b052a051a1b0b2a08670637082306520b310a8b7a2b5a0b5b3a5b1a5b0a58073a8538753a37231726072b052a051a1b0b2a05370327072507150
private theorem box30328_18_gram317_checked : box30328_18_gram317.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram315_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram317_run (by decide +kernel)

def box30328_18_gram315 : Tree 12 := .split 54 0xa2b5a0b5b1a5b0a5b052a051a1b0b2a0a2b5a0b5b1a5b052a051a1b0b2a0a2b5a0b5b0a5b052a051a1b0b2a0b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a072b5a0b571a5b0a56372b052a051a1b0b2a03270721072b5a0b571a5b052a051a1b0b2a0a0b5b052b2a02150 0 7 (80811193547057) box30328_18_gram316 box30328_18_gram317
private theorem box30328_18_gram315_checked : box30328_18_gram315.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram314_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram315_run box30328_18_gram315_left_eq box30328_18_gram315_right_eq box30328_18_gram316_checked box30328_18_gram317_checked

private def box30328_18_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram314_right.bind (run row30328Orientation.signs 32 0x63b8b376867363b8b376867363b8867363b8b376867363b8b376867363b8867363b8b3768670b3a58073875363706520531031726072327072b571a56372a172b27153703270725071502150))).map Grid.toRows)
private def box30328_18_gram318_run0 : Option (Grid 12) := box30328_18_gram318_run0Rows.map Grid.ofRows
private theorem box30328_18_gram318_run0_eq : (box30328_18_gram314_right.bind (run row30328Orientation.signs 32 0x63b8b376867363b8b376867363b8867363b8b376867363b8b376867363b8867363b8b3768670b3a58073875363706520531031726072327072b571a56372a172b27153703270725071502150)) = box30328_18_gram318_run0 := by decide +kernel

private def box30328_18_gram318_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram318_run0.bind (run row30328Orientation.signs 6 0x63b8b376867363b8b3768673))).map Grid.toRows)
private def box30328_18_gram318_run32 : Option (Grid 12) := box30328_18_gram318_run32Rows.map Grid.ofRows
private theorem box30328_18_gram318_run32_eq : (box30328_18_gram318_run0.bind (run row30328Orientation.signs 6 0x63b8b376867363b8b3768673)) = box30328_18_gram318_run32 := by decide +kernel

private theorem box30328_18_gram318_run : box30328_18_gram314_right.bind (run row30328Orientation.signs 38 0x63b8b376867363b8b376867363b8867363b8b376867363b8b376867363b8867363b8b3768670b3a58073875363706520531031726072327072b571a56372a172b27153703270725071502150) = box30328_18_gram318_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x63b8b376867363b8b376867363b8867363b8b376867363b8b376867363b8867363b8b3768670b3a58073875363706520531031726072327072b571a56372a172b27153703270725071502150 box30328_18_gram318_run0_eq (box30328_18_gram318_run32_eq)

private def box30328_18_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram318_run32 0 0 0 7 (80811193547057) false).map Grid.toRows)
private def box30328_18_gram318_left : Option (Grid 12) := box30328_18_gram318_leftRows.map Grid.ofRows
private theorem box30328_18_gram318_left_eq : splitChild? row30328Orientation.signs box30328_18_gram318_run32 0 0 0 7 (80811193547057) false = box30328_18_gram318_left := by decide +kernel

private def box30328_18_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram318_run32 0 0 0 7 (80811193547057) true).map Grid.toRows)
private def box30328_18_gram318_right : Option (Grid 12) := box30328_18_gram318_rightRows.map Grid.ofRows
private theorem box30328_18_gram318_right_eq : splitChild? row30328Orientation.signs box30328_18_gram318_run32 0 0 0 7 (80811193547057) true = box30328_18_gram318_right := by decide +kernel

private def box30328_18_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram318_left.bind (run row30328Orientation.signs 32 0x8532852082b6328586738073875382538052b2718730531063b882b6b37686538253805282a063703170652063b8a8b782b6a0b5b3a58073a85387538653b3a26572a37231726072b0525370327072507150))).map Grid.toRows)
private def box30328_18_gram319_run0 : Option (Grid 12) := box30328_18_gram319_run0Rows.map Grid.ofRows
private theorem box30328_18_gram319_run0_eq : (box30328_18_gram318_left.bind (run row30328Orientation.signs 32 0x8532852082b6328586738073875382538052b2718730531063b882b6b37686538253805282a063703170652063b8a8b782b6a0b5b3a58073a85387538653b3a26572a37231726072b0525370327072507150)) = box30328_18_gram319_run0 := by decide +kernel

private def box30328_18_gram319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram319_run0.bind (run row30328Orientation.signs 9 0x8532852082b6328586738073875382538052))).map Grid.toRows)
private def box30328_18_gram319_run32 : Option (Grid 12) := box30328_18_gram319_run32Rows.map Grid.ofRows
private theorem box30328_18_gram319_run32_eq : (box30328_18_gram319_run0.bind (run row30328Orientation.signs 9 0x8532852082b6328586738073875382538052)) = box30328_18_gram319_run32 := by decide +kernel

private theorem box30328_18_gram319_run : box30328_18_gram318_left.bind (run row30328Orientation.signs 41 0x8532852082b6328586738073875382538052b2718730531063b882b6b37686538253805282a063703170652063b8a8b782b6a0b5b3a58073a85387538653b3a26572a37231726072b0525370327072507150) = box30328_18_gram319_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x8532852082b6328586738073875382538052b2718730531063b882b6b37686538253805282a063703170652063b8a8b782b6a0b5b3a58073a85387538653b3a26572a37231726072b0525370327072507150 box30328_18_gram319_run0_eq (box30328_18_gram319_run32_eq)

def box30328_18_gram319 : Tree 12 := .close 41 0x8532852082b6328586738073875382538052b2718730531063b882b6b37686538253805282a063703170652063b8a8b782b6a0b5b3a58073a85387538653b3a26572a37231726072b0525370327072507150
private theorem box30328_18_gram319_checked : box30328_18_gram319.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram318_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram319_run (by decide +kernel)

private def box30328_18_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram318_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_18_gram320_run0 : Option (Grid 12) := box30328_18_gram320_run0Rows.map Grid.ofRows
private theorem box30328_18_gram320_run0_eq : (box30328_18_gram318_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_18_gram320_run0 := by decide +kernel

private theorem box30328_18_gram320_run : box30328_18_gram318_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_18_gram320_run0 :=
  box30328_18_gram320_run0_eq

def box30328_18_gram320 : Tree 12 := .close 1 0x7150
private theorem box30328_18_gram320_checked : box30328_18_gram320.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram318_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram320_run (by decide +kernel)

def box30328_18_gram318 : Tree 12 := .split 38 0x63b8b376867363b8b376867363b8867363b8b376867363b8b376867363b8867363b8b3768670b3a58073875363706520531031726072327072b571a56372a172b27153703270725071502150 0 7 (80811193547057) box30328_18_gram319 box30328_18_gram320
private theorem box30328_18_gram318_checked : box30328_18_gram318.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram314_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram318_run box30328_18_gram318_left_eq box30328_18_gram318_right_eq box30328_18_gram319_checked box30328_18_gram320_checked

def box30328_18_gram314 : Tree 12 := .split 10 0xb0a772b571a5b2a0a1b5a0b5b2a5b0a5ba75b075 0 5 (195798766917345) box30328_18_gram315 box30328_18_gram318
theorem box30328_18_gram314_checked : box30328_18_gram314.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram313_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram314_run box30328_18_gram314_left_eq box30328_18_gram314_right_eq box30328_18_gram315_checked box30328_18_gram318_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
