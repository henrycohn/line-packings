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
private def box30328_21_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram375_left.bind (run row30328Orientation.signs 7 0x72b5b2a0b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_21_gram376_run0 : Option (Grid 12) := box30328_21_gram376_run0Rows.map Grid.ofRows
private theorem box30328_21_gram376_run0_eq : (box30328_21_gram375_left.bind (run row30328Orientation.signs 7 0x72b5b2a0b0a7a0b5b0a5ba75b075)) = box30328_21_gram376_run0 := by decide +kernel

private theorem box30328_21_gram376_run : box30328_21_gram375_left.bind (run row30328Orientation.signs 7 0x72b5b2a0b0a7a0b5b0a5ba75b075) = box30328_21_gram376_run0 :=
  box30328_21_gram376_run0_eq

private def box30328_21_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram376_run0 0 0 0 5 (196420360869623) false).map Grid.toRows)
private def box30328_21_gram376_left : Option (Grid 12) := box30328_21_gram376_leftRows.map Grid.ofRows
private theorem box30328_21_gram376_left_eq : splitChild? row30328Orientation.signs box30328_21_gram376_run0 0 0 0 5 (196420360869623) false = box30328_21_gram376_left := by decide +kernel

private def box30328_21_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram376_run0 0 0 0 5 (196420360869623) true).map Grid.toRows)
private def box30328_21_gram376_right : Option (Grid 12) := box30328_21_gram376_rightRows.map Grid.ofRows
private theorem box30328_21_gram376_right_eq : splitChild? row30328Orientation.signs box30328_21_gram376_run0 0 0 0 5 (196420360869623) true = box30328_21_gram376_right := by decide +kernel

private def box30328_21_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram376_left.bind (run row30328Orientation.signs 19 0x72b571a5637260727251a1b0b2a072b571a5b0a5a051a1b0b2a0a0b5b0523270725071502150))).map Grid.toRows)
private def box30328_21_gram377_run0 : Option (Grid 12) := box30328_21_gram377_run0Rows.map Grid.ofRows
private theorem box30328_21_gram377_run0_eq : (box30328_21_gram376_left.bind (run row30328Orientation.signs 19 0x72b571a5637260727251a1b0b2a072b571a5b0a5a051a1b0b2a0a0b5b0523270725071502150)) = box30328_21_gram377_run0 := by decide +kernel

private theorem box30328_21_gram377_run : box30328_21_gram376_left.bind (run row30328Orientation.signs 19 0x72b571a5637260727251a1b0b2a072b571a5b0a5a051a1b0b2a0a0b5b0523270725071502150) = box30328_21_gram377_run0 :=
  box30328_21_gram377_run0_eq

private def box30328_21_gram377_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram377_run0 0 0 0 7 (82107188418114) false).map Grid.toRows)
private def box30328_21_gram377_left : Option (Grid 12) := box30328_21_gram377_leftRows.map Grid.ofRows
private theorem box30328_21_gram377_left_eq : splitChild? row30328Orientation.signs box30328_21_gram377_run0 0 0 0 7 (82107188418114) false = box30328_21_gram377_left := by decide +kernel

private def box30328_21_gram377_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram377_run0 0 0 0 7 (82107188418114) true).map Grid.toRows)
private def box30328_21_gram377_right : Option (Grid 12) := box30328_21_gram377_rightRows.map Grid.ofRows
private theorem box30328_21_gram377_right_eq : splitChild? row30328Orientation.signs box30328_21_gram377_run0 0 0 0 7 (82107188418114) true = box30328_21_gram377_right := by decide +kernel

private def box30328_21_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram377_left.bind (run row30328Orientation.signs 32 0x3172607272a03270a051a1b072a0a072b052a051a1b0b2a072a0a072b052b071a051a1b071b0b2a072a0b052b071a051a1b071b0b2a0a072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a0a072b052a05172a0))).map Grid.toRows)
private def box30328_21_gram378_run0 : Option (Grid 12) := box30328_21_gram378_run0Rows.map Grid.ofRows
private theorem box30328_21_gram378_run0_eq : (box30328_21_gram377_left.bind (run row30328Orientation.signs 32 0x3172607272a03270a051a1b072a0a072b052a051a1b0b2a072a0a072b052b071a051a1b071b0b2a072a0b052b071a051a1b071b0b2a0a072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a0a072b052a05172a0)) = box30328_21_gram378_run0 := by decide +kernel

private def box30328_21_gram378_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram378_run0.bind (run row30328Orientation.signs 15 0x3172607272a03270a051a1b072a0a072b052a051a1b0b2a072a0a072b052))).map Grid.toRows)
private def box30328_21_gram378_run32 : Option (Grid 12) := box30328_21_gram378_run32Rows.map Grid.ofRows
private theorem box30328_21_gram378_run32_eq : (box30328_21_gram378_run0.bind (run row30328Orientation.signs 15 0x3172607272a03270a051a1b072a0a072b052a051a1b0b2a072a0a072b052)) = box30328_21_gram378_run32 := by decide +kernel

private theorem box30328_21_gram378_run : box30328_21_gram377_left.bind (run row30328Orientation.signs 47 0x3172607272a03270a051a1b072a0a072b052a051a1b0b2a072a0a072b052b071a051a1b071b0b2a072a0b052b071a051a1b071b0b2a0a072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a0a072b052a05172a0) = box30328_21_gram378_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x3172607272a03270a051a1b072a0a072b052a051a1b0b2a072a0a072b052b071a051a1b071b0b2a072a0b052b071a051a1b071b0b2a0a072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a0a072b052a05172a0 box30328_21_gram378_run0_eq (box30328_21_gram378_run32_eq)

private def box30328_21_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram378_run32 0 0 5 7 (-155316511112804) false).map Grid.toRows)
private def box30328_21_gram378_left : Option (Grid 12) := box30328_21_gram378_leftRows.map Grid.ofRows
private theorem box30328_21_gram378_left_eq : splitChild? row30328Orientation.signs box30328_21_gram378_run32 0 0 5 7 (-155316511112804) false = box30328_21_gram378_left := by decide +kernel

private def box30328_21_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram378_run32 0 0 5 7 (-155316511112804) true).map Grid.toRows)
private def box30328_21_gram378_right : Option (Grid 12) := box30328_21_gram378_rightRows.map Grid.ofRows
private theorem box30328_21_gram378_right_eq : splitChild? row30328Orientation.signs box30328_21_gram378_run32 0 0 5 7 (-155316511112804) true = box30328_21_gram378_right := by decide +kernel

private def box30328_21_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram378_left.bind (run row30328Orientation.signs 32 0x853285205310321082b621758673807387538253805282a0637032703170531063b8a8b7b3a782b6a2b572b5a0b5b3a571a5ba7586738073a8538753a3726072b271637053703270317072507150))).map Grid.toRows)
private def box30328_21_gram379_run0 : Option (Grid 12) := box30328_21_gram379_run0Rows.map Grid.ofRows
private theorem box30328_21_gram379_run0_eq : (box30328_21_gram378_left.bind (run row30328Orientation.signs 32 0x853285205310321082b621758673807387538253805282a0637032703170531063b8a8b7b3a782b6a2b572b5a0b5b3a571a5ba7586738073a8538753a3726072b271637053703270317072507150)) = box30328_21_gram379_run0 := by decide +kernel

private def box30328_21_gram379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram379_run0.bind (run row30328Orientation.signs 7 0x853285205310321082b621758673))).map Grid.toRows)
private def box30328_21_gram379_run32 : Option (Grid 12) := box30328_21_gram379_run32Rows.map Grid.ofRows
private theorem box30328_21_gram379_run32_eq : (box30328_21_gram379_run0.bind (run row30328Orientation.signs 7 0x853285205310321082b621758673)) = box30328_21_gram379_run32 := by decide +kernel

private theorem box30328_21_gram379_run : box30328_21_gram378_left.bind (run row30328Orientation.signs 39 0x853285205310321082b621758673807387538253805282a0637032703170531063b8a8b7b3a782b6a2b572b5a0b5b3a571a5ba7586738073a8538753a3726072b271637053703270317072507150) = box30328_21_gram379_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x853285205310321082b621758673807387538253805282a0637032703170531063b8a8b7b3a782b6a2b572b5a0b5b3a571a5ba7586738073a8538753a3726072b271637053703270317072507150 box30328_21_gram379_run0_eq (box30328_21_gram379_run32_eq)

def box30328_21_gram379 : Tree 12 := .close 39 0x853285205310321082b621758673807387538253805282a0637032703170531063b8a8b7b3a782b6a2b572b5a0b5b3a571a5ba7586738073a8538753a3726072b271637053703270317072507150
private theorem box30328_21_gram379_checked : box30328_21_gram379.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram378_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram379_run (by decide +kernel)

private def box30328_21_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram378_right.bind (run row30328Orientation.signs 32 0x6583867385738763873265326370873076305310321063b853b782b680b686536572607282a072a0b370637031706520b310531063b882b6a2b5b1a58673a853b3a2a372a1723172a0726072b052b271b071a051a1b032707120721063b8a8b7b3a7b376a2b572b5a0b5b1a571a5b0a5ba7586738073875363705370))).map Grid.toRows)
private def box30328_21_gram380_run0 : Option (Grid 12) := box30328_21_gram380_run0Rows.map Grid.ofRows
private theorem box30328_21_gram380_run0_eq : (box30328_21_gram378_right.bind (run row30328Orientation.signs 32 0x6583867385738763873265326370873076305310321063b853b782b680b686536572607282a072a0b370637031706520b310531063b882b6a2b5b1a58673a853b3a2a372a1723172a0726072b052b271b071a051a1b032707120721063b8a8b7b3a7b376a2b572b5a0b5b1a571a5b0a5ba7586738073875363705370)) = box30328_21_gram380_run0 := by decide +kernel

private def box30328_21_gram380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram380_run0.bind (run row30328Orientation.signs 30 0x6583867385738763873265326370873076305310321063b853b782b680b686536572607282a072a0b370637031706520b310531063b882b6a2b5b1a5))).map Grid.toRows)
private def box30328_21_gram380_run32 : Option (Grid 12) := box30328_21_gram380_run32Rows.map Grid.ofRows
private theorem box30328_21_gram380_run32_eq : (box30328_21_gram380_run0.bind (run row30328Orientation.signs 30 0x6583867385738763873265326370873076305310321063b853b782b680b686536572607282a072a0b370637031706520b310531063b882b6a2b5b1a5)) = box30328_21_gram380_run32 := by decide +kernel

private theorem box30328_21_gram380_run : box30328_21_gram378_right.bind (run row30328Orientation.signs 62 0x6583867385738763873265326370873076305310321063b853b782b680b686536572607282a072a0b370637031706520b310531063b882b6a2b5b1a58673a853b3a2a372a1723172a0726072b052b271b071a051a1b032707120721063b8a8b7b3a7b376a2b572b5a0b5b1a571a5b0a5ba7586738073875363705370) = box30328_21_gram380_run32 :=
  run_from_eq row30328Orientation.signs 32 30 0x6583867385738763873265326370873076305310321063b853b782b680b686536572607282a072a0b370637031706520b310531063b882b6a2b5b1a58673a853b3a2a372a1723172a0726072b052b271b071a051a1b032707120721063b8a8b7b3a7b376a2b572b5a0b5b1a571a5b0a5ba7586738073875363705370 box30328_21_gram380_run0_eq (box30328_21_gram380_run32_eq)

def box30328_21_gram380 : Tree 12 := .close 62 0x6583867385738763873265326370873076305310321063b853b782b680b686536572607282a072a0b370637031706520b310531063b882b6a2b5b1a58673a853b3a2a372a1723172a0726072b052b271b071a051a1b032707120721063b8a8b7b3a7b376a2b572b5a0b5b1a571a5b0a5ba7586738073875363705370
private theorem box30328_21_gram380_checked : box30328_21_gram380.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram378_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram380_run (by decide +kernel)

def box30328_21_gram378 : Tree 12 := .split 47 0x3172607272a03270a051a1b072a0a072b052a051a1b0b2a072a0a072b052b071a051a1b071b0b2a072a0b052b071a051a1b071b0b2a0a072b052b071a051a1b071b0b2a072a0a072b052b071a051a1b071b0b2a072a0a072b052a05172a0 5 7 (-155316511112804) box30328_21_gram379 box30328_21_gram380
private theorem box30328_21_gram378_checked : box30328_21_gram378.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram377_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram378_run box30328_21_gram378_left_eq box30328_21_gram378_right_eq box30328_21_gram379_checked box30328_21_gram380_checked

private def box30328_21_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram377_right.bind (run row30328Orientation.signs 32 0x807676837083608386738073876360728052768086708760873063b882b6b3a586738073875382538052b310531063b882b6b37686738253b05282a06370317063b8a8b7b3a5867382738073a8538753b3a2a37231726072b27163705370327072507150))).map Grid.toRows)
private def box30328_21_gram381_run0 : Option (Grid 12) := box30328_21_gram381_run0Rows.map Grid.ofRows
private theorem box30328_21_gram381_run0_eq : (box30328_21_gram377_right.bind (run row30328Orientation.signs 32 0x807676837083608386738073876360728052768086708760873063b882b6b3a586738073875382538052b310531063b882b6b37686738253b05282a06370317063b8a8b7b3a5867382738073a8538753b3a2a37231726072b27163705370327072507150)) = box30328_21_gram381_run0 := by decide +kernel

private def box30328_21_gram381_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram381_run0.bind (run row30328Orientation.signs 18 0x807676837083608386738073876360728052768086708760873063b882b6b3a586738073))).map Grid.toRows)
private def box30328_21_gram381_run32 : Option (Grid 12) := box30328_21_gram381_run32Rows.map Grid.ofRows
private theorem box30328_21_gram381_run32_eq : (box30328_21_gram381_run0.bind (run row30328Orientation.signs 18 0x807676837083608386738073876360728052768086708760873063b882b6b3a586738073)) = box30328_21_gram381_run32 := by decide +kernel

private theorem box30328_21_gram381_run : box30328_21_gram377_right.bind (run row30328Orientation.signs 50 0x807676837083608386738073876360728052768086708760873063b882b6b3a586738073875382538052b310531063b882b6b37686738253b05282a06370317063b8a8b7b3a5867382738073a8538753b3a2a37231726072b27163705370327072507150) = box30328_21_gram381_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x807676837083608386738073876360728052768086708760873063b882b6b3a586738073875382538052b310531063b882b6b37686738253b05282a06370317063b8a8b7b3a5867382738073a8538753b3a2a37231726072b27163705370327072507150 box30328_21_gram381_run0_eq (box30328_21_gram381_run32_eq)

def box30328_21_gram381 : Tree 12 := .close 50 0x807676837083608386738073876360728052768086708760873063b882b6b3a586738073875382538052b310531063b882b6b37686738253b05282a06370317063b8a8b7b3a5867382738073a8538753b3a2a37231726072b27163705370327072507150
private theorem box30328_21_gram381_checked : box30328_21_gram381.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram377_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram381_run (by decide +kernel)

def box30328_21_gram377 : Tree 12 := .split 19 0x72b571a5637260727251a1b0b2a072b571a5b0a5a051a1b0b2a0a0b5b0523270725071502150 0 7 (82107188418114) box30328_21_gram378 box30328_21_gram381
private theorem box30328_21_gram377_checked : box30328_21_gram377.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram376_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram377_run box30328_21_gram377_left_eq box30328_21_gram377_right_eq box30328_21_gram378_checked box30328_21_gram381_checked

private def box30328_21_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram376_right.bind (run row30328Orientation.signs 32 0x63b86587b38782b68073805282a086708750873082b68073805282a086708750873082b6a2b5a0b58073b0528052b271a051ba2182a086708750873082b6a2b5b1a586738073a1728052ba2182a0875063b8a8b782b6a2b5a0b586738073b0528052a0518750873063b882b68673a853b3a2a372a1728052ba21875063b882b686738052b271875063b882b6a2b5b1a58673b3a2a372a1728052b27187b063b882b6a2b5b1a5b0a586738052b271a051ba2163b882b6b3a5b1a5867387538253b3a2a372a17263706520531063b8b3a7a2b5a37231726072b27182a0867032708230a8b772b5a0b5b3a5b1a571a58073a85387536372a1726072b27153703270725071502150))).map Grid.toRows)
private def box30328_21_gram382_run0 : Option (Grid 12) := box30328_21_gram382_run0Rows.map Grid.ofRows
private theorem box30328_21_gram382_run0_eq : (box30328_21_gram376_right.bind (run row30328Orientation.signs 32 0x63b86587b38782b68073805282a086708750873082b68073805282a086708750873082b6a2b5a0b58073b0528052b271a051ba2182a086708750873082b6a2b5b1a586738073a1728052ba2182a0875063b8a8b782b6a2b5a0b586738073b0528052a0518750873063b882b68673a853b3a2a372a1728052ba21875063b882b686738052b271875063b882b6a2b5b1a58673b3a2a372a1728052b27187b063b882b6a2b5b1a5b0a586738052b271a051ba2163b882b6b3a5b1a5867387538253b3a2a372a17263706520531063b8b3a7a2b5a37231726072b27182a0867032708230a8b772b5a0b5b3a5b1a571a58073a85387536372a1726072b27153703270725071502150)) = box30328_21_gram382_run0 := by decide +kernel

private def box30328_21_gram382_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram382_run0.bind (run row30328Orientation.signs 32 0x63b86587b38782b68073805282a086708750873082b68073805282a086708750873082b6a2b5a0b58073b0528052b271a051ba2182a086708750873082b6a2b5b1a586738073a1728052ba2182a0875063b8a8b782b6a2b5a0b586738073b0528052a0518750873063b882b68673a853b3a2a372a1728052ba21875063b882b686738052b271875063b882b6a2b5b1a58673b3a2a372a1728052b27187b063b882b6a2b5b1a5b0a586738052b271a051ba2163b882b6b3a5b1a5867387538253b3a2a372a172))).map Grid.toRows)
private def box30328_21_gram382_run32 : Option (Grid 12) := box30328_21_gram382_run32Rows.map Grid.ofRows
private theorem box30328_21_gram382_run32_eq : (box30328_21_gram382_run0.bind (run row30328Orientation.signs 32 0x63b86587b38782b68073805282a086708750873082b68073805282a086708750873082b6a2b5a0b58073b0528052b271a051ba2182a086708750873082b6a2b5b1a586738073a1728052ba2182a0875063b8a8b782b6a2b5a0b586738073b0528052a0518750873063b882b68673a853b3a2a372a1728052ba21875063b882b686738052b271875063b882b6a2b5b1a58673b3a2a372a1728052b27187b063b882b6a2b5b1a5b0a586738052b271a051ba2163b882b6b3a5b1a5867387538253b3a2a372a172)) = box30328_21_gram382_run32 := by decide +kernel

private def box30328_21_gram382_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram382_run32.bind (run row30328Orientation.signs 32 0x63b86587b38782b68073805282a086708750873082b68073805282a086708750873082b6a2b5a0b58073b0528052b271a051ba2182a086708750873082b6a2b5b1a586738073a1728052ba2182a0875063b8a8b782b6a2b5a0b586738073b0528052a0518750873063b882b68673a853b3a2a372a1728052ba21875063b882b686738052b271))).map Grid.toRows)
private def box30328_21_gram382_run64 : Option (Grid 12) := box30328_21_gram382_run64Rows.map Grid.ofRows
private theorem box30328_21_gram382_run64_eq : (box30328_21_gram382_run32.bind (run row30328Orientation.signs 32 0x63b86587b38782b68073805282a086708750873082b68073805282a086708750873082b6a2b5a0b58073b0528052b271a051ba2182a086708750873082b6a2b5b1a586738073a1728052ba2182a0875063b8a8b782b6a2b5a0b586738073b0528052a0518750873063b882b68673a853b3a2a372a1728052ba21875063b882b686738052b271)) = box30328_21_gram382_run64 := by decide +kernel

private def box30328_21_gram382_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram382_run64.bind (run row30328Orientation.signs 32 0x63b86587b38782b68073805282a086708750873082b68073805282a086708750873082b6a2b5a0b58073b0528052b271a051ba2182a086708750873082b6a2b5b1a586738073))).map Grid.toRows)
private def box30328_21_gram382_run96 : Option (Grid 12) := box30328_21_gram382_run96Rows.map Grid.ofRows
private theorem box30328_21_gram382_run96_eq : (box30328_21_gram382_run64.bind (run row30328Orientation.signs 32 0x63b86587b38782b68073805282a086708750873082b68073805282a086708750873082b6a2b5a0b58073b0528052b271a051ba2182a086708750873082b6a2b5b1a586738073)) = box30328_21_gram382_run96 := by decide +kernel

private def box30328_21_gram382_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram382_run96.bind (run row30328Orientation.signs 3 0x63b86587b387))).map Grid.toRows)
private def box30328_21_gram382_run128 : Option (Grid 12) := box30328_21_gram382_run128Rows.map Grid.ofRows
private theorem box30328_21_gram382_run128_eq : (box30328_21_gram382_run96.bind (run row30328Orientation.signs 3 0x63b86587b387)) = box30328_21_gram382_run128 := by decide +kernel

private theorem box30328_21_gram382_run : box30328_21_gram376_right.bind (run row30328Orientation.signs 131 0x63b86587b38782b68073805282a086708750873082b68073805282a086708750873082b6a2b5a0b58073b0528052b271a051ba2182a086708750873082b6a2b5b1a586738073a1728052ba2182a0875063b8a8b782b6a2b5a0b586738073b0528052a0518750873063b882b68673a853b3a2a372a1728052ba21875063b882b686738052b271875063b882b6a2b5b1a58673b3a2a372a1728052b27187b063b882b6a2b5b1a5b0a586738052b271a051ba2163b882b6b3a5b1a5867387538253b3a2a372a17263706520531063b8b3a7a2b5a37231726072b27182a0867032708230a8b772b5a0b5b3a5b1a571a58073a85387536372a1726072b27153703270725071502150) = box30328_21_gram382_run128 :=
  run_from_eq row30328Orientation.signs 32 99 0x63b86587b38782b68073805282a086708750873082b68073805282a086708750873082b6a2b5a0b58073b0528052b271a051ba2182a086708750873082b6a2b5b1a586738073a1728052ba2182a0875063b8a8b782b6a2b5a0b586738073b0528052a0518750873063b882b68673a853b3a2a372a1728052ba21875063b882b686738052b271875063b882b6a2b5b1a58673b3a2a372a1728052b27187b063b882b6a2b5b1a5b0a586738052b271a051ba2163b882b6b3a5b1a5867387538253b3a2a372a17263706520531063b8b3a7a2b5a37231726072b27182a0867032708230a8b772b5a0b5b3a5b1a571a58073a85387536372a1726072b27153703270725071502150 box30328_21_gram382_run0_eq (run_from_eq row30328Orientation.signs 32 67 0x63b86587b38782b68073805282a086708750873082b68073805282a086708750873082b6a2b5a0b58073b0528052b271a051ba2182a086708750873082b6a2b5b1a586738073a1728052ba2182a0875063b8a8b782b6a2b5a0b586738073b0528052a0518750873063b882b68673a853b3a2a372a1728052ba21875063b882b686738052b271875063b882b6a2b5b1a58673b3a2a372a1728052b27187b063b882b6a2b5b1a5b0a586738052b271a051ba2163b882b6b3a5b1a5867387538253b3a2a372a172 box30328_21_gram382_run32_eq (run_from_eq row30328Orientation.signs 32 35 0x63b86587b38782b68073805282a086708750873082b68073805282a086708750873082b6a2b5a0b58073b0528052b271a051ba2182a086708750873082b6a2b5b1a586738073a1728052ba2182a0875063b8a8b782b6a2b5a0b586738073b0528052a0518750873063b882b68673a853b3a2a372a1728052ba21875063b882b686738052b271 box30328_21_gram382_run64_eq (run_from_eq row30328Orientation.signs 32 3 0x63b86587b38782b68073805282a086708750873082b68073805282a086708750873082b6a2b5a0b58073b0528052b271a051ba2182a086708750873082b6a2b5b1a586738073 box30328_21_gram382_run96_eq (box30328_21_gram382_run128_eq))))

private def box30328_21_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram382_run128 0 0 0 7 (82107188418114) false).map Grid.toRows)
private def box30328_21_gram382_left : Option (Grid 12) := box30328_21_gram382_leftRows.map Grid.ofRows
private theorem box30328_21_gram382_left_eq : splitChild? row30328Orientation.signs box30328_21_gram382_run128 0 0 0 7 (82107188418114) false = box30328_21_gram382_left := by decide +kernel

private def box30328_21_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_21_gram382_run128 0 0 0 7 (82107188418114) true).map Grid.toRows)
private def box30328_21_gram382_right : Option (Grid 12) := box30328_21_gram382_rightRows.map Grid.ofRows
private theorem box30328_21_gram382_right_eq : splitChild? row30328Orientation.signs box30328_21_gram382_run128 0 0 0 7 (82107188418114) true = box30328_21_gram382_right := by decide +kernel

private def box30328_21_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram382_left.bind (run row30328Orientation.signs 18 0x7086807676b5876565838073607386535382607265326370537082703270875072508730))).map Grid.toRows)
private def box30328_21_gram383_run0 : Option (Grid 12) := box30328_21_gram383_run0Rows.map Grid.ofRows
private theorem box30328_21_gram383_run0_eq : (box30328_21_gram382_left.bind (run row30328Orientation.signs 18 0x7086807676b5876565838073607386535382607265326370537082703270875072508730)) = box30328_21_gram383_run0 := by decide +kernel

private theorem box30328_21_gram383_run : box30328_21_gram382_left.bind (run row30328Orientation.signs 18 0x7086807676b5876565838073607386535382607265326370537082703270875072508730) = box30328_21_gram383_run0 :=
  box30328_21_gram383_run0_eq

def box30328_21_gram383 : Tree 12 := .close 18 0x7086807676b5876565838073607386535382607265326370537082703270875072508730
private theorem box30328_21_gram383_checked : box30328_21_gram383.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram382_left = true :=
  Tree.checkToFrom_close_eq box30328_21_gram383_run (by decide +kernel)

private def box30328_21_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_21_gram382_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_21_gram384_run0 : Option (Grid 12) := box30328_21_gram384_run0Rows.map Grid.ofRows
private theorem box30328_21_gram384_run0_eq : (box30328_21_gram382_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_21_gram384_run0 := by decide +kernel

private theorem box30328_21_gram384_run : box30328_21_gram382_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_21_gram384_run0 :=
  box30328_21_gram384_run0_eq

def box30328_21_gram384 : Tree 12 := .close 1 0x7150
private theorem box30328_21_gram384_checked : box30328_21_gram384.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram382_right = true :=
  Tree.checkToFrom_close_eq box30328_21_gram384_run (by decide +kernel)

def box30328_21_gram382 : Tree 12 := .split 131 0x63b86587b38782b68073805282a086708750873082b68073805282a086708750873082b6a2b5a0b58073b0528052b271a051ba2182a086708750873082b6a2b5b1a586738073a1728052ba2182a0875063b8a8b782b6a2b5a0b586738073b0528052a0518750873063b882b68673a853b3a2a372a1728052ba21875063b882b686738052b271875063b882b6a2b5b1a58673b3a2a372a1728052b27187b063b882b6a2b5b1a5b0a586738052b271a051ba2163b882b6b3a5b1a5867387538253b3a2a372a17263706520531063b8b3a7a2b5a37231726072b27182a0867032708230a8b772b5a0b5b3a5b1a571a58073a85387536372a1726072b27153703270725071502150 0 7 (82107188418114) box30328_21_gram383 box30328_21_gram384
private theorem box30328_21_gram382_checked : box30328_21_gram382.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram376_right = true :=
  Tree.checkToFrom_split_eq box30328_21_gram382_run box30328_21_gram382_left_eq box30328_21_gram382_right_eq box30328_21_gram383_checked box30328_21_gram384_checked

def box30328_21_gram376 : Tree 12 := .split 7 0x72b5b2a0b0a7a0b5b0a5ba75b075 0 5 (196420360869623) box30328_21_gram377 box30328_21_gram382
theorem box30328_21_gram376_checked : box30328_21_gram376.checkToFrom row30328Orientation.signs (fun _ => false) box30328_21_gram375_left = true :=
  Tree.checkToFrom_split_eq box30328_21_gram376_run box30328_21_gram376_left_eq box30328_21_gram376_right_eq box30328_21_gram377_checked box30328_21_gram382_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
