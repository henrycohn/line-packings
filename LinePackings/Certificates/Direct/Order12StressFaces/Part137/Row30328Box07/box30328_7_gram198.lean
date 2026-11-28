module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box07.Bounds

/-! # Gram checks for row 30328 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_7_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram178_right.bind (run row30328Orientation.signs 2 0xb2512150))).map Grid.toRows)
private def box30328_7_gram198_run0 : Option (Grid 12) := box30328_7_gram198_run0Rows.map Grid.ofRows
private theorem box30328_7_gram198_run0_eq : (box30328_7_gram178_right.bind (run row30328Orientation.signs 2 0xb2512150)) = box30328_7_gram198_run0 := by decide +kernel

private theorem box30328_7_gram198_run : box30328_7_gram178_right.bind (run row30328Orientation.signs 2 0xb2512150) = box30328_7_gram198_run0 :=
  box30328_7_gram198_run0_eq

private def box30328_7_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram198_run0 0 0 0 7 (87828585099816) false).map Grid.toRows)
private def box30328_7_gram198_left : Option (Grid 12) := box30328_7_gram198_leftRows.map Grid.ofRows
private theorem box30328_7_gram198_left_eq : splitChild? row30328Orientation.signs box30328_7_gram198_run0 0 0 0 7 (87828585099816) false = box30328_7_gram198_left := by decide +kernel

private def box30328_7_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram198_run0 0 0 0 7 (87828585099816) true).map Grid.toRows)
private def box30328_7_gram198_right : Option (Grid 12) := box30328_7_gram198_rightRows.map Grid.ofRows
private theorem box30328_7_gram198_right_eq : splitChild? row30328Orientation.signs box30328_7_gram198_run0 0 0 0 7 (87828585099816) true = box30328_7_gram198_right := by decide +kernel

private theorem box30328_7_gram199_run : box30328_7_gram198_left.bind (run row30328Orientation.signs 0 0x0) = box30328_7_gram198_left :=
  run_from_zero row30328Orientation.signs 0 box30328_7_gram198_left

private def box30328_7_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram198_left 0 0 5 7 (-137600055727039) false).map Grid.toRows)
private def box30328_7_gram199_left : Option (Grid 12) := box30328_7_gram199_leftRows.map Grid.ofRows
private theorem box30328_7_gram199_left_eq : splitChild? row30328Orientation.signs box30328_7_gram198_left 0 0 5 7 (-137600055727039) false = box30328_7_gram199_left := by decide +kernel

private def box30328_7_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram198_left 0 0 5 7 (-137600055727039) true).map Grid.toRows)
private def box30328_7_gram199_right : Option (Grid 12) := box30328_7_gram199_rightRows.map Grid.ofRows
private theorem box30328_7_gram199_right_eq : splitChild? row30328Orientation.signs box30328_7_gram198_left 0 0 5 7 (-137600055727039) true = box30328_7_gram199_right := by decide +kernel

private def box30328_7_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram199_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_7_gram200_run0 : Option (Grid 12) := box30328_7_gram200_run0Rows.map Grid.ofRows
private theorem box30328_7_gram200_run0_eq : (box30328_7_gram199_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_7_gram200_run0 := by decide +kernel

private theorem box30328_7_gram200_run : box30328_7_gram199_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_7_gram200_run0 :=
  box30328_7_gram200_run0_eq

private def box30328_7_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram200_run0 0 0 0 5 (193521922599602) false).map Grid.toRows)
private def box30328_7_gram200_left : Option (Grid 12) := box30328_7_gram200_leftRows.map Grid.ofRows
private theorem box30328_7_gram200_left_eq : splitChild? row30328Orientation.signs box30328_7_gram200_run0 0 0 0 5 (193521922599602) false = box30328_7_gram200_left := by decide +kernel

private def box30328_7_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram200_run0 0 0 0 5 (193521922599602) true).map Grid.toRows)
private def box30328_7_gram200_right : Option (Grid 12) := box30328_7_gram200_rightRows.map Grid.ofRows
private theorem box30328_7_gram200_right_eq : splitChild? row30328Orientation.signs box30328_7_gram200_run0 0 0 0 5 (193521922599602) true = box30328_7_gram200_right := by decide +kernel

private def box30328_7_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram200_left.bind (run row30328Orientation.signs 32 0x8563865353826572853265326370763063b882b6b3a586738753825382a0b37063708230b3105310321063b8a8b7a2b5b1a5876586738073a8538753a372a1726072b05271b0b2a072a0637031706520b3105310a2b5b1a5a1723172a0726072b052b271b071a051a1b032707120721072b5a0b571a5b0a56372a172b052b271a051a1b032707120721072b5a0b571a5b0a5a1b2b052b2a12150))).map Grid.toRows)
private def box30328_7_gram201_run0 : Option (Grid 12) := box30328_7_gram201_run0Rows.map Grid.ofRows
private theorem box30328_7_gram201_run0_eq : (box30328_7_gram200_left.bind (run row30328Orientation.signs 32 0x8563865353826572853265326370763063b882b6b3a586738753825382a0b37063708230b3105310321063b8a8b7a2b5b1a5876586738073a8538753a372a1726072b05271b0b2a072a0637031706520b3105310a2b5b1a5a1723172a0726072b052b271b071a051a1b032707120721072b5a0b571a5b0a56372a172b052b271a051a1b032707120721072b5a0b571a5b0a5a1b2b052b2a12150)) = box30328_7_gram201_run0 := by decide +kernel

private def box30328_7_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram201_run0.bind (run row30328Orientation.signs 32 0x8563865353826572853265326370763063b882b6b3a586738753825382a0b37063708230b3105310321063b8a8b7a2b5b1a5876586738073a8538753a372a1726072b05271b0b2a072a0637031706520b3105310a2b5b1a5a172))).map Grid.toRows)
private def box30328_7_gram201_run32 : Option (Grid 12) := box30328_7_gram201_run32Rows.map Grid.ofRows
private theorem box30328_7_gram201_run32_eq : (box30328_7_gram201_run0.bind (run row30328Orientation.signs 32 0x8563865353826572853265326370763063b882b6b3a586738753825382a0b37063708230b3105310321063b8a8b7a2b5b1a5876586738073a8538753a372a1726072b05271b0b2a072a0637031706520b3105310a2b5b1a5a172)) = box30328_7_gram201_run32 := by decide +kernel

private def box30328_7_gram201_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram201_run32.bind (run row30328Orientation.signs 13 0x8563865353826572853265326370763063b882b6b3a586738753))).map Grid.toRows)
private def box30328_7_gram201_run64 : Option (Grid 12) := box30328_7_gram201_run64Rows.map Grid.ofRows
private theorem box30328_7_gram201_run64_eq : (box30328_7_gram201_run32.bind (run row30328Orientation.signs 13 0x8563865353826572853265326370763063b882b6b3a586738753)) = box30328_7_gram201_run64 := by decide +kernel

private theorem box30328_7_gram201_run : box30328_7_gram200_left.bind (run row30328Orientation.signs 77 0x8563865353826572853265326370763063b882b6b3a586738753825382a0b37063708230b3105310321063b8a8b7a2b5b1a5876586738073a8538753a372a1726072b05271b0b2a072a0637031706520b3105310a2b5b1a5a1723172a0726072b052b271b071a051a1b032707120721072b5a0b571a5b0a56372a172b052b271a051a1b032707120721072b5a0b571a5b0a5a1b2b052b2a12150) = box30328_7_gram201_run64 :=
  run_from_eq row30328Orientation.signs 32 45 0x8563865353826572853265326370763063b882b6b3a586738753825382a0b37063708230b3105310321063b8a8b7a2b5b1a5876586738073a8538753a372a1726072b05271b0b2a072a0637031706520b3105310a2b5b1a5a1723172a0726072b052b271b071a051a1b032707120721072b5a0b571a5b0a56372a172b052b271a051a1b032707120721072b5a0b571a5b0a5a1b2b052b2a12150 box30328_7_gram201_run0_eq (run_from_eq row30328Orientation.signs 32 13 0x8563865353826572853265326370763063b882b6b3a586738753825382a0b37063708230b3105310321063b8a8b7a2b5b1a5876586738073a8538753a372a1726072b05271b0b2a072a0637031706520b3105310a2b5b1a5a172 box30328_7_gram201_run32_eq (box30328_7_gram201_run64_eq))

def box30328_7_gram201 : Tree 12 := .close 77 0x8563865353826572853265326370763063b882b6b3a586738753825382a0b37063708230b3105310321063b8a8b7a2b5b1a5876586738073a8538753a372a1726072b05271b0b2a072a0637031706520b3105310a2b5b1a5a1723172a0726072b052b271b071a051a1b032707120721072b5a0b571a5b0a56372a172b052b271a051a1b032707120721072b5a0b571a5b0a5a1b2b052b2a12150
private theorem box30328_7_gram201_checked : box30328_7_gram201.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram200_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram201_run (by decide +kernel)

private def box30328_7_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram200_right.bind (run row30328Orientation.signs 32 0x763063b8b38786758765876363708730652080736073805263b882b6b3a58653825382a06370b310531063b8a8b7b3a5b1a5876586738073a853657231726072b0527251a1b0b2a032706520b310531063b8a2b5a0b5b3a5b1a5b0a5876586738273317260727152b0527251a051ba21a1b0b2a0637032706520b310531072b5a0b5b1a5b0a58765a172317260727152b0527251a051ba21a1b0b2a03270652072b5a0b571a5b0a56372a17260727152b0527251a051a1b0b2a032707120721072b5a0b571a5b0a5a152b052b2512150))).map Grid.toRows)
private def box30328_7_gram202_run0 : Option (Grid 12) := box30328_7_gram202_run0Rows.map Grid.ofRows
private theorem box30328_7_gram202_run0_eq : (box30328_7_gram200_right.bind (run row30328Orientation.signs 32 0x763063b8b38786758765876363708730652080736073805263b882b6b3a58653825382a06370b310531063b8a8b7b3a5b1a5876586738073a853657231726072b0527251a1b0b2a032706520b310531063b8a2b5a0b5b3a5b1a5b0a5876586738273317260727152b0527251a051ba21a1b0b2a0637032706520b310531072b5a0b5b1a5b0a58765a172317260727152b0527251a051ba21a1b0b2a03270652072b5a0b571a5b0a56372a17260727152b0527251a051a1b0b2a032707120721072b5a0b571a5b0a5a152b052b2512150)) = box30328_7_gram202_run0 := by decide +kernel

private def box30328_7_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram202_run0.bind (run row30328Orientation.signs 32 0x763063b8b38786758765876363708730652080736073805263b882b6b3a58653825382a06370b310531063b8a8b7b3a5b1a5876586738073a853657231726072b0527251a1b0b2a032706520b310531063b8a2b5a0b5b3a5b1a5b0a5876586738273317260727152b0527251a051ba21a1b0b2a0637032706520b310531072b5a0b5b1a5b0a58765a172317260727152))).map Grid.toRows)
private def box30328_7_gram202_run32 : Option (Grid 12) := box30328_7_gram202_run32Rows.map Grid.ofRows
private theorem box30328_7_gram202_run32_eq : (box30328_7_gram202_run0.bind (run row30328Orientation.signs 32 0x763063b8b38786758765876363708730652080736073805263b882b6b3a58653825382a06370b310531063b8a8b7b3a5b1a5876586738073a853657231726072b0527251a1b0b2a032706520b310531063b8a2b5a0b5b3a5b1a5b0a5876586738273317260727152b0527251a051ba21a1b0b2a0637032706520b310531072b5a0b5b1a5b0a58765a172317260727152)) = box30328_7_gram202_run32 := by decide +kernel

private def box30328_7_gram202_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram202_run32.bind (run row30328Orientation.signs 32 0x763063b8b38786758765876363708730652080736073805263b882b6b3a58653825382a06370b310531063b8a8b7b3a5b1a5876586738073a853657231726072b0527251a1b0b2a032706520b3105310))).map Grid.toRows)
private def box30328_7_gram202_run64 : Option (Grid 12) := box30328_7_gram202_run64Rows.map Grid.ofRows
private theorem box30328_7_gram202_run64_eq : (box30328_7_gram202_run32.bind (run row30328Orientation.signs 32 0x763063b8b38786758765876363708730652080736073805263b882b6b3a58653825382a06370b310531063b8a8b7b3a5b1a5876586738073a853657231726072b0527251a1b0b2a032706520b3105310)) = box30328_7_gram202_run64 := by decide +kernel

private def box30328_7_gram202_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram202_run64.bind (run row30328Orientation.signs 8 0x763063b8b38786758765876363708730))).map Grid.toRows)
private def box30328_7_gram202_run96 : Option (Grid 12) := box30328_7_gram202_run96Rows.map Grid.ofRows
private theorem box30328_7_gram202_run96_eq : (box30328_7_gram202_run64.bind (run row30328Orientation.signs 8 0x763063b8b38786758765876363708730)) = box30328_7_gram202_run96 := by decide +kernel

private theorem box30328_7_gram202_run : box30328_7_gram200_right.bind (run row30328Orientation.signs 104 0x763063b8b38786758765876363708730652080736073805263b882b6b3a58653825382a06370b310531063b8a8b7b3a5b1a5876586738073a853657231726072b0527251a1b0b2a032706520b310531063b8a2b5a0b5b3a5b1a5b0a5876586738273317260727152b0527251a051ba21a1b0b2a0637032706520b310531072b5a0b5b1a5b0a58765a172317260727152b0527251a051ba21a1b0b2a03270652072b5a0b571a5b0a56372a17260727152b0527251a051a1b0b2a032707120721072b5a0b571a5b0a5a152b052b2512150) = box30328_7_gram202_run96 :=
  run_from_eq row30328Orientation.signs 32 72 0x763063b8b38786758765876363708730652080736073805263b882b6b3a58653825382a06370b310531063b8a8b7b3a5b1a5876586738073a853657231726072b0527251a1b0b2a032706520b310531063b8a2b5a0b5b3a5b1a5b0a5876586738273317260727152b0527251a051ba21a1b0b2a0637032706520b310531072b5a0b5b1a5b0a58765a172317260727152b0527251a051ba21a1b0b2a03270652072b5a0b571a5b0a56372a17260727152b0527251a051a1b0b2a032707120721072b5a0b571a5b0a5a152b052b2512150 box30328_7_gram202_run0_eq (run_from_eq row30328Orientation.signs 32 40 0x763063b8b38786758765876363708730652080736073805263b882b6b3a58653825382a06370b310531063b8a8b7b3a5b1a5876586738073a853657231726072b0527251a1b0b2a032706520b310531063b8a2b5a0b5b3a5b1a5b0a5876586738273317260727152b0527251a051ba21a1b0b2a0637032706520b310531072b5a0b5b1a5b0a58765a172317260727152 box30328_7_gram202_run32_eq (run_from_eq row30328Orientation.signs 32 8 0x763063b8b38786758765876363708730652080736073805263b882b6b3a58653825382a06370b310531063b8a8b7b3a5b1a5876586738073a853657231726072b0527251a1b0b2a032706520b3105310 box30328_7_gram202_run64_eq (box30328_7_gram202_run96_eq)))

def box30328_7_gram202 : Tree 12 := .close 104 0x763063b8b38786758765876363708730652080736073805263b882b6b3a58653825382a06370b310531063b8a8b7b3a5b1a5876586738073a853657231726072b0527251a1b0b2a032706520b310531063b8a2b5a0b5b3a5b1a5b0a5876586738273317260727152b0527251a051ba21a1b0b2a0637032706520b310531072b5a0b5b1a5b0a58765a172317260727152b0527251a051ba21a1b0b2a03270652072b5a0b571a5b0a56372a17260727152b0527251a051a1b0b2a032707120721072b5a0b571a5b0a5a152b052b2512150
private theorem box30328_7_gram202_checked : box30328_7_gram202.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram200_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram202_run (by decide +kernel)

def box30328_7_gram200 : Tree 12 := .split 1 0xba75 0 5 (193521922599602) box30328_7_gram201 box30328_7_gram202
private theorem box30328_7_gram200_checked : box30328_7_gram200.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram199_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram200_run box30328_7_gram200_left_eq box30328_7_gram200_right_eq box30328_7_gram201_checked box30328_7_gram202_checked

private def box30328_7_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram199_right.bind (run row30328Orientation.signs 8 0x71303120327072a065b772b5a0b5ba75))).map Grid.toRows)
private def box30328_7_gram203_run0 : Option (Grid 12) := box30328_7_gram203_run0Rows.map Grid.ofRows
private theorem box30328_7_gram203_run0_eq : (box30328_7_gram199_right.bind (run row30328Orientation.signs 8 0x71303120327072a065b772b5a0b5ba75)) = box30328_7_gram203_run0 := by decide +kernel

private theorem box30328_7_gram203_run : box30328_7_gram199_right.bind (run row30328Orientation.signs 8 0x71303120327072a065b772b5a0b5ba75) = box30328_7_gram203_run0 :=
  box30328_7_gram203_run0_eq

private def box30328_7_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram203_run0 0 0 0 5 (193521922599602) false).map Grid.toRows)
private def box30328_7_gram203_left : Option (Grid 12) := box30328_7_gram203_leftRows.map Grid.ofRows
private theorem box30328_7_gram203_left_eq : splitChild? row30328Orientation.signs box30328_7_gram203_run0 0 0 0 5 (193521922599602) false = box30328_7_gram203_left := by decide +kernel

private def box30328_7_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram203_run0 0 0 0 5 (193521922599602) true).map Grid.toRows)
private def box30328_7_gram203_right : Option (Grid 12) := box30328_7_gram203_rightRows.map Grid.ofRows
private theorem box30328_7_gram203_right_eq : splitChild? row30328Orientation.signs box30328_7_gram203_run0 0 0 0 5 (193521922599602) true = box30328_7_gram203_right := by decide +kernel

private def box30328_7_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram203_left.bind (run row30328Orientation.signs 32 0x918498729172817271b082a08730a8b782b680b68675807397a26572a0726072b052b271721092a6a2b572b5b1a571a5b2758765a6726572a172b27165207120721072b571a5a1526052b2512150))).map Grid.toRows)
private def box30328_7_gram204_run0 : Option (Grid 12) := box30328_7_gram204_run0Rows.map Grid.ofRows
private theorem box30328_7_gram204_run0_eq : (box30328_7_gram203_left.bind (run row30328Orientation.signs 32 0x918498729172817271b082a08730a8b782b680b68675807397a26572a0726072b052b271721092a6a2b572b5b1a571a5b2758765a6726572a172b27165207120721072b571a5a1526052b2512150)) = box30328_7_gram204_run0 := by decide +kernel

private def box30328_7_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram204_run0.bind (run row30328Orientation.signs 7 0x918498729172817271b082a08730))).map Grid.toRows)
private def box30328_7_gram204_run32 : Option (Grid 12) := box30328_7_gram204_run32Rows.map Grid.ofRows
private theorem box30328_7_gram204_run32_eq : (box30328_7_gram204_run0.bind (run row30328Orientation.signs 7 0x918498729172817271b082a08730)) = box30328_7_gram204_run32 := by decide +kernel

private theorem box30328_7_gram204_run : box30328_7_gram203_left.bind (run row30328Orientation.signs 39 0x918498729172817271b082a08730a8b782b680b68675807397a26572a0726072b052b271721092a6a2b572b5b1a571a5b2758765a6726572a172b27165207120721072b571a5a1526052b2512150) = box30328_7_gram204_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x918498729172817271b082a08730a8b782b680b68675807397a26572a0726072b052b271721092a6a2b572b5b1a571a5b2758765a6726572a172b27165207120721072b571a5a1526052b2512150 box30328_7_gram204_run0_eq (box30328_7_gram204_run32_eq)

def box30328_7_gram204 : Tree 12 := .close 39 0x918498729172817271b082a08730a8b782b680b68675807397a26572a0726072b052b271721092a6a2b572b5b1a571a5b2758765a6726572a172b27165207120721072b571a5a1526052b2512150
private theorem box30328_7_gram204_checked : box30328_7_gram204.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram203_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram204_run (by decide +kernel)

private def box30328_7_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram203_right.bind (run row30328Orientation.signs 32 0x805353828270876087305310321082b686738073805282a031708760873063b8a8b782b680b6a2b5807386533172a0726072b052b271b071a051637071306520b3105310721063b8b37672b5b1a571a586758765a17231726072b052b271b07163703270652071207210b3a772b5b1a571a56372a1726072b052b27132707120721072b571a5a152b2512150))).map Grid.toRows)
private def box30328_7_gram205_run0 : Option (Grid 12) := box30328_7_gram205_run0Rows.map Grid.ofRows
private theorem box30328_7_gram205_run0_eq : (box30328_7_gram203_right.bind (run row30328Orientation.signs 32 0x805353828270876087305310321082b686738073805282a031708760873063b8a8b782b680b6a2b5807386533172a0726072b052b271b071a051637071306520b3105310721063b8b37672b5b1a571a586758765a17231726072b052b271b07163703270652071207210b3a772b5b1a571a56372a1726072b052b27132707120721072b571a5a152b2512150)) = box30328_7_gram205_run0 := by decide +kernel

private def box30328_7_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram205_run0.bind (run row30328Orientation.signs 32 0x805353828270876087305310321082b686738073805282a031708760873063b8a8b782b680b6a2b5807386533172a0726072b052b271b071a051637071306520b3105310721063b8b37672b5))).map Grid.toRows)
private def box30328_7_gram205_run32 : Option (Grid 12) := box30328_7_gram205_run32Rows.map Grid.ofRows
private theorem box30328_7_gram205_run32_eq : (box30328_7_gram205_run0.bind (run row30328Orientation.signs 32 0x805353828270876087305310321082b686738073805282a031708760873063b8a8b782b680b6a2b5807386533172a0726072b052b271b071a051637071306520b3105310721063b8b37672b5)) = box30328_7_gram205_run32 := by decide +kernel

private def box30328_7_gram205_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram205_run32.bind (run row30328Orientation.signs 6 0x805353828270876087305310))).map Grid.toRows)
private def box30328_7_gram205_run64 : Option (Grid 12) := box30328_7_gram205_run64Rows.map Grid.ofRows
private theorem box30328_7_gram205_run64_eq : (box30328_7_gram205_run32.bind (run row30328Orientation.signs 6 0x805353828270876087305310)) = box30328_7_gram205_run64 := by decide +kernel

private theorem box30328_7_gram205_run : box30328_7_gram203_right.bind (run row30328Orientation.signs 70 0x805353828270876087305310321082b686738073805282a031708760873063b8a8b782b680b6a2b5807386533172a0726072b052b271b071a051637071306520b3105310721063b8b37672b5b1a571a586758765a17231726072b052b271b07163703270652071207210b3a772b5b1a571a56372a1726072b052b27132707120721072b571a5a152b2512150) = box30328_7_gram205_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0x805353828270876087305310321082b686738073805282a031708760873063b8a8b782b680b6a2b5807386533172a0726072b052b271b071a051637071306520b3105310721063b8b37672b5b1a571a586758765a17231726072b052b271b07163703270652071207210b3a772b5b1a571a56372a1726072b052b27132707120721072b571a5a152b2512150 box30328_7_gram205_run0_eq (run_from_eq row30328Orientation.signs 32 6 0x805353828270876087305310321082b686738073805282a031708760873063b8a8b782b680b6a2b5807386533172a0726072b052b271b071a051637071306520b3105310721063b8b37672b5 box30328_7_gram205_run32_eq (box30328_7_gram205_run64_eq))

def box30328_7_gram205 : Tree 12 := .close 70 0x805353828270876087305310321082b686738073805282a031708760873063b8a8b782b680b6a2b5807386533172a0726072b052b271b071a051637071306520b3105310721063b8b37672b5b1a571a586758765a17231726072b052b271b07163703270652071207210b3a772b5b1a571a56372a1726072b052b27132707120721072b571a5a152b2512150
private theorem box30328_7_gram205_checked : box30328_7_gram205.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram203_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram205_run (by decide +kernel)

def box30328_7_gram203 : Tree 12 := .split 8 0x71303120327072a065b772b5a0b5ba75 0 5 (193521922599602) box30328_7_gram204 box30328_7_gram205
private theorem box30328_7_gram203_checked : box30328_7_gram203.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram199_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram203_run box30328_7_gram203_left_eq box30328_7_gram203_right_eq box30328_7_gram204_checked box30328_7_gram205_checked

def box30328_7_gram199 : Tree 12 := .split 0 0x0 5 7 (-137600055727039) box30328_7_gram200 box30328_7_gram203
private theorem box30328_7_gram199_checked : box30328_7_gram199.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram198_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram199_run box30328_7_gram199_left_eq box30328_7_gram199_right_eq box30328_7_gram200_checked box30328_7_gram203_checked

private def box30328_7_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram198_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_7_gram206_run0 : Option (Grid 12) := box30328_7_gram206_run0Rows.map Grid.ofRows
private theorem box30328_7_gram206_run0_eq : (box30328_7_gram198_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_7_gram206_run0 := by decide +kernel

private theorem box30328_7_gram206_run : box30328_7_gram198_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_7_gram206_run0 :=
  box30328_7_gram206_run0_eq

private def box30328_7_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram206_run0 0 0 5 7 (-137600055727039) false).map Grid.toRows)
private def box30328_7_gram206_left : Option (Grid 12) := box30328_7_gram206_leftRows.map Grid.ofRows
private theorem box30328_7_gram206_left_eq : splitChild? row30328Orientation.signs box30328_7_gram206_run0 0 0 5 7 (-137600055727039) false = box30328_7_gram206_left := by decide +kernel

private def box30328_7_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram206_run0 0 0 5 7 (-137600055727039) true).map Grid.toRows)
private def box30328_7_gram206_right : Option (Grid 12) := box30328_7_gram206_rightRows.map Grid.ofRows
private theorem box30328_7_gram206_right_eq : splitChild? row30328Orientation.signs box30328_7_gram206_run0 0 0 5 7 (-137600055727039) true = box30328_7_gram206_right := by decide +kernel

private def box30328_7_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram206_left.bind (run row30328Orientation.signs 23 0x3172713071a563723172a1b032708230a8b772b571a58073b05287b0a1b0b2a03270b0a772b5a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_7_gram207_run0 : Option (Grid 12) := box30328_7_gram207_run0Rows.map Grid.ofRows
private theorem box30328_7_gram207_run0_eq : (box30328_7_gram206_left.bind (run row30328Orientation.signs 23 0x3172713071a563723172a1b032708230a8b772b571a58073b05287b0a1b0b2a03270b0a772b5a0b5b0a5ba75b075)) = box30328_7_gram207_run0 := by decide +kernel

private theorem box30328_7_gram207_run : box30328_7_gram206_left.bind (run row30328Orientation.signs 23 0x3172713071a563723172a1b032708230a8b772b571a58073b05287b0a1b0b2a03270b0a772b5a0b5b0a5ba75b075) = box30328_7_gram207_run0 :=
  box30328_7_gram207_run0_eq

private def box30328_7_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram207_run0 0 0 0 5 (193521922599602) false).map Grid.toRows)
private def box30328_7_gram207_left : Option (Grid 12) := box30328_7_gram207_leftRows.map Grid.ofRows
private theorem box30328_7_gram207_left_eq : splitChild? row30328Orientation.signs box30328_7_gram207_run0 0 0 0 5 (193521922599602) false = box30328_7_gram207_left := by decide +kernel

private def box30328_7_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram207_run0 0 0 0 5 (193521922599602) true).map Grid.toRows)
private def box30328_7_gram207_right : Option (Grid 12) := box30328_7_gram207_rightRows.map Grid.ofRows
private theorem box30328_7_gram207_right_eq : splitChild? row30328Orientation.signs box30328_7_gram207_run0 0 0 0 5 (193521922599602) true = box30328_7_gram207_right := by decide +kernel

private def box30328_7_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram207_left.bind (run row30328Orientation.signs 32 0x852082b68073865387628052653263b882b6867387538253725182a05310321063b886706370317071306520b310a0b5a85331726072b052725132707250215071305310))).map Grid.toRows)
private def box30328_7_gram208_run0 : Option (Grid 12) := box30328_7_gram208_run0Rows.map Grid.ofRows
private theorem box30328_7_gram208_run0_eq : (box30328_7_gram207_left.bind (run row30328Orientation.signs 32 0x852082b68073865387628052653263b882b6867387538253725182a05310321063b886706370317071306520b310a0b5a85331726072b052725132707250215071305310)) = box30328_7_gram208_run0 := by decide +kernel

private def box30328_7_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram208_run0.bind (run row30328Orientation.signs 2 0x852082b6))).map Grid.toRows)
private def box30328_7_gram208_run32 : Option (Grid 12) := box30328_7_gram208_run32Rows.map Grid.ofRows
private theorem box30328_7_gram208_run32_eq : (box30328_7_gram208_run0.bind (run row30328Orientation.signs 2 0x852082b6)) = box30328_7_gram208_run32 := by decide +kernel

private theorem box30328_7_gram208_run : box30328_7_gram207_left.bind (run row30328Orientation.signs 34 0x852082b68073865387628052653263b882b6867387538253725182a05310321063b886706370317071306520b310a0b5a85331726072b052725132707250215071305310) = box30328_7_gram208_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x852082b68073865387628052653263b882b6867387538253725182a05310321063b886706370317071306520b310a0b5a85331726072b052725132707250215071305310 box30328_7_gram208_run0_eq (box30328_7_gram208_run32_eq)

def box30328_7_gram208 : Tree 12 := .close 34 0x852082b68073865387628052653263b882b6867387538253725182a05310321063b886706370317071306520b310a0b5a85331726072b052725132707250215071305310
private theorem box30328_7_gram208_checked : box30328_7_gram208.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram207_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram208_run (by decide +kernel)

private def box30328_7_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram207_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_7_gram209_run0 : Option (Grid 12) := box30328_7_gram209_run0Rows.map Grid.ofRows
private theorem box30328_7_gram209_run0_eq : (box30328_7_gram207_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_7_gram209_run0 := by decide +kernel

private theorem box30328_7_gram209_run : box30328_7_gram207_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_7_gram209_run0 :=
  box30328_7_gram209_run0_eq

def box30328_7_gram209 : Tree 12 := .close 1 0x7150
private theorem box30328_7_gram209_checked : box30328_7_gram209.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram207_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram209_run (by decide +kernel)

def box30328_7_gram207 : Tree 12 := .split 23 0x3172713071a563723172a1b032708230a8b772b571a58073b05287b0a1b0b2a03270b0a772b5a0b5b0a5ba75b075 0 5 (193521922599602) box30328_7_gram208 box30328_7_gram209
private theorem box30328_7_gram207_checked : box30328_7_gram207.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram206_left = true :=
  Tree.checkToFrom_split_eq box30328_7_gram207_run box30328_7_gram207_left_eq box30328_7_gram207_right_eq box30328_7_gram208_checked box30328_7_gram209_checked

private def box30328_7_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram206_right.bind (run row30328Orientation.signs 32 0x63b8b37672b5a0b571a586756072b052a1b0b2a072a03270652063b8b37672b5a0b5b0a58675b052b2a063706072b052b2a072a0652072b5a0b5b0a56072b052b2a072b5a0b5b052b2a06372b052b2a0327072b5a0b5b0a58073b2a072a065b7b3a7b0a787b5a0b5b0a5ba75))).map Grid.toRows)
private def box30328_7_gram210_run0 : Option (Grid 12) := box30328_7_gram210_run0Rows.map Grid.ofRows
private theorem box30328_7_gram210_run0_eq : (box30328_7_gram206_right.bind (run row30328Orientation.signs 32 0x63b8b37672b5a0b571a586756072b052a1b0b2a072a03270652063b8b37672b5a0b5b0a58675b052b2a063706072b052b2a072a0652072b5a0b5b0a56072b052b2a072b5a0b5b052b2a06372b052b2a0327072b5a0b5b0a58073b2a072a065b7b3a7b0a787b5a0b5b0a5ba75)) = box30328_7_gram210_run0 := by decide +kernel

private def box30328_7_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram210_run0.bind (run row30328Orientation.signs 22 0x63b8b37672b5a0b571a586756072b052a1b0b2a072a03270652063b8b37672b5a0b5b0a58675b052b2a06370))).map Grid.toRows)
private def box30328_7_gram210_run32 : Option (Grid 12) := box30328_7_gram210_run32Rows.map Grid.ofRows
private theorem box30328_7_gram210_run32_eq : (box30328_7_gram210_run0.bind (run row30328Orientation.signs 22 0x63b8b37672b5a0b571a586756072b052a1b0b2a072a03270652063b8b37672b5a0b5b0a58675b052b2a06370)) = box30328_7_gram210_run32 := by decide +kernel

private theorem box30328_7_gram210_run : box30328_7_gram206_right.bind (run row30328Orientation.signs 54 0x63b8b37672b5a0b571a586756072b052a1b0b2a072a03270652063b8b37672b5a0b5b0a58675b052b2a063706072b052b2a072a0652072b5a0b5b0a56072b052b2a072b5a0b5b052b2a06372b052b2a0327072b5a0b5b0a58073b2a072a065b7b3a7b0a787b5a0b5b0a5ba75) = box30328_7_gram210_run32 :=
  run_from_eq row30328Orientation.signs 32 22 0x63b8b37672b5a0b571a586756072b052a1b0b2a072a03270652063b8b37672b5a0b5b0a58675b052b2a063706072b052b2a072a0652072b5a0b5b0a56072b052b2a072b5a0b5b052b2a06372b052b2a0327072b5a0b5b0a58073b2a072a065b7b3a7b0a787b5a0b5b0a5ba75 box30328_7_gram210_run0_eq (box30328_7_gram210_run32_eq)

private def box30328_7_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram210_run32 0 0 0 5 (193521922599602) false).map Grid.toRows)
private def box30328_7_gram210_left : Option (Grid 12) := box30328_7_gram210_leftRows.map Grid.ofRows
private theorem box30328_7_gram210_left_eq : splitChild? row30328Orientation.signs box30328_7_gram210_run32 0 0 0 5 (193521922599602) false = box30328_7_gram210_left := by decide +kernel

private def box30328_7_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_7_gram210_run32 0 0 0 5 (193521922599602) true).map Grid.toRows)
private def box30328_7_gram210_right : Option (Grid 12) := box30328_7_gram210_rightRows.map Grid.ofRows
private theorem box30328_7_gram210_right_eq : splitChild? row30328Orientation.signs box30328_7_gram210_run32 0 0 0 5 (193521922599602) true = box30328_7_gram210_right := by decide +kernel

private def box30328_7_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram210_left.bind (run row30328Orientation.signs 32 0x8532327072607630723082b6537632766385607372638653825365325310321063b8867382a0637031707130b31063b8a8b7b1a5a175876586738073a85331726072b052b25172a06370327071306520b310531063b8a2b572b5a0b5b1a571a5b0a58675a175876531726072b052a1b0b2a072a03270823071306520b310a2b572b5a0b5b1a571a531726072b052a1b0b2a072a032707130a2b572b5a0b571a5b052a1b0b2a072a03120a0b5b0a5b052b2a02150))).map Grid.toRows)
private def box30328_7_gram211_run0 : Option (Grid 12) := box30328_7_gram211_run0Rows.map Grid.ofRows
private theorem box30328_7_gram211_run0_eq : (box30328_7_gram210_left.bind (run row30328Orientation.signs 32 0x8532327072607630723082b6537632766385607372638653825365325310321063b8867382a0637031707130b31063b8a8b7b1a5a175876586738073a85331726072b052b25172a06370327071306520b310531063b8a2b572b5a0b5b1a571a5b0a58675a175876531726072b052a1b0b2a072a03270823071306520b310a2b572b5a0b5b1a571a531726072b052a1b0b2a072a032707130a2b572b5a0b571a5b052a1b0b2a072a03120a0b5b0a5b052b2a02150)) = box30328_7_gram211_run0 := by decide +kernel

private def box30328_7_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram211_run0.bind (run row30328Orientation.signs 32 0x8532327072607630723082b6537632766385607372638653825365325310321063b8867382a0637031707130b31063b8a8b7b1a5a175876586738073a85331726072b052b25172a06370327071306520b310531063b8a2b572b5a0b5b1a571a5b0a58675a175876531726072b052a1b0b2a072a0))).map Grid.toRows)
private def box30328_7_gram211_run32 : Option (Grid 12) := box30328_7_gram211_run32Rows.map Grid.ofRows
private theorem box30328_7_gram211_run32_eq : (box30328_7_gram211_run0.bind (run row30328Orientation.signs 32 0x8532327072607630723082b6537632766385607372638653825365325310321063b8867382a0637031707130b31063b8a8b7b1a5a175876586738073a85331726072b052b25172a06370327071306520b310531063b8a2b572b5a0b5b1a571a5b0a58675a175876531726072b052a1b0b2a072a0)) = box30328_7_gram211_run32 := by decide +kernel

private def box30328_7_gram211_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram211_run32.bind (run row30328Orientation.signs 26 0x8532327072607630723082b6537632766385607372638653825365325310321063b8867382a0637031707130b31063b8a8b7b1a5))).map Grid.toRows)
private def box30328_7_gram211_run64 : Option (Grid 12) := box30328_7_gram211_run64Rows.map Grid.ofRows
private theorem box30328_7_gram211_run64_eq : (box30328_7_gram211_run32.bind (run row30328Orientation.signs 26 0x8532327072607630723082b6537632766385607372638653825365325310321063b8867382a0637031707130b31063b8a8b7b1a5)) = box30328_7_gram211_run64 := by decide +kernel

private theorem box30328_7_gram211_run : box30328_7_gram210_left.bind (run row30328Orientation.signs 90 0x8532327072607630723082b6537632766385607372638653825365325310321063b8867382a0637031707130b31063b8a8b7b1a5a175876586738073a85331726072b052b25172a06370327071306520b310531063b8a2b572b5a0b5b1a571a5b0a58675a175876531726072b052a1b0b2a072a03270823071306520b310a2b572b5a0b5b1a571a531726072b052a1b0b2a072a032707130a2b572b5a0b571a5b052a1b0b2a072a03120a0b5b0a5b052b2a02150) = box30328_7_gram211_run64 :=
  run_from_eq row30328Orientation.signs 32 58 0x8532327072607630723082b6537632766385607372638653825365325310321063b8867382a0637031707130b31063b8a8b7b1a5a175876586738073a85331726072b052b25172a06370327071306520b310531063b8a2b572b5a0b5b1a571a5b0a58675a175876531726072b052a1b0b2a072a03270823071306520b310a2b572b5a0b5b1a571a531726072b052a1b0b2a072a032707130a2b572b5a0b571a5b052a1b0b2a072a03120a0b5b0a5b052b2a02150 box30328_7_gram211_run0_eq (run_from_eq row30328Orientation.signs 32 26 0x8532327072607630723082b6537632766385607372638653825365325310321063b8867382a0637031707130b31063b8a8b7b1a5a175876586738073a85331726072b052b25172a06370327071306520b310531063b8a2b572b5a0b5b1a571a5b0a58675a175876531726072b052a1b0b2a072a0 box30328_7_gram211_run32_eq (box30328_7_gram211_run64_eq))

def box30328_7_gram211 : Tree 12 := .close 90 0x8532327072607630723082b6537632766385607372638653825365325310321063b8867382a0637031707130b31063b8a8b7b1a5a175876586738073a85331726072b052b25172a06370327071306520b310531063b8a2b572b5a0b5b1a571a5b0a58675a175876531726072b052a1b0b2a072a03270823071306520b310a2b572b5a0b5b1a571a531726072b052a1b0b2a072a032707130a2b572b5a0b571a5b052a1b0b2a072a03120a0b5b0a5b052b2a02150
private theorem box30328_7_gram211_checked : box30328_7_gram211.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram210_left = true :=
  Tree.checkToFrom_close_eq box30328_7_gram211_run (by decide +kernel)

private def box30328_7_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram210_right.bind (run row30328Orientation.signs 32 0x768086708730762072858765807360736072805287b082a072a08730652063b882b6b376a2b5a0b5b0a5867380736073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5a0b5b0a586738073a853a37231726072b0528052b2a082a072a0637032707130531063b882b6b376a2b572b5a0b571a5b0a5876586738073a853a17231726072b052b2a072a0637032708230713065203120531063b8a8b7a3b7b37672b5a0b571a5b0a58675876531726072a152b052b25172a0637032702150713065203120))).map Grid.toRows)
private def box30328_7_gram212_run0 : Option (Grid 12) := box30328_7_gram212_run0Rows.map Grid.ofRows
private theorem box30328_7_gram212_run0_eq : (box30328_7_gram210_right.bind (run row30328Orientation.signs 32 0x768086708730762072858765807360736072805287b082a072a08730652063b882b6b376a2b5a0b5b0a5867380736073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5a0b5b0a586738073a853a37231726072b0528052b2a082a072a0637032707130531063b882b6b376a2b572b5a0b571a5b0a5876586738073a853a17231726072b052b2a072a0637032708230713065203120531063b8a8b7a3b7b37672b5a0b571a5b0a58675876531726072a152b052b25172a0637032702150713065203120)) = box30328_7_gram212_run0 := by decide +kernel

private def box30328_7_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram212_run0.bind (run row30328Orientation.signs 32 0x768086708730762072858765807360736072805287b082a072a08730652063b882b6b376a2b5a0b5b0a5867380736073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5a0b5b0a586738073a853a37231726072b0528052b2a082a072a0637032707130531063b882b6b376a2b572b5a0b571a5b0a5876586738073a853a17231726072))).map Grid.toRows)
private def box30328_7_gram212_run32 : Option (Grid 12) := box30328_7_gram212_run32Rows.map Grid.ofRows
private theorem box30328_7_gram212_run32_eq : (box30328_7_gram212_run0.bind (run row30328Orientation.signs 32 0x768086708730762072858765807360736072805287b082a072a08730652063b882b6b376a2b5a0b5b0a5867380736073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5a0b5b0a586738073a853a37231726072b0528052b2a082a072a0637032707130531063b882b6b376a2b572b5a0b571a5b0a5876586738073a853a17231726072)) = box30328_7_gram212_run32 := by decide +kernel

private def box30328_7_gram212_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram212_run32.bind (run row30328Orientation.signs 32 0x768086708730762072858765807360736072805287b082a072a08730652063b882b6b376a2b5a0b5b0a5867380736073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5))).map Grid.toRows)
private def box30328_7_gram212_run64 : Option (Grid 12) := box30328_7_gram212_run64Rows.map Grid.ofRows
private theorem box30328_7_gram212_run64_eq : (box30328_7_gram212_run32.bind (run row30328Orientation.signs 32 0x768086708730762072858765807360736072805287b082a072a08730652063b882b6b376a2b5a0b5b0a5867380736073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5)) = box30328_7_gram212_run64 := by decide +kernel

private def box30328_7_gram212_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_7_gram212_run64.bind (run row30328Orientation.signs 7 0x7680867087307620728587658073))).map Grid.toRows)
private def box30328_7_gram212_run96 : Option (Grid 12) := box30328_7_gram212_run96Rows.map Grid.ofRows
private theorem box30328_7_gram212_run96_eq : (box30328_7_gram212_run64.bind (run row30328Orientation.signs 7 0x7680867087307620728587658073)) = box30328_7_gram212_run96 := by decide +kernel

private theorem box30328_7_gram212_run : box30328_7_gram210_right.bind (run row30328Orientation.signs 103 0x768086708730762072858765807360736072805287b082a072a08730652063b882b6b376a2b5a0b5b0a5867380736073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5a0b5b0a586738073a853a37231726072b0528052b2a082a072a0637032707130531063b882b6b376a2b572b5a0b571a5b0a5876586738073a853a17231726072b052b2a072a0637032708230713065203120531063b8a8b7a3b7b37672b5a0b571a5b0a58675876531726072a152b052b25172a0637032702150713065203120) = box30328_7_gram212_run96 :=
  run_from_eq row30328Orientation.signs 32 71 0x768086708730762072858765807360736072805287b082a072a08730652063b882b6b376a2b5a0b5b0a5867380736073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5a0b5b0a586738073a853a37231726072b0528052b2a082a072a0637032707130531063b882b6b376a2b572b5a0b571a5b0a5876586738073a853a17231726072b052b2a072a0637032708230713065203120531063b8a8b7a3b7b37672b5a0b571a5b0a58675876531726072a152b052b25172a0637032702150713065203120 box30328_7_gram212_run0_eq (run_from_eq row30328Orientation.signs 32 39 0x768086708730762072858765807360736072805287b082a072a08730652063b882b6b376a2b5a0b5b0a5867380736073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5a0b5b0a586738073a853a37231726072b0528052b2a082a072a0637032707130531063b882b6b376a2b572b5a0b571a5b0a5876586738073a853a17231726072 box30328_7_gram212_run32_eq (run_from_eq row30328Orientation.signs 32 7 0x768086708730762072858765807360736072805287b082a072a08730652063b882b6b376a2b5a0b5b0a5867380736073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5 box30328_7_gram212_run64_eq (box30328_7_gram212_run96_eq)))

def box30328_7_gram212 : Tree 12 := .close 103 0x768086708730762072858765807360736072805287b082a072a08730652063b882b6b376a2b5a0b5b0a5867380736073a8536072b052805287b0b2a082a072a063708730531063b882b6b376a2b5a0b5b0a586738073a853a37231726072b0528052b2a082a072a0637032707130531063b882b6b376a2b572b5a0b571a5b0a5876586738073a853a17231726072b052b2a072a0637032708230713065203120531063b8a8b7a3b7b37672b5a0b571a5b0a58675876531726072a152b052b25172a0637032702150713065203120
private theorem box30328_7_gram212_checked : box30328_7_gram212.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram210_right = true :=
  Tree.checkToFrom_close_eq box30328_7_gram212_run (by decide +kernel)

def box30328_7_gram210 : Tree 12 := .split 54 0x63b8b37672b5a0b571a586756072b052a1b0b2a072a03270652063b8b37672b5a0b5b0a58675b052b2a063706072b052b2a072a0652072b5a0b5b0a56072b052b2a072b5a0b5b052b2a06372b052b2a0327072b5a0b5b0a58073b2a072a065b7b3a7b0a787b5a0b5b0a5ba75 0 5 (193521922599602) box30328_7_gram211 box30328_7_gram212
private theorem box30328_7_gram210_checked : box30328_7_gram210.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram206_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram210_run box30328_7_gram210_left_eq box30328_7_gram210_right_eq box30328_7_gram211_checked box30328_7_gram212_checked

def box30328_7_gram206 : Tree 12 := .split 1 0xa073 5 7 (-137600055727039) box30328_7_gram207 box30328_7_gram210
private theorem box30328_7_gram206_checked : box30328_7_gram206.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram198_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram206_run box30328_7_gram206_left_eq box30328_7_gram206_right_eq box30328_7_gram207_checked box30328_7_gram210_checked

def box30328_7_gram198 : Tree 12 := .split 2 0xb2512150 0 7 (87828585099816) box30328_7_gram199 box30328_7_gram206
theorem box30328_7_gram198_checked : box30328_7_gram198.checkToFrom row30328Orientation.signs (fun _ => false) box30328_7_gram178_right = true :=
  Tree.checkToFrom_split_eq box30328_7_gram198_run box30328_7_gram198_left_eq box30328_7_gram198_right_eq box30328_7_gram199_checked box30328_7_gram206_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
