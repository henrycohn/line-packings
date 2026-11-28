module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box15.Bounds

/-! # Gram checks for row 30654 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30654_15_gram1_run : box30654_15_gram0_left.bind (run row30654Orientation.signs 0 0x0) = box30654_15_gram0_left :=
  run_from_zero row30654Orientation.signs 0 box30654_15_gram0_left

private def box30654_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_15_gram0_left 0 0 6 8 (-115344141586572) false).map Grid.toRows)
private def box30654_15_gram1_left : Option (Grid 12) := box30654_15_gram1_leftRows.map Grid.ofRows
private theorem box30654_15_gram1_left_eq : splitChild? row30654Orientation.signs box30654_15_gram0_left 0 0 6 8 (-115344141586572) false = box30654_15_gram1_left := by decide +kernel

private def box30654_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_15_gram0_left 0 0 6 8 (-115344141586572) true).map Grid.toRows)
private def box30654_15_gram1_right : Option (Grid 12) := box30654_15_gram1_rightRows.map Grid.ofRows
private theorem box30654_15_gram1_right_eq : splitChild? row30654Orientation.signs box30654_15_gram0_left 0 0 6 8 (-115344141586572) true = box30654_15_gram1_right := by decide +kernel

private def box30654_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram1_left.bind (run row30654Orientation.signs 32 0x63b853b863a853a8a586a38686b3b86363a8a36586b363a8a36563a8a586a38486b3847263a882b6a38486b3847263a882b6a38486b3847263a882b6a38486b3847263a882b6a38486b3847263a882b686b363a886b363a8a38486b3847263b863a882a6))).map Grid.toRows)
private def box30654_15_gram2_run0 : Option (Grid 12) := box30654_15_gram2_run0Rows.map Grid.ofRows
private theorem box30654_15_gram2_run0_eq : (box30654_15_gram1_left.bind (run row30654Orientation.signs 32 0x63b853b863a853a8a586a38686b3b86363a8a36586b363a8a36563a8a586a38486b3847263a882b6a38486b3847263a882b6a38486b3847263a882b6a38486b3847263a882b6a38486b3847263a882b686b363a886b363a8a38486b3847263b863a882a6)) = box30654_15_gram2_run0 := by decide +kernel

private def box30654_15_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram2_run0.bind (run row30654Orientation.signs 18 0x63b853b863a853a8a586a38686b3b86363a8a36586b363a8a36563a8a586a38486b38472))).map Grid.toRows)
private def box30654_15_gram2_run32 : Option (Grid 12) := box30654_15_gram2_run32Rows.map Grid.ofRows
private theorem box30654_15_gram2_run32_eq : (box30654_15_gram2_run0.bind (run row30654Orientation.signs 18 0x63b853b863a853a8a586a38686b3b86363a8a36586b363a8a36563a8a586a38486b38472)) = box30654_15_gram2_run32 := by decide +kernel

private theorem box30654_15_gram2_run : box30654_15_gram1_left.bind (run row30654Orientation.signs 50 0x63b853b863a853a8a586a38686b3b86363a8a36586b363a8a36563a8a586a38486b3847263a882b6a38486b3847263a882b6a38486b3847263a882b6a38486b3847263a882b6a38486b3847263a882b686b363a886b363a8a38486b3847263b863a882a6) = box30654_15_gram2_run32 :=
  run_from_eq row30654Orientation.signs 32 18 0x63b853b863a853a8a586a38686b3b86363a8a36586b363a8a36563a8a586a38486b3847263a882b6a38486b3847263a882b6a38486b3847263a882b6a38486b3847263a882b6a38486b3847263a882b686b363a886b363a8a38486b3847263b863a882a6 box30654_15_gram2_run0_eq (box30654_15_gram2_run32_eq)

private def box30654_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_15_gram2_run32 0 0 6 7 (67223929102901) false).map Grid.toRows)
private def box30654_15_gram2_left : Option (Grid 12) := box30654_15_gram2_leftRows.map Grid.ofRows
private theorem box30654_15_gram2_left_eq : splitChild? row30654Orientation.signs box30654_15_gram2_run32 0 0 6 7 (67223929102901) false = box30654_15_gram2_left := by decide +kernel

private def box30654_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_15_gram2_run32 0 0 6 7 (67223929102901) true).map Grid.toRows)
private def box30654_15_gram2_right : Option (Grid 12) := box30654_15_gram2_rightRows.map Grid.ofRows
private theorem box30654_15_gram2_right_eq : splitChild? row30654Orientation.signs box30654_15_gram2_run32 0 0 6 7 (67223929102901) true = box30654_15_gram2_right := by decide +kernel

private def box30654_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram2_left.bind (run row30654Orientation.signs 1 0xb762))).map Grid.toRows)
private def box30654_15_gram3_run0 : Option (Grid 12) := box30654_15_gram3_run0Rows.map Grid.ofRows
private theorem box30654_15_gram3_run0_eq : (box30654_15_gram2_left.bind (run row30654Orientation.signs 1 0xb762)) = box30654_15_gram3_run0 := by decide +kernel

private theorem box30654_15_gram3_run : box30654_15_gram2_left.bind (run row30654Orientation.signs 1 0xb762) = box30654_15_gram3_run0 :=
  box30654_15_gram3_run0_eq

def box30654_15_gram3 : Tree 12 := .close 1 0xb762
private theorem box30654_15_gram3_checked : box30654_15_gram3.checkToFrom row30654Orientation.signs (fun _ => false) box30654_15_gram2_left = true :=
  Tree.checkToFrom_close_eq box30654_15_gram3_run (by decide +kernel)

private def box30654_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram2_right.bind (run row30654Orientation.signs 2 0xa8638653))).map Grid.toRows)
private def box30654_15_gram4_run0 : Option (Grid 12) := box30654_15_gram4_run0Rows.map Grid.ofRows
private theorem box30654_15_gram4_run0_eq : (box30654_15_gram2_right.bind (run row30654Orientation.signs 2 0xa8638653)) = box30654_15_gram4_run0 := by decide +kernel

private theorem box30654_15_gram4_run : box30654_15_gram2_right.bind (run row30654Orientation.signs 2 0xa8638653) = box30654_15_gram4_run0 :=
  box30654_15_gram4_run0_eq

def box30654_15_gram4 : Tree 12 := .close 2 0xa8638653
private theorem box30654_15_gram4_checked : box30654_15_gram4.checkToFrom row30654Orientation.signs (fun _ => false) box30654_15_gram2_right = true :=
  Tree.checkToFrom_close_eq box30654_15_gram4_run (by decide +kernel)

def box30654_15_gram2 : Tree 12 := .split 50 0x63b853b863a853a8a586a38686b3b86363a8a36586b363a8a36563a8a586a38486b3847263a882b6a38486b3847263a882b6a38486b3847263a882b6a38486b3847263a882b6a38486b3847263a882b686b363a886b363a8a38486b3847263b863a882a6 6 7 (67223929102901) box30654_15_gram3 box30654_15_gram4
private theorem box30654_15_gram2_checked : box30654_15_gram2.checkToFrom row30654Orientation.signs (fun _ => false) box30654_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box30654_15_gram2_run box30654_15_gram2_left_eq box30654_15_gram2_right_eq box30654_15_gram3_checked box30654_15_gram4_checked

private theorem box30654_15_gram5_run : box30654_15_gram1_right.bind (run row30654Orientation.signs 0 0x0) = box30654_15_gram1_right :=
  run_from_zero row30654Orientation.signs 0 box30654_15_gram1_right

private def box30654_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_15_gram1_right 0 0 6 7 (72610256770087) false).map Grid.toRows)
private def box30654_15_gram5_left : Option (Grid 12) := box30654_15_gram5_leftRows.map Grid.ofRows
private theorem box30654_15_gram5_left_eq : splitChild? row30654Orientation.signs box30654_15_gram1_right 0 0 6 7 (72610256770087) false = box30654_15_gram5_left := by decide +kernel

private def box30654_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_15_gram1_right 0 0 6 7 (72610256770087) true).map Grid.toRows)
private def box30654_15_gram5_right : Option (Grid 12) := box30654_15_gram5_rightRows.map Grid.ofRows
private theorem box30654_15_gram5_right_eq : splitChild? row30654Orientation.signs box30654_15_gram1_right 0 0 6 7 (72610256770087) true = box30654_15_gram5_right := by decide +kernel

private def box30654_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram5_left.bind (run row30654Orientation.signs 2 0xb762b276))).map Grid.toRows)
private def box30654_15_gram6_run0 : Option (Grid 12) := box30654_15_gram6_run0Rows.map Grid.ofRows
private theorem box30654_15_gram6_run0_eq : (box30654_15_gram5_left.bind (run row30654Orientation.signs 2 0xb762b276)) = box30654_15_gram6_run0 := by decide +kernel

private theorem box30654_15_gram6_run : box30654_15_gram5_left.bind (run row30654Orientation.signs 2 0xb762b276) = box30654_15_gram6_run0 :=
  box30654_15_gram6_run0_eq

def box30654_15_gram6 : Tree 12 := .close 2 0xb762b276
private theorem box30654_15_gram6_checked : box30654_15_gram6.checkToFrom row30654Orientation.signs (fun _ => false) box30654_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box30654_15_gram6_run (by decide +kernel)

private def box30654_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram5_right.bind (run row30654Orientation.signs 4 0xb46264b764a7b276))).map Grid.toRows)
private def box30654_15_gram7_run0 : Option (Grid 12) := box30654_15_gram7_run0Rows.map Grid.ofRows
private theorem box30654_15_gram7_run0_eq : (box30654_15_gram5_right.bind (run row30654Orientation.signs 4 0xb46264b764a7b276)) = box30654_15_gram7_run0 := by decide +kernel

private theorem box30654_15_gram7_run : box30654_15_gram5_right.bind (run row30654Orientation.signs 4 0xb46264b764a7b276) = box30654_15_gram7_run0 :=
  box30654_15_gram7_run0_eq

private def box30654_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_15_gram7_run0 0 0 6 8 (-72610256770087) false).map Grid.toRows)
private def box30654_15_gram7_left : Option (Grid 12) := box30654_15_gram7_leftRows.map Grid.ofRows
private theorem box30654_15_gram7_left_eq : splitChild? row30654Orientation.signs box30654_15_gram7_run0 0 0 6 8 (-72610256770087) false = box30654_15_gram7_left := by decide +kernel

private def box30654_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_15_gram7_run0 0 0 6 8 (-72610256770087) true).map Grid.toRows)
private def box30654_15_gram7_right : Option (Grid 12) := box30654_15_gram7_rightRows.map Grid.ofRows
private theorem box30654_15_gram7_right_eq : splitChild? row30654Orientation.signs box30654_15_gram7_run0 0 0 6 8 (-72610256770087) true = box30654_15_gram7_right := by decide +kernel

private def box30654_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram7_left.bind (run row30654Orientation.signs 5 0x63a8a36563b863a8a586))).map Grid.toRows)
private def box30654_15_gram8_run0 : Option (Grid 12) := box30654_15_gram8_run0Rows.map Grid.ofRows
private theorem box30654_15_gram8_run0_eq : (box30654_15_gram7_left.bind (run row30654Orientation.signs 5 0x63a8a36563b863a8a586)) = box30654_15_gram8_run0 := by decide +kernel

private theorem box30654_15_gram8_run : box30654_15_gram7_left.bind (run row30654Orientation.signs 5 0x63a8a36563b863a8a586) = box30654_15_gram8_run0 :=
  box30654_15_gram8_run0_eq

private def box30654_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_15_gram8_run0 0 0 6 7 (93977199178329) false).map Grid.toRows)
private def box30654_15_gram8_left : Option (Grid 12) := box30654_15_gram8_leftRows.map Grid.ofRows
private theorem box30654_15_gram8_left_eq : splitChild? row30654Orientation.signs box30654_15_gram8_run0 0 0 6 7 (93977199178329) false = box30654_15_gram8_left := by decide +kernel

private def box30654_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_15_gram8_run0 0 0 6 7 (93977199178329) true).map Grid.toRows)
private def box30654_15_gram8_right : Option (Grid 12) := box30654_15_gram8_rightRows.map Grid.ofRows
private theorem box30654_15_gram8_right_eq : splitChild? row30654Orientation.signs box30654_15_gram8_run0 0 0 6 7 (93977199178329) true = box30654_15_gram8_right := by decide +kernel

private def box30654_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram8_left.bind (run row30654Orientation.signs 2 0x64b7b276))).map Grid.toRows)
private def box30654_15_gram9_run0 : Option (Grid 12) := box30654_15_gram9_run0Rows.map Grid.ofRows
private theorem box30654_15_gram9_run0_eq : (box30654_15_gram8_left.bind (run row30654Orientation.signs 2 0x64b7b276)) = box30654_15_gram9_run0 := by decide +kernel

private theorem box30654_15_gram9_run : box30654_15_gram8_left.bind (run row30654Orientation.signs 2 0x64b7b276) = box30654_15_gram9_run0 :=
  box30654_15_gram9_run0_eq

private def box30654_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_15_gram9_run0 0 0 6 8 (-93977199178330) false).map Grid.toRows)
private def box30654_15_gram9_left : Option (Grid 12) := box30654_15_gram9_leftRows.map Grid.ofRows
private theorem box30654_15_gram9_left_eq : splitChild? row30654Orientation.signs box30654_15_gram9_run0 0 0 6 8 (-93977199178330) false = box30654_15_gram9_left := by decide +kernel

private def box30654_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_15_gram9_run0 0 0 6 8 (-93977199178330) true).map Grid.toRows)
private def box30654_15_gram9_right : Option (Grid 12) := box30654_15_gram9_rightRows.map Grid.ofRows
private theorem box30654_15_gram9_right_eq : splitChild? row30654Orientation.signs box30654_15_gram9_run0 0 0 6 8 (-93977199178330) true = box30654_15_gram9_right := by decide +kernel

private def box30654_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram9_left.bind (run row30654Orientation.signs 9 0xba5363b8ba85a365b86363b863a853a8a586))).map Grid.toRows)
private def box30654_15_gram10_run0 : Option (Grid 12) := box30654_15_gram10_run0Rows.map Grid.ofRows
private theorem box30654_15_gram10_run0_eq : (box30654_15_gram9_left.bind (run row30654Orientation.signs 9 0xba5363b8ba85a365b86363b863a853a8a586)) = box30654_15_gram10_run0 := by decide +kernel

private theorem box30654_15_gram10_run : box30654_15_gram9_left.bind (run row30654Orientation.signs 9 0xba5363b8ba85a365b86363b863a853a8a586) = box30654_15_gram10_run0 :=
  box30654_15_gram10_run0_eq

private def box30654_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_15_gram10_run0 0 0 6 7 (83293727974208) false).map Grid.toRows)
private def box30654_15_gram10_left : Option (Grid 12) := box30654_15_gram10_leftRows.map Grid.ofRows
private theorem box30654_15_gram10_left_eq : splitChild? row30654Orientation.signs box30654_15_gram10_run0 0 0 6 7 (83293727974208) false = box30654_15_gram10_left := by decide +kernel

private def box30654_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_15_gram10_run0 0 0 6 7 (83293727974208) true).map Grid.toRows)
private def box30654_15_gram10_right : Option (Grid 12) := box30654_15_gram10_rightRows.map Grid.ofRows
private theorem box30654_15_gram10_right_eq : splitChild? row30654Orientation.signs box30654_15_gram10_run0 0 0 6 7 (83293727974208) true = box30654_15_gram10_right := by decide +kernel

private def box30654_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram10_left.bind (run row30654Orientation.signs 14 0x32b6a4b9b3a9ba76b476a7647563b072703264b773b632b67386b276))).map Grid.toRows)
private def box30654_15_gram11_run0 : Option (Grid 12) := box30654_15_gram11_run0Rows.map Grid.ofRows
private theorem box30654_15_gram11_run0_eq : (box30654_15_gram10_left.bind (run row30654Orientation.signs 14 0x32b6a4b9b3a9ba76b476a7647563b072703264b773b632b67386b276)) = box30654_15_gram11_run0 := by decide +kernel

private theorem box30654_15_gram11_run : box30654_15_gram10_left.bind (run row30654Orientation.signs 14 0x32b6a4b9b3a9ba76b476a7647563b072703264b773b632b67386b276) = box30654_15_gram11_run0 :=
  box30654_15_gram11_run0_eq

private def box30654_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_15_gram11_run0 0 0 6 8 (-104660670382451) false).map Grid.toRows)
private def box30654_15_gram11_left : Option (Grid 12) := box30654_15_gram11_leftRows.map Grid.ofRows
private theorem box30654_15_gram11_left_eq : splitChild? row30654Orientation.signs box30654_15_gram11_run0 0 0 6 8 (-104660670382451) false = box30654_15_gram11_left := by decide +kernel

private def box30654_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_15_gram11_run0 0 0 6 8 (-104660670382451) true).map Grid.toRows)
private def box30654_15_gram11_right : Option (Grid 12) := box30654_15_gram11_rightRows.map Grid.ofRows
private theorem box30654_15_gram11_right_eq : splitChild? row30654Orientation.signs box30654_15_gram11_run0 0 0 6 8 (-104660670382451) true = box30654_15_gram11_right := by decide +kernel

private def box30654_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram11_left.bind (run row30654Orientation.signs 21 0x60436042405143b9b386437650b3b082803263a853a882b632b6b5a654a6ba86a586b38673868276b863))).map Grid.toRows)
private def box30654_15_gram12_run0 : Option (Grid 12) := box30654_15_gram12_run0Rows.map Grid.ofRows
private theorem box30654_15_gram12_run0_eq : (box30654_15_gram11_left.bind (run row30654Orientation.signs 21 0x60436042405143b9b386437650b3b082803263a853a882b632b6b5a654a6ba86a586b38673868276b863)) = box30654_15_gram12_run0 := by decide +kernel

private theorem box30654_15_gram12_run : box30654_15_gram11_left.bind (run row30654Orientation.signs 21 0x60436042405143b9b386437650b3b082803263a853a882b632b6b5a654a6ba86a586b38673868276b863) = box30654_15_gram12_run0 :=
  box30654_15_gram12_run0_eq

def box30654_15_gram12 : Tree 12 := .close 21 0x60436042405143b9b386437650b3b082803263a853a882b632b6b5a654a6ba86a586b38673868276b863
private theorem box30654_15_gram12_checked : box30654_15_gram12.checkToFrom row30654Orientation.signs (fun _ => false) box30654_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box30654_15_gram12_run (by decide +kernel)

private def box30654_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram11_right.bind (run row30654Orientation.signs 32 0x604340a2a042604243514051312032b654a6317571a421a450b3a043b082405143768276a175a165715480b350b3b082a07280327032a4b9b3a963a853a8a2b682b6b5a654a6ba86a786a5867586b8768276))).map Grid.toRows)
private def box30654_15_gram13_run0 : Option (Grid 12) := box30654_15_gram13_run0Rows.map Grid.ofRows
private theorem box30654_15_gram13_run0_eq : (box30654_15_gram11_right.bind (run row30654Orientation.signs 32 0x604340a2a042604243514051312032b654a6317571a421a450b3a043b082405143768276a175a165715480b350b3b082a07280327032a4b9b3a963a853a8a2b682b6b5a654a6ba86a786a5867586b8768276)) = box30654_15_gram13_run0 := by decide +kernel

private def box30654_15_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram13_run0.bind (run row30654Orientation.signs 9 0x604340a2a042604243514051312032b654a6))).map Grid.toRows)
private def box30654_15_gram13_run32 : Option (Grid 12) := box30654_15_gram13_run32Rows.map Grid.ofRows
private theorem box30654_15_gram13_run32_eq : (box30654_15_gram13_run0.bind (run row30654Orientation.signs 9 0x604340a2a042604243514051312032b654a6)) = box30654_15_gram13_run32 := by decide +kernel

private theorem box30654_15_gram13_run : box30654_15_gram11_right.bind (run row30654Orientation.signs 41 0x604340a2a042604243514051312032b654a6317571a421a450b3a043b082405143768276a175a165715480b350b3b082a07280327032a4b9b3a963a853a8a2b682b6b5a654a6ba86a786a5867586b8768276) = box30654_15_gram13_run32 :=
  run_from_eq row30654Orientation.signs 32 9 0x604340a2a042604243514051312032b654a6317571a421a450b3a043b082405143768276a175a165715480b350b3b082a07280327032a4b9b3a963a853a8a2b682b6b5a654a6ba86a786a5867586b8768276 box30654_15_gram13_run0_eq (box30654_15_gram13_run32_eq)

def box30654_15_gram13 : Tree 12 := .close 41 0x604340a2a042604243514051312032b654a6317571a421a450b3a043b082405143768276a175a165715480b350b3b082a07280327032a4b9b3a963a853a8a2b682b6b5a654a6ba86a786a5867586b8768276
private theorem box30654_15_gram13_checked : box30654_15_gram13.checkToFrom row30654Orientation.signs (fun _ => false) box30654_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box30654_15_gram13_run (by decide +kernel)

def box30654_15_gram11 : Tree 12 := .split 14 0x32b6a4b9b3a9ba76b476a7647563b072703264b773b632b67386b276 6 8 (-104660670382451) box30654_15_gram12 box30654_15_gram13
private theorem box30654_15_gram11_checked : box30654_15_gram11.checkToFrom row30654Orientation.signs (fun _ => false) box30654_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box30654_15_gram11_run box30654_15_gram11_left_eq box30654_15_gram11_right_eq box30654_15_gram12_checked box30654_15_gram13_checked

private def box30654_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram10_right.bind (run row30654Orientation.signs 32 0x5431435031404320541050b3b053b0a240a2a0424051504150b3b043a04340a2b082405180b350b3b043a043b0824051a3b654a6437680b350b3b082b06280b3b082a07260727032a4b9b3a963b853b864a742a7a2b632b6b5a6ba76a76473648073b863b0727032a4b9b3a932b6ba764376a7647364a4b9b3a964b742b764a743877386ba76b4768476b2768276a764))).map Grid.toRows)
private def box30654_15_gram14_run0 : Option (Grid 12) := box30654_15_gram14_run0Rows.map Grid.ofRows
private theorem box30654_15_gram14_run0_eq : (box30654_15_gram10_right.bind (run row30654Orientation.signs 32 0x5431435031404320541050b3b053b0a240a2a0424051504150b3b043a04340a2b082405180b350b3b043a043b0824051a3b654a6437680b350b3b082b06280b3b082a07260727032a4b9b3a963b853b864a742a7a2b632b6b5a6ba76a76473648073b863b0727032a4b9b3a932b6ba764376a7647364a4b9b3a964b742b764a743877386ba76b4768476b2768276a764)) = box30654_15_gram14_run0 := by decide +kernel

private def box30654_15_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram14_run0.bind (run row30654Orientation.signs 32 0x5431435031404320541050b3b053b0a240a2a0424051504150b3b043a04340a2b082405180b350b3b043a043b0824051a3b654a6437680b350b3b082b06280b3b082a07260727032a4b9b3a963b853b8))).map Grid.toRows)
private def box30654_15_gram14_run32 : Option (Grid 12) := box30654_15_gram14_run32Rows.map Grid.ofRows
private theorem box30654_15_gram14_run32_eq : (box30654_15_gram14_run0.bind (run row30654Orientation.signs 32 0x5431435031404320541050b3b053b0a240a2a0424051504150b3b043a04340a2b082405180b350b3b043a043b0824051a3b654a6437680b350b3b082b06280b3b082a07260727032a4b9b3a963b853b8)) = box30654_15_gram14_run32 := by decide +kernel

private def box30654_15_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram14_run32.bind (run row30654Orientation.signs 8 0x5431435031404320541050b3b053b0a2))).map Grid.toRows)
private def box30654_15_gram14_run64 : Option (Grid 12) := box30654_15_gram14_run64Rows.map Grid.ofRows
private theorem box30654_15_gram14_run64_eq : (box30654_15_gram14_run32.bind (run row30654Orientation.signs 8 0x5431435031404320541050b3b053b0a2)) = box30654_15_gram14_run64 := by decide +kernel

private theorem box30654_15_gram14_run : box30654_15_gram10_right.bind (run row30654Orientation.signs 72 0x5431435031404320541050b3b053b0a240a2a0424051504150b3b043a04340a2b082405180b350b3b043a043b0824051a3b654a6437680b350b3b082b06280b3b082a07260727032a4b9b3a963b853b864a742a7a2b632b6b5a6ba76a76473648073b863b0727032a4b9b3a932b6ba764376a7647364a4b9b3a964b742b764a743877386ba76b4768476b2768276a764) = box30654_15_gram14_run64 :=
  run_from_eq row30654Orientation.signs 32 40 0x5431435031404320541050b3b053b0a240a2a0424051504150b3b043a04340a2b082405180b350b3b043a043b0824051a3b654a6437680b350b3b082b06280b3b082a07260727032a4b9b3a963b853b864a742a7a2b632b6b5a6ba76a76473648073b863b0727032a4b9b3a932b6ba764376a7647364a4b9b3a964b742b764a743877386ba76b4768476b2768276a764 box30654_15_gram14_run0_eq (run_from_eq row30654Orientation.signs 32 8 0x5431435031404320541050b3b053b0a240a2a0424051504150b3b043a04340a2b082405180b350b3b043a043b0824051a3b654a6437680b350b3b082b06280b3b082a07260727032a4b9b3a963b853b8 box30654_15_gram14_run32_eq (box30654_15_gram14_run64_eq))

def box30654_15_gram14 : Tree 12 := .close 72 0x5431435031404320541050b3b053b0a240a2a0424051504150b3b043a04340a2b082405180b350b3b043a043b0824051a3b654a6437680b350b3b082b06280b3b082a07260727032a4b9b3a963b853b864a742a7a2b632b6b5a6ba76a76473648073b863b0727032a4b9b3a932b6ba764376a7647364a4b9b3a964b742b764a743877386ba76b4768476b2768276a764
private theorem box30654_15_gram14_checked : box30654_15_gram14.checkToFrom row30654Orientation.signs (fun _ => false) box30654_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box30654_15_gram14_run (by decide +kernel)

def box30654_15_gram10 : Tree 12 := .split 9 0xba5363b8ba85a365b86363b863a853a8a586 6 7 (83293727974208) box30654_15_gram11 box30654_15_gram14
private theorem box30654_15_gram10_checked : box30654_15_gram10.checkToFrom row30654Orientation.signs (fun _ => false) box30654_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box30654_15_gram10_run box30654_15_gram10_left_eq box30654_15_gram10_right_eq box30654_15_gram11_checked box30654_15_gram14_checked

private theorem box30654_15_gram15_run : box30654_15_gram9_right.bind (run row30654Orientation.signs 0 0x0) = box30654_15_gram9_right :=
  run_from_zero row30654Orientation.signs 0 box30654_15_gram9_right

private def box30654_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_15_gram9_right 0 0 6 8 (-83293727974209) false).map Grid.toRows)
private def box30654_15_gram15_left : Option (Grid 12) := box30654_15_gram15_leftRows.map Grid.ofRows
private theorem box30654_15_gram15_left_eq : splitChild? row30654Orientation.signs box30654_15_gram9_right 0 0 6 8 (-83293727974209) false = box30654_15_gram15_left := by decide +kernel

private def box30654_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_15_gram9_right 0 0 6 8 (-83293727974209) true).map Grid.toRows)
private def box30654_15_gram15_right : Option (Grid 12) := box30654_15_gram15_rightRows.map Grid.ofRows
private theorem box30654_15_gram15_right_eq : splitChild? row30654Orientation.signs box30654_15_gram9_right 0 0 6 8 (-83293727974209) true = box30654_15_gram15_right := by decide +kernel

private def box30654_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram15_left.bind (run row30654Orientation.signs 13 0xb3a9ba86a386b8638053ba72704263b863a853a875a6a786a586))).map Grid.toRows)
private def box30654_15_gram16_run0 : Option (Grid 12) := box30654_15_gram16_run0Rows.map Grid.ofRows
private theorem box30654_15_gram16_run0_eq : (box30654_15_gram15_left.bind (run row30654Orientation.signs 13 0xb3a9ba86a386b8638053ba72704263b863a853a875a6a786a586)) = box30654_15_gram16_run0 := by decide +kernel

private theorem box30654_15_gram16_run : box30654_15_gram15_left.bind (run row30654Orientation.signs 13 0xb3a9ba86a386b8638053ba72704263b863a853a875a6a786a586) = box30654_15_gram16_run0 :=
  box30654_15_gram16_run0_eq

private def box30654_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_15_gram16_run0 0 0 6 7 (83293727974208) false).map Grid.toRows)
private def box30654_15_gram16_left : Option (Grid 12) := box30654_15_gram16_leftRows.map Grid.ofRows
private theorem box30654_15_gram16_left_eq : splitChild? row30654Orientation.signs box30654_15_gram16_run0 0 0 6 7 (83293727974208) false = box30654_15_gram16_left := by decide +kernel

private def box30654_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_15_gram16_run0 0 0 6 7 (83293727974208) true).map Grid.toRows)
private def box30654_15_gram16_right : Option (Grid 12) := box30654_15_gram16_rightRows.map Grid.ofRows
private theorem box30654_15_gram16_right_eq : splitChild? row30654Orientation.signs box30654_15_gram16_run0 0 0 6 7 (83293727974208) true = box30654_15_gram16_right := by decide +kernel

private def box30654_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram16_left.bind (run row30654Orientation.signs 32 0xa07470a37063a0426042405150b370a260a240a2b082b062a0428042405150b3a043604340a2b082b062a0524051504180b350b3a083a043604340a2b082b062405154a680b350b3a093a073607370a2b082a4b9b3a9a2b6a3867386ba76847643768276527680b3a073b082b072a072703263b853b864b764a742a7a2b682b632b6b5a6ba86a78675867386b876b2768276))).map Grid.toRows)
private def box30654_15_gram17_run0 : Option (Grid 12) := box30654_15_gram17_run0Rows.map Grid.ofRows
private theorem box30654_15_gram17_run0_eq : (box30654_15_gram16_left.bind (run row30654Orientation.signs 32 0xa07470a37063a0426042405150b370a260a240a2b082b062a0428042405150b3a043604340a2b082b062a0524051504180b350b3a083a043604340a2b082b062405154a680b350b3a093a073607370a2b082a4b9b3a9a2b6a3867386ba76847643768276527680b3a073b082b072a072703263b853b864b764a742a7a2b682b632b6b5a6ba86a78675867386b876b2768276)) = box30654_15_gram17_run0 := by decide +kernel

private def box30654_15_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram17_run0.bind (run row30654Orientation.signs 32 0xa07470a37063a0426042405150b370a260a240a2b082b062a0428042405150b3a043604340a2b082b062a0524051504180b350b3a083a043604340a2b082b062405154a680b350b3a093a073607370a2b082))).map Grid.toRows)
private def box30654_15_gram17_run32 : Option (Grid 12) := box30654_15_gram17_run32Rows.map Grid.ofRows
private theorem box30654_15_gram17_run32_eq : (box30654_15_gram17_run0.bind (run row30654Orientation.signs 32 0xa07470a37063a0426042405150b370a260a240a2b082b062a0428042405150b3a043604340a2b082b062a0524051504180b350b3a083a043604340a2b082b062405154a680b350b3a093a073607370a2b082)) = box30654_15_gram17_run32 := by decide +kernel

private def box30654_15_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram17_run32.bind (run row30654Orientation.signs 9 0xa07470a37063a0426042405150b370a260a2))).map Grid.toRows)
private def box30654_15_gram17_run64 : Option (Grid 12) := box30654_15_gram17_run64Rows.map Grid.ofRows
private theorem box30654_15_gram17_run64_eq : (box30654_15_gram17_run32.bind (run row30654Orientation.signs 9 0xa07470a37063a0426042405150b370a260a2)) = box30654_15_gram17_run64 := by decide +kernel

private theorem box30654_15_gram17_run : box30654_15_gram16_left.bind (run row30654Orientation.signs 73 0xa07470a37063a0426042405150b370a260a240a2b082b062a0428042405150b3a043604340a2b082b062a0524051504180b350b3a083a043604340a2b082b062405154a680b350b3a093a073607370a2b082a4b9b3a9a2b6a3867386ba76847643768276527680b3a073b082b072a072703263b853b864b764a742a7a2b682b632b6b5a6ba86a78675867386b876b2768276) = box30654_15_gram17_run64 :=
  run_from_eq row30654Orientation.signs 32 41 0xa07470a37063a0426042405150b370a260a240a2b082b062a0428042405150b3a043604340a2b082b062a0524051504180b350b3a083a043604340a2b082b062405154a680b350b3a093a073607370a2b082a4b9b3a9a2b6a3867386ba76847643768276527680b3a073b082b072a072703263b853b864b764a742a7a2b682b632b6b5a6ba86a78675867386b876b2768276 box30654_15_gram17_run0_eq (run_from_eq row30654Orientation.signs 32 9 0xa07470a37063a0426042405150b370a260a240a2b082b062a0428042405150b3a043604340a2b082b062a0524051504180b350b3a083a043604340a2b082b062405154a680b350b3a093a073607370a2b082 box30654_15_gram17_run32_eq (box30654_15_gram17_run64_eq))

def box30654_15_gram17 : Tree 12 := .close 73 0xa07470a37063a0426042405150b370a260a240a2b082b062a0428042405150b3a043604340a2b082b062a0524051504180b350b3a083a043604340a2b082b062405154a680b350b3a093a073607370a2b082a4b9b3a9a2b6a3867386ba76847643768276527680b3a073b082b072a072703263b853b864b764a742a7a2b682b632b6b5a6ba86a78675867386b876b2768276
private theorem box30654_15_gram17_checked : box30654_15_gram17.checkToFrom row30654Orientation.signs (fun _ => false) box30654_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box30654_15_gram17_run (by decide +kernel)

private def box30654_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram16_right.bind (run row30654Orientation.signs 32 0x541050b3b06340636042405150b3b0436043b082405180b350b3b082803232b654a643768276b072a4b9b3a963b853b864b742b764a782b6b5a6ba86a7867386b876b276))).map Grid.toRows)
private def box30654_15_gram18_run0 : Option (Grid 12) := box30654_15_gram18_run0Rows.map Grid.ofRows
private theorem box30654_15_gram18_run0_eq : (box30654_15_gram16_right.bind (run row30654Orientation.signs 32 0x541050b3b06340636042405150b3b0436043b082405180b350b3b082803232b654a643768276b072a4b9b3a963b853b864b742b764a782b6b5a6ba86a7867386b876b276)) = box30654_15_gram18_run0 := by decide +kernel

private def box30654_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram18_run0.bind (run row30654Orientation.signs 2 0x541050b3))).map Grid.toRows)
private def box30654_15_gram18_run32 : Option (Grid 12) := box30654_15_gram18_run32Rows.map Grid.ofRows
private theorem box30654_15_gram18_run32_eq : (box30654_15_gram18_run0.bind (run row30654Orientation.signs 2 0x541050b3)) = box30654_15_gram18_run32 := by decide +kernel

private theorem box30654_15_gram18_run : box30654_15_gram16_right.bind (run row30654Orientation.signs 34 0x541050b3b06340636042405150b3b0436043b082405180b350b3b082803232b654a643768276b072a4b9b3a963b853b864b742b764a782b6b5a6ba86a7867386b876b276) = box30654_15_gram18_run32 :=
  run_from_eq row30654Orientation.signs 32 2 0x541050b3b06340636042405150b3b0436043b082405180b350b3b082803232b654a643768276b072a4b9b3a963b853b864b742b764a782b6b5a6ba86a7867386b876b276 box30654_15_gram18_run0_eq (box30654_15_gram18_run32_eq)

def box30654_15_gram18 : Tree 12 := .close 34 0x541050b3b06340636042405150b3b0436043b082405180b350b3b082803232b654a643768276b072a4b9b3a963b853b864b742b764a782b6b5a6ba86a7867386b876b276
private theorem box30654_15_gram18_checked : box30654_15_gram18.checkToFrom row30654Orientation.signs (fun _ => false) box30654_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box30654_15_gram18_run (by decide +kernel)

def box30654_15_gram16 : Tree 12 := .split 13 0xb3a9ba86a386b8638053ba72704263b863a853a875a6a786a586 6 7 (83293727974208) box30654_15_gram17 box30654_15_gram18
private theorem box30654_15_gram16_checked : box30654_15_gram16.checkToFrom row30654Orientation.signs (fun _ => false) box30654_15_gram15_left = true :=
  Tree.checkToFrom_split_eq box30654_15_gram16_run box30654_15_gram16_left_eq box30654_15_gram16_right_eq box30654_15_gram17_checked box30654_15_gram18_checked

private def box30654_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram15_right.bind (run row30654Orientation.signs 7 0x8053ba7263a882b675a6a786a586))).map Grid.toRows)
private def box30654_15_gram19_run0 : Option (Grid 12) := box30654_15_gram19_run0Rows.map Grid.ofRows
private theorem box30654_15_gram19_run0_eq : (box30654_15_gram15_right.bind (run row30654Orientation.signs 7 0x8053ba7263a882b675a6a786a586)) = box30654_15_gram19_run0 := by decide +kernel

private theorem box30654_15_gram19_run : box30654_15_gram15_right.bind (run row30654Orientation.signs 7 0x8053ba7263a882b675a6a786a586) = box30654_15_gram19_run0 :=
  box30654_15_gram19_run0_eq

private def box30654_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_15_gram19_run0 0 0 6 7 (83293727974208) false).map Grid.toRows)
private def box30654_15_gram19_left : Option (Grid 12) := box30654_15_gram19_leftRows.map Grid.ofRows
private theorem box30654_15_gram19_left_eq : splitChild? row30654Orientation.signs box30654_15_gram19_run0 0 0 6 7 (83293727974208) false = box30654_15_gram19_left := by decide +kernel

private def box30654_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_15_gram19_run0 0 0 6 7 (83293727974208) true).map Grid.toRows)
private def box30654_15_gram19_right : Option (Grid 12) := box30654_15_gram19_rightRows.map Grid.ofRows
private theorem box30654_15_gram19_right_eq : splitChild? row30654Orientation.signs box30654_15_gram19_run0 0 0 6 7 (83293727974208) true = box30654_15_gram19_right := by decide +kernel

private def box30654_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram19_left.bind (run row30654Orientation.signs 32 0xa0838063a04280426042405150b3b053b06260424051504150b360a240a26072b052a0424051504150b370a240a2b062b052a052504140a26072a0b550b3a073b062b052504170a240a2a0736073708280b3b082a05254a6a3867386847680b3b082b0727042a4b9b3a963b864b764a742a7a2b6b5a6ba86a7865286b876b2768276))).map Grid.toRows)
private def box30654_15_gram20_run0 : Option (Grid 12) := box30654_15_gram20_run0Rows.map Grid.ofRows
private theorem box30654_15_gram20_run0_eq : (box30654_15_gram19_left.bind (run row30654Orientation.signs 32 0xa0838063a04280426042405150b3b053b06260424051504150b360a240a26072b052a0424051504150b370a240a2b062b052a052504140a26072a0b550b3a073b062b052504170a240a2a0736073708280b3b082a05254a6a3867386847680b3b082b0727042a4b9b3a963b864b764a742a7a2b6b5a6ba86a7865286b876b2768276)) = box30654_15_gram20_run0 := by decide +kernel

private def box30654_15_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram20_run0.bind (run row30654Orientation.signs 32 0xa0838063a04280426042405150b3b053b06260424051504150b360a240a26072b052a0424051504150b370a240a2b062b052a052504140a26072a0b550b3a073b062))).map Grid.toRows)
private def box30654_15_gram20_run32 : Option (Grid 12) := box30654_15_gram20_run32Rows.map Grid.ofRows
private theorem box30654_15_gram20_run32_eq : (box30654_15_gram20_run0.bind (run row30654Orientation.signs 32 0xa0838063a04280426042405150b3b053b06260424051504150b360a240a26072b052a0424051504150b370a240a2b062b052a052504140a26072a0b550b3a073b062)) = box30654_15_gram20_run32 := by decide +kernel

private def box30654_15_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram20_run32.bind (run row30654Orientation.signs 1 0xa083))).map Grid.toRows)
private def box30654_15_gram20_run64 : Option (Grid 12) := box30654_15_gram20_run64Rows.map Grid.ofRows
private theorem box30654_15_gram20_run64_eq : (box30654_15_gram20_run32.bind (run row30654Orientation.signs 1 0xa083)) = box30654_15_gram20_run64 := by decide +kernel

private theorem box30654_15_gram20_run : box30654_15_gram19_left.bind (run row30654Orientation.signs 65 0xa0838063a04280426042405150b3b053b06260424051504150b360a240a26072b052a0424051504150b370a240a2b062b052a052504140a26072a0b550b3a073b062b052504170a240a2a0736073708280b3b082a05254a6a3867386847680b3b082b0727042a4b9b3a963b864b764a742a7a2b6b5a6ba86a7865286b876b2768276) = box30654_15_gram20_run64 :=
  run_from_eq row30654Orientation.signs 32 33 0xa0838063a04280426042405150b3b053b06260424051504150b360a240a26072b052a0424051504150b370a240a2b062b052a052504140a26072a0b550b3a073b062b052504170a240a2a0736073708280b3b082a05254a6a3867386847680b3b082b0727042a4b9b3a963b864b764a742a7a2b6b5a6ba86a7865286b876b2768276 box30654_15_gram20_run0_eq (run_from_eq row30654Orientation.signs 32 1 0xa0838063a04280426042405150b3b053b06260424051504150b360a240a26072b052a0424051504150b370a240a2b062b052a052504140a26072a0b550b3a073b062 box30654_15_gram20_run32_eq (box30654_15_gram20_run64_eq))

def box30654_15_gram20 : Tree 12 := .close 65 0xa0838063a04280426042405150b3b053b06260424051504150b360a240a26072b052a0424051504150b370a240a2b062b052a052504140a26072a0b550b3a073b062b052504170a240a2a0736073708280b3b082a05254a6a3867386847680b3b082b0727042a4b9b3a963b864b764a742a7a2b6b5a6ba86a7865286b876b2768276
private theorem box30654_15_gram20_checked : box30654_15_gram20.checkToFrom row30654Orientation.signs (fun _ => false) box30654_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box30654_15_gram20_run (by decide +kernel)

private def box30654_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram19_right.bind (run row30654Orientation.signs 32 0xa32121303120321031b5a16561a421a4b1747164b1536153614371a2a14242512130312031b5a18521a4b18481b361b3b153b1522130312081b531b5a16571a421a4b1846143b1a22130312081b531b5a17571a421a4b184a1758175b174715432b654a64386b4768476a4b9b3a963b853b864b742b764a742a7a2b6b5a6ba86a78675865286b876b2768276))).map Grid.toRows)
private def box30654_15_gram21_run0 : Option (Grid 12) := box30654_15_gram21_run0Rows.map Grid.ofRows
private theorem box30654_15_gram21_run0_eq : (box30654_15_gram19_right.bind (run row30654Orientation.signs 32 0xa32121303120321031b5a16561a421a4b1747164b1536153614371a2a14242512130312031b5a18521a4b18481b361b3b153b1522130312081b531b5a16571a421a4b1846143b1a22130312081b531b5a17571a421a4b184a1758175b174715432b654a64386b4768476a4b9b3a963b853b864b742b764a742a7a2b6b5a6ba86a78675865286b876b2768276)) = box30654_15_gram21_run0 := by decide +kernel

private def box30654_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram21_run0.bind (run row30654Orientation.signs 32 0xa32121303120321031b5a16561a421a4b1747164b1536153614371a2a14242512130312031b5a18521a4b18481b361b3b153b1522130312081b531b5a16571a421a4b1846143b1a221303120))).map Grid.toRows)
private def box30654_15_gram21_run32 : Option (Grid 12) := box30654_15_gram21_run32Rows.map Grid.ofRows
private theorem box30654_15_gram21_run32_eq : (box30654_15_gram21_run0.bind (run row30654Orientation.signs 32 0xa32121303120321031b5a16561a421a4b1747164b1536153614371a2a14242512130312031b5a18521a4b18481b361b3b153b1522130312081b531b5a16571a421a4b1846143b1a221303120)) = box30654_15_gram21_run32 := by decide +kernel

private def box30654_15_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram21_run32.bind (run row30654Orientation.signs 6 0xa32121303120321031b5a165))).map Grid.toRows)
private def box30654_15_gram21_run64 : Option (Grid 12) := box30654_15_gram21_run64Rows.map Grid.ofRows
private theorem box30654_15_gram21_run64_eq : (box30654_15_gram21_run32.bind (run row30654Orientation.signs 6 0xa32121303120321031b5a165)) = box30654_15_gram21_run64 := by decide +kernel

private theorem box30654_15_gram21_run : box30654_15_gram19_right.bind (run row30654Orientation.signs 70 0xa32121303120321031b5a16561a421a4b1747164b1536153614371a2a14242512130312031b5a18521a4b18481b361b3b153b1522130312081b531b5a16571a421a4b1846143b1a22130312081b531b5a17571a421a4b184a1758175b174715432b654a64386b4768476a4b9b3a963b853b864b742b764a742a7a2b6b5a6ba86a78675865286b876b2768276) = box30654_15_gram21_run64 :=
  run_from_eq row30654Orientation.signs 32 38 0xa32121303120321031b5a16561a421a4b1747164b1536153614371a2a14242512130312031b5a18521a4b18481b361b3b153b1522130312081b531b5a16571a421a4b1846143b1a22130312081b531b5a17571a421a4b184a1758175b174715432b654a64386b4768476a4b9b3a963b853b864b742b764a742a7a2b6b5a6ba86a78675865286b876b2768276 box30654_15_gram21_run0_eq (run_from_eq row30654Orientation.signs 32 6 0xa32121303120321031b5a16561a421a4b1747164b1536153614371a2a14242512130312031b5a18521a4b18481b361b3b153b1522130312081b531b5a16571a421a4b1846143b1a221303120 box30654_15_gram21_run32_eq (box30654_15_gram21_run64_eq))

def box30654_15_gram21 : Tree 12 := .close 70 0xa32121303120321031b5a16561a421a4b1747164b1536153614371a2a14242512130312031b5a18521a4b18481b361b3b153b1522130312081b531b5a16571a421a4b1846143b1a22130312081b531b5a17571a421a4b184a1758175b174715432b654a64386b4768476a4b9b3a963b853b864b742b764a742a7a2b6b5a6ba86a78675865286b876b2768276
private theorem box30654_15_gram21_checked : box30654_15_gram21.checkToFrom row30654Orientation.signs (fun _ => false) box30654_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box30654_15_gram21_run (by decide +kernel)

def box30654_15_gram19 : Tree 12 := .split 7 0x8053ba7263a882b675a6a786a586 6 7 (83293727974208) box30654_15_gram20 box30654_15_gram21
private theorem box30654_15_gram19_checked : box30654_15_gram19.checkToFrom row30654Orientation.signs (fun _ => false) box30654_15_gram15_right = true :=
  Tree.checkToFrom_split_eq box30654_15_gram19_run box30654_15_gram19_left_eq box30654_15_gram19_right_eq box30654_15_gram20_checked box30654_15_gram21_checked

def box30654_15_gram15 : Tree 12 := .split 0 0x0 6 8 (-83293727974209) box30654_15_gram16 box30654_15_gram19
private theorem box30654_15_gram15_checked : box30654_15_gram15.checkToFrom row30654Orientation.signs (fun _ => false) box30654_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box30654_15_gram15_run box30654_15_gram15_left_eq box30654_15_gram15_right_eq box30654_15_gram16_checked box30654_15_gram19_checked

def box30654_15_gram9 : Tree 12 := .split 2 0x64b7b276 6 8 (-93977199178330) box30654_15_gram10 box30654_15_gram15
private theorem box30654_15_gram9_checked : box30654_15_gram9.checkToFrom row30654Orientation.signs (fun _ => false) box30654_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box30654_15_gram9_run box30654_15_gram9_left_eq box30654_15_gram9_right_eq box30654_15_gram10_checked box30654_15_gram15_checked

private def box30654_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram8_right.bind (run row30654Orientation.signs 30 0x96a79764a4b9b3a996a742a7a2b6ba76a7649764a4b996a764a7ba76a7649764ba4296a764a7b476a476ba64a7649764b46264b742b796a764a7b276))).map Grid.toRows)
private def box30654_15_gram22_run0 : Option (Grid 12) := box30654_15_gram22_run0Rows.map Grid.ofRows
private theorem box30654_15_gram22_run0_eq : (box30654_15_gram8_right.bind (run row30654Orientation.signs 30 0x96a79764a4b9b3a996a742a7a2b6ba76a7649764a4b996a764a7ba76a7649764ba4296a764a7b476a476ba64a7649764b46264b742b796a764a7b276)) = box30654_15_gram22_run0 := by decide +kernel

private theorem box30654_15_gram22_run : box30654_15_gram8_right.bind (run row30654Orientation.signs 30 0x96a79764a4b9b3a996a742a7a2b6ba76a7649764a4b996a764a7ba76a7649764ba4296a764a7b476a476ba64a7649764b46264b742b796a764a7b276) = box30654_15_gram22_run0 :=
  box30654_15_gram22_run0_eq

private def box30654_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_15_gram22_run0 0 0 6 8 (-93977199178330) false).map Grid.toRows)
private def box30654_15_gram22_left : Option (Grid 12) := box30654_15_gram22_leftRows.map Grid.ofRows
private theorem box30654_15_gram22_left_eq : splitChild? row30654Orientation.signs box30654_15_gram22_run0 0 0 6 8 (-93977199178330) false = box30654_15_gram22_left := by decide +kernel

private def box30654_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_15_gram22_run0 0 0 6 8 (-93977199178330) true).map Grid.toRows)
private def box30654_15_gram22_right : Option (Grid 12) := box30654_15_gram22_rightRows.map Grid.ofRows
private theorem box30654_15_gram22_right_eq : splitChild? row30654Orientation.signs box30654_15_gram22_run0 0 0 6 8 (-93977199178330) true = box30654_15_gram22_right := by decide +kernel

private def box30654_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram22_left.bind (run row30654Orientation.signs 32 0xa18581658174614371a2a1423142435121303120321032b6a176a175316571a421a4a164758384636143312063b832b6a17521a4736471547583b863b3a963b853b84387a3867386a175a17473647154b863b3a963b863a853a8a3b654a6a586758643868476))).map Grid.toRows)
private def box30654_15_gram23_run0 : Option (Grid 12) := box30654_15_gram23_run0Rows.map Grid.ofRows
private theorem box30654_15_gram23_run0_eq : (box30654_15_gram22_left.bind (run row30654Orientation.signs 32 0xa18581658174614371a2a1423142435121303120321032b6a176a175316571a421a4a164758384636143312063b832b6a17521a4736471547583b863b3a963b853b84387a3867386a175a17473647154b863b3a963b863a853a8a3b654a6a586758643868476)) = box30654_15_gram23_run0 := by decide +kernel

private def box30654_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram23_run0.bind (run row30654Orientation.signs 19 0xa18581658174614371a2a1423142435121303120321032b6a176a175316571a421a4a1647583))).map Grid.toRows)
private def box30654_15_gram23_run32 : Option (Grid 12) := box30654_15_gram23_run32Rows.map Grid.ofRows
private theorem box30654_15_gram23_run32_eq : (box30654_15_gram23_run0.bind (run row30654Orientation.signs 19 0xa18581658174614371a2a1423142435121303120321032b6a176a175316571a421a4a1647583)) = box30654_15_gram23_run32 := by decide +kernel

private theorem box30654_15_gram23_run : box30654_15_gram22_left.bind (run row30654Orientation.signs 51 0xa18581658174614371a2a1423142435121303120321032b6a176a175316571a421a4a164758384636143312063b832b6a17521a4736471547583b863b3a963b853b84387a3867386a175a17473647154b863b3a963b863a853a8a3b654a6a586758643868476) = box30654_15_gram23_run32 :=
  run_from_eq row30654Orientation.signs 32 19 0xa18581658174614371a2a1423142435121303120321032b6a176a175316571a421a4a164758384636143312063b832b6a17521a4736471547583b863b3a963b853b84387a3867386a175a17473647154b863b3a963b863a853a8a3b654a6a586758643868476 box30654_15_gram23_run0_eq (box30654_15_gram23_run32_eq)

def box30654_15_gram23 : Tree 12 := .close 51 0xa18581658174614371a2a1423142435121303120321032b6a176a175316571a421a4a164758384636143312063b832b6a17521a4736471547583b863b3a963b853b84387a3867386a175a17473647154b863b3a963b863a853a8a3b654a6a586758643868476
private theorem box30654_15_gram23_checked : box30654_15_gram23.checkToFrom row30654Orientation.signs (fun _ => false) box30654_15_gram22_left = true :=
  Tree.checkToFrom_close_eq box30654_15_gram23_run (by decide +kernel)

private def box30654_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram22_right.bind (run row30654Orientation.signs 10 0x96b797b696b797b663a896b796a797b6a5869764))).map Grid.toRows)
private def box30654_15_gram24_run0 : Option (Grid 12) := box30654_15_gram24_run0Rows.map Grid.ofRows
private theorem box30654_15_gram24_run0_eq : (box30654_15_gram22_right.bind (run row30654Orientation.signs 10 0x96b797b696b797b663a896b796a797b6a5869764)) = box30654_15_gram24_run0 := by decide +kernel

private theorem box30654_15_gram24_run : box30654_15_gram22_right.bind (run row30654Orientation.signs 10 0x96b797b696b797b663a896b796a797b6a5869764) = box30654_15_gram24_run0 :=
  box30654_15_gram24_run0_eq

private def box30654_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_15_gram24_run0 0 0 6 7 (104660670382450) false).map Grid.toRows)
private def box30654_15_gram24_left : Option (Grid 12) := box30654_15_gram24_leftRows.map Grid.ofRows
private theorem box30654_15_gram24_left_eq : splitChild? row30654Orientation.signs box30654_15_gram24_run0 0 0 6 7 (104660670382450) false = box30654_15_gram24_left := by decide +kernel

private def box30654_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_15_gram24_run0 0 0 6 7 (104660670382450) true).map Grid.toRows)
private def box30654_15_gram24_right : Option (Grid 12) := box30654_15_gram24_rightRows.map Grid.ofRows
private theorem box30654_15_gram24_right_eq : splitChild? row30654Orientation.signs box30654_15_gram24_run0 0 0 6 7 (104660670382450) true = box30654_15_gram24_right := by decide +kernel

private def box30654_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram24_left.bind (run row30654Orientation.signs 32 0xa421213031b5a16561a421a4b174b15371a2a14253412130312061b531b5a16571a421a461b3b153b143a14361435341312031b5a17571a421a4b1949174b143a143312097b631b5a17571a421a4b1949174b143a143312096b796a797b6a3b632b675a654a64386b47631b5a175a16571a421a4b1949174a7649764b14361433120a4b9b3a996b796a764a742a797b6a2b632b6b5a64386ba76b476a17571a421a4b1949174a764a4b975a6ba76a175a174a76497647154a4b9b3a996b796a764a797b6a3b6a2b675a654a6ba768476a7649764a4b996b764b742b7ba76b276))).map Grid.toRows)
private def box30654_15_gram25_run0 : Option (Grid 12) := box30654_15_gram25_run0Rows.map Grid.ofRows
private theorem box30654_15_gram25_run0_eq : (box30654_15_gram24_left.bind (run row30654Orientation.signs 32 0xa421213031b5a16561a421a4b174b15371a2a14253412130312061b531b5a16571a421a461b3b153b143a14361435341312031b5a17571a421a4b1949174b143a143312097b631b5a17571a421a4b1949174b143a143312096b796a797b6a3b632b675a654a64386b47631b5a175a16571a421a4b1949174a7649764b14361433120a4b9b3a996b796a764a742a797b6a2b632b6b5a64386ba76b476a17571a421a4b1949174a764a4b975a6ba76a175a174a76497647154a4b9b3a996b796a764a797b6a3b6a2b675a654a6ba768476a7649764a4b996b764b742b7ba76b276)) = box30654_15_gram25_run0 := by decide +kernel

private def box30654_15_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram25_run0.bind (run row30654Orientation.signs 32 0xa421213031b5a16561a421a4b174b15371a2a14253412130312061b531b5a16571a421a461b3b153b143a14361435341312031b5a17571a421a4b1949174b143a143312097b631b5a17571a421a4b1949174b143a143312096b796a797b6a3b632b675a654a64386b47631b5a175a16571a421a4b1949174a7649764b14361433120a4b9b3a996b796a764a742a797b6a2b632b6b5a64386ba76b476a17571a4))).map Grid.toRows)
private def box30654_15_gram25_run32 : Option (Grid 12) := box30654_15_gram25_run32Rows.map Grid.ofRows
private theorem box30654_15_gram25_run32_eq : (box30654_15_gram25_run0.bind (run row30654Orientation.signs 32 0xa421213031b5a16561a421a4b174b15371a2a14253412130312061b531b5a16571a421a461b3b153b143a14361435341312031b5a17571a421a4b1949174b143a143312097b631b5a17571a421a4b1949174b143a143312096b796a797b6a3b632b675a654a64386b47631b5a175a16571a421a4b1949174a7649764b14361433120a4b9b3a996b796a764a742a797b6a2b632b6b5a64386ba76b476a17571a4)) = box30654_15_gram25_run32 := by decide +kernel

private def box30654_15_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram25_run32.bind (run row30654Orientation.signs 32 0xa421213031b5a16561a421a4b174b15371a2a14253412130312061b531b5a16571a421a461b3b153b143a14361435341312031b5a17571a421a4b1949174b143a143312097b631b5a17571a421a4b1949174b143a143312096b796a797b6a3b6))).map Grid.toRows)
private def box30654_15_gram25_run64 : Option (Grid 12) := box30654_15_gram25_run64Rows.map Grid.ofRows
private theorem box30654_15_gram25_run64_eq : (box30654_15_gram25_run32.bind (run row30654Orientation.signs 32 0xa421213031b5a16561a421a4b174b15371a2a14253412130312061b531b5a16571a421a461b3b153b143a14361435341312031b5a17571a421a4b1949174b143a143312097b631b5a17571a421a4b1949174b143a143312096b796a797b6a3b6)) = box30654_15_gram25_run64 := by decide +kernel

private def box30654_15_gram25_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram25_run64.bind (run row30654Orientation.signs 16 0xa421213031b5a16561a421a4b174b15371a2a14253412130312061b531b5a165))).map Grid.toRows)
private def box30654_15_gram25_run96 : Option (Grid 12) := box30654_15_gram25_run96Rows.map Grid.ofRows
private theorem box30654_15_gram25_run96_eq : (box30654_15_gram25_run64.bind (run row30654Orientation.signs 16 0xa421213031b5a16561a421a4b174b15371a2a14253412130312061b531b5a165)) = box30654_15_gram25_run96 := by decide +kernel

private theorem box30654_15_gram25_run : box30654_15_gram24_left.bind (run row30654Orientation.signs 112 0xa421213031b5a16561a421a4b174b15371a2a14253412130312061b531b5a16571a421a461b3b153b143a14361435341312031b5a17571a421a4b1949174b143a143312097b631b5a17571a421a4b1949174b143a143312096b796a797b6a3b632b675a654a64386b47631b5a175a16571a421a4b1949174a7649764b14361433120a4b9b3a996b796a764a742a797b6a2b632b6b5a64386ba76b476a17571a421a4b1949174a764a4b975a6ba76a175a174a76497647154a4b9b3a996b796a764a797b6a3b6a2b675a654a6ba768476a7649764a4b996b764b742b7ba76b276) = box30654_15_gram25_run96 :=
  run_from_eq row30654Orientation.signs 32 80 0xa421213031b5a16561a421a4b174b15371a2a14253412130312061b531b5a16571a421a461b3b153b143a14361435341312031b5a17571a421a4b1949174b143a143312097b631b5a17571a421a4b1949174b143a143312096b796a797b6a3b632b675a654a64386b47631b5a175a16571a421a4b1949174a7649764b14361433120a4b9b3a996b796a764a742a797b6a2b632b6b5a64386ba76b476a17571a421a4b1949174a764a4b975a6ba76a175a174a76497647154a4b9b3a996b796a764a797b6a3b6a2b675a654a6ba768476a7649764a4b996b764b742b7ba76b276 box30654_15_gram25_run0_eq (run_from_eq row30654Orientation.signs 32 48 0xa421213031b5a16561a421a4b174b15371a2a14253412130312061b531b5a16571a421a461b3b153b143a14361435341312031b5a17571a421a4b1949174b143a143312097b631b5a17571a421a4b1949174b143a143312096b796a797b6a3b632b675a654a64386b47631b5a175a16571a421a4b1949174a7649764b14361433120a4b9b3a996b796a764a742a797b6a2b632b6b5a64386ba76b476a17571a4 box30654_15_gram25_run32_eq (run_from_eq row30654Orientation.signs 32 16 0xa421213031b5a16561a421a4b174b15371a2a14253412130312061b531b5a16571a421a461b3b153b143a14361435341312031b5a17571a421a4b1949174b143a143312097b631b5a17571a421a4b1949174b143a143312096b796a797b6a3b6 box30654_15_gram25_run64_eq (box30654_15_gram25_run96_eq)))

def box30654_15_gram25 : Tree 12 := .close 112 0xa421213031b5a16561a421a4b174b15371a2a14253412130312061b531b5a16571a421a461b3b153b143a14361435341312031b5a17571a421a4b1949174b143a143312097b631b5a17571a421a4b1949174b143a143312096b796a797b6a3b632b675a654a64386b47631b5a175a16571a421a4b1949174a7649764b14361433120a4b9b3a996b796a764a742a797b6a2b632b6b5a64386ba76b476a17571a421a4b1949174a764a4b975a6ba76a175a174a76497647154a4b9b3a996b796a764a797b6a3b6a2b675a654a6ba768476a7649764a4b996b764b742b7ba76b276
private theorem box30654_15_gram25_checked : box30654_15_gram25.checkToFrom row30654Orientation.signs (fun _ => false) box30654_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box30654_15_gram25_run (by decide +kernel)

private def box30654_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram24_right.bind (run row30654Orientation.signs 21 0x64a996b764a797b6a47676a4a7649764a47296b764b742b796a764a797b6a2b6ba76b276a76497646472))).map Grid.toRows)
private def box30654_15_gram26_run0 : Option (Grid 12) := box30654_15_gram26_run0Rows.map Grid.ofRows
private theorem box30654_15_gram26_run0_eq : (box30654_15_gram24_right.bind (run row30654Orientation.signs 21 0x64a996b764a797b6a47676a4a7649764a47296b764b742b796a764a797b6a2b6ba76b276a76497646472)) = box30654_15_gram26_run0 := by decide +kernel

private theorem box30654_15_gram26_run : box30654_15_gram24_right.bind (run row30654Orientation.signs 21 0x64a996b764a797b6a47676a4a7649764a47296b764b742b796a764a797b6a2b6ba76b276a76497646472) = box30654_15_gram26_run0 :=
  box30654_15_gram26_run0_eq

def box30654_15_gram26 : Tree 12 := .close 21 0x64a996b764a797b6a47676a4a7649764a47296b764b742b796a764a797b6a2b6ba76b276a76497646472
private theorem box30654_15_gram26_checked : box30654_15_gram26.checkToFrom row30654Orientation.signs (fun _ => false) box30654_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box30654_15_gram26_run (by decide +kernel)

def box30654_15_gram24 : Tree 12 := .split 10 0x96b797b696b797b663a896b796a797b6a5869764 6 7 (104660670382450) box30654_15_gram25 box30654_15_gram26
private theorem box30654_15_gram24_checked : box30654_15_gram24.checkToFrom row30654Orientation.signs (fun _ => false) box30654_15_gram22_right = true :=
  Tree.checkToFrom_split_eq box30654_15_gram24_run box30654_15_gram24_left_eq box30654_15_gram24_right_eq box30654_15_gram25_checked box30654_15_gram26_checked

def box30654_15_gram22 : Tree 12 := .split 30 0x96a79764a4b9b3a996a742a7a2b6ba76a7649764a4b996a764a7ba76a7649764ba4296a764a7b476a476ba64a7649764b46264b742b796a764a7b276 6 8 (-93977199178330) box30654_15_gram23 box30654_15_gram24
private theorem box30654_15_gram22_checked : box30654_15_gram22.checkToFrom row30654Orientation.signs (fun _ => false) box30654_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box30654_15_gram22_run box30654_15_gram22_left_eq box30654_15_gram22_right_eq box30654_15_gram23_checked box30654_15_gram24_checked

def box30654_15_gram8 : Tree 12 := .split 5 0x63a8a36563b863a8a586 6 7 (93977199178329) box30654_15_gram9 box30654_15_gram22
private theorem box30654_15_gram8_checked : box30654_15_gram8.checkToFrom row30654Orientation.signs (fun _ => false) box30654_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box30654_15_gram8_run box30654_15_gram8_left_eq box30654_15_gram8_right_eq box30654_15_gram9_checked box30654_15_gram22_checked

private def box30654_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram7_right.bind (run row30654Orientation.signs 2 0xa865a586))).map Grid.toRows)
private def box30654_15_gram27_run0 : Option (Grid 12) := box30654_15_gram27_run0Rows.map Grid.ofRows
private theorem box30654_15_gram27_run0_eq : (box30654_15_gram7_right.bind (run row30654Orientation.signs 2 0xa865a586)) = box30654_15_gram27_run0 := by decide +kernel

private theorem box30654_15_gram27_run : box30654_15_gram7_right.bind (run row30654Orientation.signs 2 0xa865a586) = box30654_15_gram27_run0 :=
  box30654_15_gram27_run0_eq

def box30654_15_gram27 : Tree 12 := .close 2 0xa865a586
private theorem box30654_15_gram27_checked : box30654_15_gram27.checkToFrom row30654Orientation.signs (fun _ => false) box30654_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box30654_15_gram27_run (by decide +kernel)

def box30654_15_gram7 : Tree 12 := .split 4 0xb46264b764a7b276 6 8 (-72610256770087) box30654_15_gram8 box30654_15_gram27
private theorem box30654_15_gram7_checked : box30654_15_gram7.checkToFrom row30654Orientation.signs (fun _ => false) box30654_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box30654_15_gram7_run box30654_15_gram7_left_eq box30654_15_gram7_right_eq box30654_15_gram8_checked box30654_15_gram27_checked

def box30654_15_gram5 : Tree 12 := .split 0 0x0 6 7 (72610256770087) box30654_15_gram6 box30654_15_gram7
private theorem box30654_15_gram5_checked : box30654_15_gram5.checkToFrom row30654Orientation.signs (fun _ => false) box30654_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box30654_15_gram5_run box30654_15_gram5_left_eq box30654_15_gram5_right_eq box30654_15_gram6_checked box30654_15_gram7_checked

def box30654_15_gram1 : Tree 12 := .split 0 0x0 6 8 (-115344141586572) box30654_15_gram2 box30654_15_gram5
theorem box30654_15_gram1_checked : box30654_15_gram1.checkToFrom row30654Orientation.signs (fun _ => false) box30654_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box30654_15_gram1_run box30654_15_gram1_left_eq box30654_15_gram1_right_eq box30654_15_gram2_checked box30654_15_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
