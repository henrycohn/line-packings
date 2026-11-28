module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box25.Bounds

/-! # Gram checks for row 30328 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_25_gram417_run : box30328_25_gram416_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram416_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram416_left

private def box30328_25_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram416_left 0 0 0 5 (185908604231444) false).map Grid.toRows)
private def box30328_25_gram417_left : Option (Grid 12) := box30328_25_gram417_leftRows.map Grid.ofRows
private theorem box30328_25_gram417_left_eq : splitChild? row30328Orientation.signs box30328_25_gram416_left 0 0 0 5 (185908604231444) false = box30328_25_gram417_left := by decide +kernel

private def box30328_25_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram416_left 0 0 0 5 (185908604231444) true).map Grid.toRows)
private def box30328_25_gram417_right : Option (Grid 12) := box30328_25_gram417_rightRows.map Grid.ofRows
private theorem box30328_25_gram417_right_eq : splitChild? row30328Orientation.signs box30328_25_gram416_left 0 0 0 5 (185908604231444) true = box30328_25_gram417_right := by decide +kernel

private theorem box30328_25_gram418_run : box30328_25_gram417_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram417_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram417_left

private def box30328_25_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram417_left 0 0 0 7 (95180821442663) false).map Grid.toRows)
private def box30328_25_gram418_left : Option (Grid 12) := box30328_25_gram418_leftRows.map Grid.ofRows
private theorem box30328_25_gram418_left_eq : splitChild? row30328Orientation.signs box30328_25_gram417_left 0 0 0 7 (95180821442663) false = box30328_25_gram418_left := by decide +kernel

private def box30328_25_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram417_left 0 0 0 7 (95180821442663) true).map Grid.toRows)
private def box30328_25_gram418_right : Option (Grid 12) := box30328_25_gram418_rightRows.map Grid.ofRows
private theorem box30328_25_gram418_right_eq : splitChild? row30328Orientation.signs box30328_25_gram417_left 0 0 0 7 (95180821442663) true = box30328_25_gram418_right := by decide +kernel

private theorem box30328_25_gram419_run : box30328_25_gram418_left.bind (run row30328Orientation.signs 0 0x0) = box30328_25_gram418_left :=
  run_from_zero row30328Orientation.signs 0 box30328_25_gram418_left

private def box30328_25_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram418_left 0 0 5 7 (-188082736438698) false).map Grid.toRows)
private def box30328_25_gram419_left : Option (Grid 12) := box30328_25_gram419_leftRows.map Grid.ofRows
private theorem box30328_25_gram419_left_eq : splitChild? row30328Orientation.signs box30328_25_gram418_left 0 0 5 7 (-188082736438698) false = box30328_25_gram419_left := by decide +kernel

private def box30328_25_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram418_left 0 0 5 7 (-188082736438698) true).map Grid.toRows)
private def box30328_25_gram419_right : Option (Grid 12) := box30328_25_gram419_rightRows.map Grid.ofRows
private theorem box30328_25_gram419_right_eq : splitChild? row30328Orientation.signs box30328_25_gram418_left 0 0 5 7 (-188082736438698) true = box30328_25_gram419_right := by decide +kernel

private def box30328_25_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram419_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram420_run0 : Option (Grid 12) := box30328_25_gram420_run0Rows.map Grid.ofRows
private theorem box30328_25_gram420_run0_eq : (box30328_25_gram419_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram420_run0 := by decide +kernel

private theorem box30328_25_gram420_run : box30328_25_gram419_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram420_run0 :=
  box30328_25_gram420_run0_eq

def box30328_25_gram420 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram420_checked : box30328_25_gram420.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram419_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram420_run (by decide +kernel)

private def box30328_25_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram419_right.bind (run row30328Orientation.signs 28 0x72b571a5b052a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5a051b052a1b5b2a5ba75))).map Grid.toRows)
private def box30328_25_gram421_run0 : Option (Grid 12) := box30328_25_gram421_run0Rows.map Grid.ofRows
private theorem box30328_25_gram421_run0_eq : (box30328_25_gram419_right.bind (run row30328Orientation.signs 28 0x72b571a5b052a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5a051b052a1b5b2a5ba75)) = box30328_25_gram421_run0 := by decide +kernel

private theorem box30328_25_gram421_run : box30328_25_gram419_right.bind (run row30328Orientation.signs 28 0x72b571a5b052a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5a051b052a1b5b2a5ba75) = box30328_25_gram421_run0 :=
  box30328_25_gram421_run0_eq

private def box30328_25_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram421_run0 0 0 0 5 (174567631382846) false).map Grid.toRows)
private def box30328_25_gram421_left : Option (Grid 12) := box30328_25_gram421_leftRows.map Grid.ofRows
private theorem box30328_25_gram421_left_eq : splitChild? row30328Orientation.signs box30328_25_gram421_run0 0 0 0 5 (174567631382846) false = box30328_25_gram421_left := by decide +kernel

private def box30328_25_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram421_run0 0 0 0 5 (174567631382846) true).map Grid.toRows)
private def box30328_25_gram421_right : Option (Grid 12) := box30328_25_gram421_rightRows.map Grid.ofRows
private theorem box30328_25_gram421_right_eq : splitChild? row30328Orientation.signs box30328_25_gram421_run0 0 0 0 5 (174567631382846) true = box30328_25_gram421_right := by decide +kernel

private def box30328_25_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram421_left.bind (run row30328Orientation.signs 19 0xa0b563726072b052a051a1b0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a02150))).map Grid.toRows)
private def box30328_25_gram422_run0 : Option (Grid 12) := box30328_25_gram422_run0Rows.map Grid.ofRows
private theorem box30328_25_gram422_run0_eq : (box30328_25_gram421_left.bind (run row30328Orientation.signs 19 0xa0b563726072b052a051a1b0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a02150)) = box30328_25_gram422_run0 := by decide +kernel

private theorem box30328_25_gram422_run : box30328_25_gram421_left.bind (run row30328Orientation.signs 19 0xa0b563726072b052a051a1b0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a02150) = box30328_25_gram422_run0 :=
  box30328_25_gram422_run0_eq

private def box30328_25_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram422_run0 0 0 0 7 (83839848594065) false).map Grid.toRows)
private def box30328_25_gram422_left : Option (Grid 12) := box30328_25_gram422_leftRows.map Grid.ofRows
private theorem box30328_25_gram422_left_eq : splitChild? row30328Orientation.signs box30328_25_gram422_run0 0 0 0 7 (83839848594065) false = box30328_25_gram422_left := by decide +kernel

private def box30328_25_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram422_run0 0 0 0 7 (83839848594065) true).map Grid.toRows)
private def box30328_25_gram422_right : Option (Grid 12) := box30328_25_gram422_rightRows.map Grid.ofRows
private theorem box30328_25_gram422_right_eq : splitChild? row30328Orientation.signs box30328_25_gram422_run0 0 0 0 7 (83839848594065) true = box30328_25_gram422_right := by decide +kernel

private def box30328_25_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram422_left.bind (run row30328Orientation.signs 32 0x82767685728565838653825353828532653265b063708730763082b6638532856073865382535382805285326532321063b882b6807387538653825365323170321063b853b7b3a5867382738753657271b0b3706370b31053106072b052b2713170312071b03270b07171b072a0))).map Grid.toRows)
private def box30328_25_gram423_run0 : Option (Grid 12) := box30328_25_gram423_run0Rows.map Grid.ofRows
private theorem box30328_25_gram423_run0_eq : (box30328_25_gram422_left.bind (run row30328Orientation.signs 32 0x82767685728565838653825353828532653265b063708730763082b6638532856073865382535382805285326532321063b882b6807387538653825365323170321063b853b7b3a5867382738753657271b0b3706370b31053106072b052b2713170312071b03270b07171b072a0)) = box30328_25_gram423_run0 := by decide +kernel

private def box30328_25_gram423_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram423_run0.bind (run row30328Orientation.signs 23 0x82767685728565838653825353828532653265b063708730763082b6638532856073865382535382805285326532))).map Grid.toRows)
private def box30328_25_gram423_run32 : Option (Grid 12) := box30328_25_gram423_run32Rows.map Grid.ofRows
private theorem box30328_25_gram423_run32_eq : (box30328_25_gram423_run0.bind (run row30328Orientation.signs 23 0x82767685728565838653825353828532653265b063708730763082b6638532856073865382535382805285326532)) = box30328_25_gram423_run32 := by decide +kernel

private theorem box30328_25_gram423_run : box30328_25_gram422_left.bind (run row30328Orientation.signs 55 0x82767685728565838653825353828532653265b063708730763082b6638532856073865382535382805285326532321063b882b6807387538653825365323170321063b853b7b3a5867382738753657271b0b3706370b31053106072b052b2713170312071b03270b07171b072a0) = box30328_25_gram423_run32 :=
  run_from_eq row30328Orientation.signs 32 23 0x82767685728565838653825353828532653265b063708730763082b6638532856073865382535382805285326532321063b882b6807387538653825365323170321063b853b7b3a5867382738753657271b0b3706370b31053106072b052b2713170312071b03270b07171b072a0 box30328_25_gram423_run0_eq (box30328_25_gram423_run32_eq)

def box30328_25_gram423 : Tree 12 := .close 55 0x82767685728565838653825353828532653265b063708730763082b6638532856073865382535382805285326532321063b882b6807387538653825365323170321063b853b7b3a5867382738753657271b0b3706370b31053106072b052b2713170312071b03270b07171b072a0
private theorem box30328_25_gram423_checked : box30328_25_gram423.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram422_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram423_run (by decide +kernel)

private def box30328_25_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram422_right.bind (run row30328Orientation.signs 32 0x876087308073607380526052653286708750873063b86587b3878276805287b08670873082b686728052873082b686728052873082b68673805263b882b68673825363708230652063b88673807387536072b3a0a3706370537032707250))).map Grid.toRows)
private def box30328_25_gram424_run0 : Option (Grid 12) := box30328_25_gram424_run0Rows.map Grid.ofRows
private theorem box30328_25_gram424_run0_eq : (box30328_25_gram422_right.bind (run row30328Orientation.signs 32 0x876087308073607380526052653286708750873063b86587b3878276805287b08670873082b686728052873082b686728052873082b68673805263b882b68673825363708230652063b88673807387536072b3a0a3706370537032707250)) = box30328_25_gram424_run0 := by decide +kernel

private def box30328_25_gram424_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram424_run0.bind (run row30328Orientation.signs 15 0x876087308073607380526052653286708750873063b86587b38782768052))).map Grid.toRows)
private def box30328_25_gram424_run32 : Option (Grid 12) := box30328_25_gram424_run32Rows.map Grid.ofRows
private theorem box30328_25_gram424_run32_eq : (box30328_25_gram424_run0.bind (run row30328Orientation.signs 15 0x876087308073607380526052653286708750873063b86587b38782768052)) = box30328_25_gram424_run32 := by decide +kernel

private theorem box30328_25_gram424_run : box30328_25_gram422_right.bind (run row30328Orientation.signs 47 0x876087308073607380526052653286708750873063b86587b3878276805287b08670873082b686728052873082b686728052873082b68673805263b882b68673825363708230652063b88673807387536072b3a0a3706370537032707250) = box30328_25_gram424_run32 :=
  run_from_eq row30328Orientation.signs 32 15 0x876087308073607380526052653286708750873063b86587b3878276805287b08670873082b686728052873082b686728052873082b68673805263b882b68673825363708230652063b88673807387536072b3a0a3706370537032707250 box30328_25_gram424_run0_eq (box30328_25_gram424_run32_eq)

def box30328_25_gram424 : Tree 12 := .close 47 0x876087308073607380526052653286708750873063b86587b3878276805287b08670873082b686728052873082b686728052873082b68673805263b882b68673825363708230652063b88673807387536072b3a0a3706370537032707250
private theorem box30328_25_gram424_checked : box30328_25_gram424.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram422_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram424_run (by decide +kernel)

def box30328_25_gram422 : Tree 12 := .split 19 0xa0b563726072b052a051a1b0b2a072a032a0a37072b5a0b571a5b0a5b052a051a1b0b2a02150 0 7 (83839848594065) box30328_25_gram423 box30328_25_gram424
private theorem box30328_25_gram422_checked : box30328_25_gram422.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram421_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram422_run box30328_25_gram422_left_eq box30328_25_gram422_right_eq box30328_25_gram423_checked box30328_25_gram424_checked

private def box30328_25_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram421_right.bind (run row30328Orientation.signs 18 0xb0a5a051ba2182a03120a8b782738073a85387536372a172607253703270725071502150))).map Grid.toRows)
private def box30328_25_gram425_run0 : Option (Grid 12) := box30328_25_gram425_run0Rows.map Grid.ofRows
private theorem box30328_25_gram425_run0_eq : (box30328_25_gram421_right.bind (run row30328Orientation.signs 18 0xb0a5a051ba2182a03120a8b782738073a85387536372a172607253703270725071502150)) = box30328_25_gram425_run0 := by decide +kernel

private theorem box30328_25_gram425_run : box30328_25_gram421_right.bind (run row30328Orientation.signs 18 0xb0a5a051ba2182a03120a8b782738073a85387536372a172607253703270725071502150) = box30328_25_gram425_run0 :=
  box30328_25_gram425_run0_eq

private def box30328_25_gram425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram425_run0 0 0 0 7 (83839848594065) false).map Grid.toRows)
private def box30328_25_gram425_left : Option (Grid 12) := box30328_25_gram425_leftRows.map Grid.ofRows
private theorem box30328_25_gram425_left_eq : splitChild? row30328Orientation.signs box30328_25_gram425_run0 0 0 0 7 (83839848594065) false = box30328_25_gram425_left := by decide +kernel

private def box30328_25_gram425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram425_run0 0 0 0 7 (83839848594065) true).map Grid.toRows)
private def box30328_25_gram425_right : Option (Grid 12) := box30328_25_gram425_rightRows.map Grid.ofRows
private theorem box30328_25_gram425_right_eq : splitChild? row30328Orientation.signs box30328_25_gram425_run0 0 0 0 7 (83839848594065) true = box30328_25_gram425_right := by decide +kernel

private def box30328_25_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram425_left.bind (run row30328Orientation.signs 32 0x8563538285326370327072607630652063b882b66073865385326532b37063b882b6b3a5b0a5867387538253b052b271a051b3706370531063b8b3a5b1a5867387536572a1726072b352b052b271637053703270317072507150))).map Grid.toRows)
private def box30328_25_gram426_run0 : Option (Grid 12) := box30328_25_gram426_run0Rows.map Grid.ofRows
private theorem box30328_25_gram426_run0_eq : (box30328_25_gram425_left.bind (run row30328Orientation.signs 32 0x8563538285326370327072607630652063b882b66073865385326532b37063b882b6b3a5b0a5867387538253b052b271a051b3706370531063b8b3a5b1a5867387536572a1726072b352b052b271637053703270317072507150)) = box30328_25_gram426_run0 := by decide +kernel

private def box30328_25_gram426_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram426_run0.bind (run row30328Orientation.signs 13 0x8563538285326370327072607630652063b882b6607386538532))).map Grid.toRows)
private def box30328_25_gram426_run32 : Option (Grid 12) := box30328_25_gram426_run32Rows.map Grid.ofRows
private theorem box30328_25_gram426_run32_eq : (box30328_25_gram426_run0.bind (run row30328Orientation.signs 13 0x8563538285326370327072607630652063b882b6607386538532)) = box30328_25_gram426_run32 := by decide +kernel

private theorem box30328_25_gram426_run : box30328_25_gram425_left.bind (run row30328Orientation.signs 45 0x8563538285326370327072607630652063b882b66073865385326532b37063b882b6b3a5b0a5867387538253b052b271a051b3706370531063b8b3a5b1a5867387536572a1726072b352b052b271637053703270317072507150) = box30328_25_gram426_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x8563538285326370327072607630652063b882b66073865385326532b37063b882b6b3a5b0a5867387538253b052b271a051b3706370531063b8b3a5b1a5867387536572a1726072b352b052b271637053703270317072507150 box30328_25_gram426_run0_eq (box30328_25_gram426_run32_eq)

def box30328_25_gram426 : Tree 12 := .close 45 0x8563538285326370327072607630652063b882b66073865385326532b37063b882b6b3a5b0a5867387538253b052b271a051b3706370531063b8b3a5b1a5867387536572a1726072b352b052b271637053703270317072507150
private theorem box30328_25_gram426_checked : box30328_25_gram426.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram425_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram426_run (by decide +kernel)

private def box30328_25_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram425_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram427_run0 : Option (Grid 12) := box30328_25_gram427_run0Rows.map Grid.ofRows
private theorem box30328_25_gram427_run0_eq : (box30328_25_gram425_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram427_run0 := by decide +kernel

private theorem box30328_25_gram427_run : box30328_25_gram425_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram427_run0 :=
  box30328_25_gram427_run0_eq

def box30328_25_gram427 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram427_checked : box30328_25_gram427.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram425_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram427_run (by decide +kernel)

def box30328_25_gram425 : Tree 12 := .split 18 0xb0a5a051ba2182a03120a8b782738073a85387536372a172607253703270725071502150 0 7 (83839848594065) box30328_25_gram426 box30328_25_gram427
private theorem box30328_25_gram425_checked : box30328_25_gram425.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram421_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram425_run box30328_25_gram425_left_eq box30328_25_gram425_right_eq box30328_25_gram426_checked box30328_25_gram427_checked

def box30328_25_gram421 : Tree 12 := .split 28 0x72b571a5b052a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b052a051a1b0b2a0b0a5b052a051a1b0b2a0a0b5b0a5a051b052a1b5b2a5ba75 0 5 (174567631382846) box30328_25_gram422 box30328_25_gram425
private theorem box30328_25_gram421_checked : box30328_25_gram421.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram419_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram421_run box30328_25_gram421_left_eq box30328_25_gram421_right_eq box30328_25_gram422_checked box30328_25_gram425_checked

def box30328_25_gram419 : Tree 12 := .split 0 0x0 5 7 (-188082736438698) box30328_25_gram420 box30328_25_gram421
private theorem box30328_25_gram419_checked : box30328_25_gram419.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram418_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram419_run box30328_25_gram419_left_eq box30328_25_gram419_right_eq box30328_25_gram420_checked box30328_25_gram421_checked

private def box30328_25_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram418_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram428_run0 : Option (Grid 12) := box30328_25_gram428_run0Rows.map Grid.ofRows
private theorem box30328_25_gram428_run0_eq : (box30328_25_gram418_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram428_run0 := by decide +kernel

private theorem box30328_25_gram428_run : box30328_25_gram418_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram428_run0 :=
  box30328_25_gram428_run0_eq

def box30328_25_gram428 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram428_checked : box30328_25_gram428.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram418_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram428_run (by decide +kernel)

def box30328_25_gram418 : Tree 12 := .split 0 0x0 0 7 (95180821442663) box30328_25_gram419 box30328_25_gram428
private theorem box30328_25_gram418_checked : box30328_25_gram418.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram417_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram418_run box30328_25_gram418_left_eq box30328_25_gram418_right_eq box30328_25_gram419_checked box30328_25_gram428_checked

private def box30328_25_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram417_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_25_gram429_run0 : Option (Grid 12) := box30328_25_gram429_run0Rows.map Grid.ofRows
private theorem box30328_25_gram429_run0_eq : (box30328_25_gram417_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_25_gram429_run0 := by decide +kernel

private theorem box30328_25_gram429_run : box30328_25_gram417_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_25_gram429_run0 :=
  box30328_25_gram429_run0_eq

def box30328_25_gram429 : Tree 12 := .close 1 0x7150
private theorem box30328_25_gram429_checked : box30328_25_gram429.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram417_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram429_run (by decide +kernel)

def box30328_25_gram417 : Tree 12 := .split 0 0x0 0 5 (185908604231444) box30328_25_gram418 box30328_25_gram429
theorem box30328_25_gram417_checked : box30328_25_gram417.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram416_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram417_run box30328_25_gram417_left_eq box30328_25_gram417_right_eq box30328_25_gram418_checked box30328_25_gram429_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
