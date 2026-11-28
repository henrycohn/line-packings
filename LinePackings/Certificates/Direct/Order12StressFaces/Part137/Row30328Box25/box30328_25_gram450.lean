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
private def box30328_25_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram449_left.bind (run row30328Orientation.signs 17 0x637272b571a5b2a03270b052a1b0b2a072b5a0b5b052b2a0b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_25_gram450_run0 : Option (Grid 12) := box30328_25_gram450_run0Rows.map Grid.ofRows
private theorem box30328_25_gram450_run0_eq : (box30328_25_gram449_left.bind (run row30328Orientation.signs 17 0x637272b571a5b2a03270b052a1b0b2a072b5a0b5b052b2a0b0a7a0b5b0a5ba75b075)) = box30328_25_gram450_run0 := by decide +kernel

private theorem box30328_25_gram450_run : box30328_25_gram449_left.bind (run row30328Orientation.signs 17 0x637272b571a5b2a03270b052a1b0b2a072b5a0b5b052b2a0b0a7a0b5b0a5ba75b075) = box30328_25_gram450_run0 :=
  box30328_25_gram450_run0_eq

private def box30328_25_gram450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram450_run0 0 0 0 7 (106521794291261) false).map Grid.toRows)
private def box30328_25_gram450_left : Option (Grid 12) := box30328_25_gram450_leftRows.map Grid.ofRows
private theorem box30328_25_gram450_left_eq : splitChild? row30328Orientation.signs box30328_25_gram450_run0 0 0 0 7 (106521794291261) false = box30328_25_gram450_left := by decide +kernel

private def box30328_25_gram450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram450_run0 0 0 0 7 (106521794291261) true).map Grid.toRows)
private def box30328_25_gram450_right : Option (Grid 12) := box30328_25_gram450_rightRows.map Grid.ofRows
private theorem box30328_25_gram450_right_eq : splitChild? row30328Orientation.signs box30328_25_gram450_run0 0 0 0 7 (106521794291261) true = box30328_25_gram450_right := by decide +kernel

private def box30328_25_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram450_left.bind (run row30328Orientation.signs 3 0x6370607272a0))).map Grid.toRows)
private def box30328_25_gram451_run0 : Option (Grid 12) := box30328_25_gram451_run0Rows.map Grid.ofRows
private theorem box30328_25_gram451_run0_eq : (box30328_25_gram450_left.bind (run row30328Orientation.signs 3 0x6370607272a0)) = box30328_25_gram451_run0 := by decide +kernel

private theorem box30328_25_gram451_run : box30328_25_gram450_left.bind (run row30328Orientation.signs 3 0x6370607272a0) = box30328_25_gram451_run0 :=
  box30328_25_gram451_run0_eq

private def box30328_25_gram451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram451_run0 0 0 0 5 (174567631382846) false).map Grid.toRows)
private def box30328_25_gram451_left : Option (Grid 12) := box30328_25_gram451_leftRows.map Grid.ofRows
private theorem box30328_25_gram451_left_eq : splitChild? row30328Orientation.signs box30328_25_gram451_run0 0 0 0 5 (174567631382846) false = box30328_25_gram451_left := by decide +kernel

private def box30328_25_gram451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram451_run0 0 0 0 5 (174567631382846) true).map Grid.toRows)
private def box30328_25_gram451_right : Option (Grid 12) := box30328_25_gram451_rightRows.map Grid.ofRows
private theorem box30328_25_gram451_right_eq : splitChild? row30328Orientation.signs box30328_25_gram451_run0 0 0 0 5 (174567631382846) true = box30328_25_gram451_right := by decide +kernel

private def box30328_25_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram451_left.bind (run row30328Orientation.signs 7 0x6370607272a0a051a1b0b0522150))).map Grid.toRows)
private def box30328_25_gram452_run0 : Option (Grid 12) := box30328_25_gram452_run0Rows.map Grid.ofRows
private theorem box30328_25_gram452_run0_eq : (box30328_25_gram451_left.bind (run row30328Orientation.signs 7 0x6370607272a0a051a1b0b0522150)) = box30328_25_gram452_run0 := by decide +kernel

private theorem box30328_25_gram452_run : box30328_25_gram451_left.bind (run row30328Orientation.signs 7 0x6370607272a0a051a1b0b0522150) = box30328_25_gram452_run0 :=
  box30328_25_gram452_run0_eq

private def box30328_25_gram452_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram452_run0 0 0 5 7 (-157321016203784) false).map Grid.toRows)
private def box30328_25_gram452_left : Option (Grid 12) := box30328_25_gram452_leftRows.map Grid.ofRows
private theorem box30328_25_gram452_left_eq : splitChild? row30328Orientation.signs box30328_25_gram452_run0 0 0 5 7 (-157321016203784) false = box30328_25_gram452_left := by decide +kernel

private def box30328_25_gram452_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram452_run0 0 0 5 7 (-157321016203784) true).map Grid.toRows)
private def box30328_25_gram452_right : Option (Grid 12) := box30328_25_gram452_rightRows.map Grid.ofRows
private theorem box30328_25_gram452_right_eq : splitChild? row30328Orientation.signs box30328_25_gram452_run0 0 0 5 7 (-157321016203784) true = box30328_25_gram452_right := by decide +kernel

private def box30328_25_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram452_left.bind (run row30328Orientation.signs 32 0x856386535382853265326370763063b860b882b6b3a5b0a58073875386538253b0528052605265326571a051a1b0b2a0b3706370b3105310321063b882b6a2b5a0b5b1a5b0a586738253b3a26572a37261726072b052a051a1b0b2a0637032703170825063b8a2b572b5a0b5b3a5b1a571a5b0a5ba75b275a175867382738073875331726072b352b052b2715370327072507150))).map Grid.toRows)
private def box30328_25_gram453_run0 : Option (Grid 12) := box30328_25_gram453_run0Rows.map Grid.ofRows
private theorem box30328_25_gram453_run0_eq : (box30328_25_gram452_left.bind (run row30328Orientation.signs 32 0x856386535382853265326370763063b860b882b6b3a5b0a58073875386538253b0528052605265326571a051a1b0b2a0b3706370b3105310321063b882b6a2b5a0b5b1a5b0a586738253b3a26572a37261726072b052a051a1b0b2a0637032703170825063b8a2b572b5a0b5b3a5b1a571a5b0a5ba75b275a175867382738073875331726072b352b052b2715370327072507150)) = box30328_25_gram453_run0 := by decide +kernel

private def box30328_25_gram453_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram453_run0.bind (run row30328Orientation.signs 32 0x856386535382853265326370763063b860b882b6b3a5b0a58073875386538253b0528052605265326571a051a1b0b2a0b3706370b3105310321063b882b6a2b5a0b5b1a5b0a586738253b3a26572a37261726072))).map Grid.toRows)
private def box30328_25_gram453_run32 : Option (Grid 12) := box30328_25_gram453_run32Rows.map Grid.ofRows
private theorem box30328_25_gram453_run32_eq : (box30328_25_gram453_run0.bind (run row30328Orientation.signs 32 0x856386535382853265326370763063b860b882b6b3a5b0a58073875386538253b0528052605265326571a051a1b0b2a0b3706370b3105310321063b882b6a2b5a0b5b1a5b0a586738253b3a26572a37261726072)) = box30328_25_gram453_run32 := by decide +kernel

private def box30328_25_gram453_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram453_run32.bind (run row30328Orientation.signs 10 0x856386535382853265326370763063b860b882b6))).map Grid.toRows)
private def box30328_25_gram453_run64 : Option (Grid 12) := box30328_25_gram453_run64Rows.map Grid.ofRows
private theorem box30328_25_gram453_run64_eq : (box30328_25_gram453_run32.bind (run row30328Orientation.signs 10 0x856386535382853265326370763063b860b882b6)) = box30328_25_gram453_run64 := by decide +kernel

private theorem box30328_25_gram453_run : box30328_25_gram452_left.bind (run row30328Orientation.signs 74 0x856386535382853265326370763063b860b882b6b3a5b0a58073875386538253b0528052605265326571a051a1b0b2a0b3706370b3105310321063b882b6a2b5a0b5b1a5b0a586738253b3a26572a37261726072b052a051a1b0b2a0637032703170825063b8a2b572b5a0b5b3a5b1a571a5b0a5ba75b275a175867382738073875331726072b352b052b2715370327072507150) = box30328_25_gram453_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0x856386535382853265326370763063b860b882b6b3a5b0a58073875386538253b0528052605265326571a051a1b0b2a0b3706370b3105310321063b882b6a2b5a0b5b1a5b0a586738253b3a26572a37261726072b052a051a1b0b2a0637032703170825063b8a2b572b5a0b5b3a5b1a571a5b0a5ba75b275a175867382738073875331726072b352b052b2715370327072507150 box30328_25_gram453_run0_eq (run_from_eq row30328Orientation.signs 32 10 0x856386535382853265326370763063b860b882b6b3a5b0a58073875386538253b0528052605265326571a051a1b0b2a0b3706370b3105310321063b882b6a2b5a0b5b1a5b0a586738253b3a26572a37261726072 box30328_25_gram453_run32_eq (box30328_25_gram453_run64_eq))

def box30328_25_gram453 : Tree 12 := .close 74 0x856386535382853265326370763063b860b882b6b3a5b0a58073875386538253b0528052605265326571a051a1b0b2a0b3706370b3105310321063b882b6a2b5a0b5b1a5b0a586738253b3a26572a37261726072b052a051a1b0b2a0637032703170825063b8a2b572b5a0b5b3a5b1a571a5b0a5ba75b275a175867382738073875331726072b352b052b2715370327072507150
private theorem box30328_25_gram453_checked : box30328_25_gram453.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram452_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram453_run (by decide +kernel)

private def box30328_25_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram452_right.bind (run row30328Orientation.signs 32 0x768086708730763063b8867587658073607365726072876280528732653272a08730b31063b882b680b6a2b5b3a5b1a58673807387538253b052a051a1b0b2a082a06370b3105310321063b882b6a2b5a0b5b1a5b0a5b052a051a1b086a0b2a03170b310a2b5a0b5b1a5b0a5a8758073a853a67231726072b052a05187b0a1b071b0b2a072a0a3703270a8b7b3a7a2b572b5a0b5b1a571a5b0a5ba75807387535370))).map Grid.toRows)
private def box30328_25_gram454_run0 : Option (Grid 12) := box30328_25_gram454_run0Rows.map Grid.ofRows
private theorem box30328_25_gram454_run0_eq : (box30328_25_gram452_right.bind (run row30328Orientation.signs 32 0x768086708730763063b8867587658073607365726072876280528732653272a08730b31063b882b680b6a2b5b3a5b1a58673807387538253b052a051a1b0b2a082a06370b3105310321063b882b6a2b5a0b5b1a5b0a5b052a051a1b086a0b2a03170b310a2b5a0b5b1a5b0a5a8758073a853a67231726072b052a05187b0a1b071b0b2a072a0a3703270a8b7b3a7a2b572b5a0b5b1a571a5b0a5ba75807387535370)) = box30328_25_gram454_run0 := by decide +kernel

private def box30328_25_gram454_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram454_run0.bind (run row30328Orientation.signs 32 0x768086708730763063b8867587658073607365726072876280528732653272a08730b31063b882b680b6a2b5b3a5b1a58673807387538253b052a051a1b0b2a082a06370b3105310321063b882b6a2b5a0b5b1a5b0a5b052a051a1b086a0b2a03170))).map Grid.toRows)
private def box30328_25_gram454_run32 : Option (Grid 12) := box30328_25_gram454_run32Rows.map Grid.ofRows
private theorem box30328_25_gram454_run32_eq : (box30328_25_gram454_run0.bind (run row30328Orientation.signs 32 0x768086708730763063b8867587658073607365726072876280528732653272a08730b31063b882b680b6a2b5b3a5b1a58673807387538253b052a051a1b0b2a082a06370b3105310321063b882b6a2b5a0b5b1a5b0a5b052a051a1b086a0b2a03170)) = box30328_25_gram454_run32 := by decide +kernel

private def box30328_25_gram454_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram454_run32.bind (run row30328Orientation.signs 17 0x768086708730763063b8867587658073607365726072876280528732653272a08730))).map Grid.toRows)
private def box30328_25_gram454_run64 : Option (Grid 12) := box30328_25_gram454_run64Rows.map Grid.ofRows
private theorem box30328_25_gram454_run64_eq : (box30328_25_gram454_run32.bind (run row30328Orientation.signs 17 0x768086708730763063b8867587658073607365726072876280528732653272a08730)) = box30328_25_gram454_run64 := by decide +kernel

private theorem box30328_25_gram454_run : box30328_25_gram452_right.bind (run row30328Orientation.signs 81 0x768086708730763063b8867587658073607365726072876280528732653272a08730b31063b882b680b6a2b5b3a5b1a58673807387538253b052a051a1b0b2a082a06370b3105310321063b882b6a2b5a0b5b1a5b0a5b052a051a1b086a0b2a03170b310a2b5a0b5b1a5b0a5a8758073a853a67231726072b052a05187b0a1b071b0b2a072a0a3703270a8b7b3a7a2b572b5a0b5b1a571a5b0a5ba75807387535370) = box30328_25_gram454_run64 :=
  run_from_eq row30328Orientation.signs 32 49 0x768086708730763063b8867587658073607365726072876280528732653272a08730b31063b882b680b6a2b5b3a5b1a58673807387538253b052a051a1b0b2a082a06370b3105310321063b882b6a2b5a0b5b1a5b0a5b052a051a1b086a0b2a03170b310a2b5a0b5b1a5b0a5a8758073a853a67231726072b052a05187b0a1b071b0b2a072a0a3703270a8b7b3a7a2b572b5a0b5b1a571a5b0a5ba75807387535370 box30328_25_gram454_run0_eq (run_from_eq row30328Orientation.signs 32 17 0x768086708730763063b8867587658073607365726072876280528732653272a08730b31063b882b680b6a2b5b3a5b1a58673807387538253b052a051a1b0b2a082a06370b3105310321063b882b6a2b5a0b5b1a5b0a5b052a051a1b086a0b2a03170 box30328_25_gram454_run32_eq (box30328_25_gram454_run64_eq))

def box30328_25_gram454 : Tree 12 := .close 81 0x768086708730763063b8867587658073607365726072876280528732653272a08730b31063b882b680b6a2b5b3a5b1a58673807387538253b052a051a1b0b2a082a06370b3105310321063b882b6a2b5a0b5b1a5b0a5b052a051a1b086a0b2a03170b310a2b5a0b5b1a5b0a5a8758073a853a67231726072b052a05187b0a1b071b0b2a072a0a3703270a8b7b3a7a2b572b5a0b5b1a571a5b0a5ba75807387535370
private theorem box30328_25_gram454_checked : box30328_25_gram454.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram452_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram454_run (by decide +kernel)

def box30328_25_gram452 : Tree 12 := .split 7 0x6370607272a0a051a1b0b0522150 5 7 (-157321016203784) box30328_25_gram453 box30328_25_gram454
private theorem box30328_25_gram452_checked : box30328_25_gram452.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram451_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram452_run box30328_25_gram452_left_eq box30328_25_gram452_right_eq box30328_25_gram453_checked box30328_25_gram454_checked

private def box30328_25_gram455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram451_right.bind (run row30328Orientation.signs 32 0x6520658760738750873063b8b3a58673807387538052b310531063b882b6867382536370317063b8b3a5b1a571a5b0a5867382738753a17231726072b352b052b27153703270725071502150))).map Grid.toRows)
private def box30328_25_gram455_run0 : Option (Grid 12) := box30328_25_gram455_run0Rows.map Grid.ofRows
private theorem box30328_25_gram455_run0_eq : (box30328_25_gram451_right.bind (run row30328Orientation.signs 32 0x6520658760738750873063b8b3a58673807387538052b310531063b882b6867382536370317063b8b3a5b1a571a5b0a5867382738753a17231726072b352b052b27153703270725071502150)) = box30328_25_gram455_run0 := by decide +kernel

private def box30328_25_gram455_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram455_run0.bind (run row30328Orientation.signs 6 0x6520658760738750873063b8))).map Grid.toRows)
private def box30328_25_gram455_run32 : Option (Grid 12) := box30328_25_gram455_run32Rows.map Grid.ofRows
private theorem box30328_25_gram455_run32_eq : (box30328_25_gram455_run0.bind (run row30328Orientation.signs 6 0x6520658760738750873063b8)) = box30328_25_gram455_run32 := by decide +kernel

private theorem box30328_25_gram455_run : box30328_25_gram451_right.bind (run row30328Orientation.signs 38 0x6520658760738750873063b8b3a58673807387538052b310531063b882b6867382536370317063b8b3a5b1a571a5b0a5867382738753a17231726072b352b052b27153703270725071502150) = box30328_25_gram455_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x6520658760738750873063b8b3a58673807387538052b310531063b882b6867382536370317063b8b3a5b1a571a5b0a5867382738753a17231726072b352b052b27153703270725071502150 box30328_25_gram455_run0_eq (box30328_25_gram455_run32_eq)

def box30328_25_gram455 : Tree 12 := .close 38 0x6520658760738750873063b8b3a58673807387538052b310531063b882b6867382536370317063b8b3a5b1a571a5b0a5867382738753a17231726072b352b052b27153703270725071502150
private theorem box30328_25_gram455_checked : box30328_25_gram455.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram451_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram455_run (by decide +kernel)

def box30328_25_gram451 : Tree 12 := .split 3 0x6370607272a0 0 5 (174567631382846) box30328_25_gram452 box30328_25_gram455
private theorem box30328_25_gram451_checked : box30328_25_gram451.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram450_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram451_run box30328_25_gram451_left_eq box30328_25_gram451_right_eq box30328_25_gram452_checked box30328_25_gram455_checked

private def box30328_25_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram450_right.bind (run row30328Orientation.signs 32 0x60b86587b0878276728580738052605287b082508730658782b68073805287b086708250873082b68073805287b08670873082b68073805287b08670873082b68073805287b08670873082b68052867082b68073825387b032a08670a370a0b58073805287b082b6b0528052867082b68073825387b0b2a032a08670a370a0b58073b05287b0b2a082a08230a8b7b0a5a0738073a85387536072537072507230))).map Grid.toRows)
private def box30328_25_gram456_run0 : Option (Grid 12) := box30328_25_gram456_run0Rows.map Grid.ofRows
private theorem box30328_25_gram456_run0_eq : (box30328_25_gram450_right.bind (run row30328Orientation.signs 32 0x60b86587b0878276728580738052605287b082508730658782b68073805287b086708250873082b68073805287b08670873082b68073805287b08670873082b68073805287b08670873082b68052867082b68073825387b032a08670a370a0b58073805287b082b6b0528052867082b68073825387b0b2a032a08670a370a0b58073b05287b0b2a082a08230a8b7b0a5a0738073a85387536072537072507230)) = box30328_25_gram456_run0 := by decide +kernel

private def box30328_25_gram456_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram456_run0.bind (run row30328Orientation.signs 32 0x60b86587b0878276728580738052605287b082508730658782b68073805287b086708250873082b68073805287b08670873082b68073805287b08670873082b68073805287b08670873082b68052867082b68073825387b032a08670a370a0b5))).map Grid.toRows)
private def box30328_25_gram456_run32 : Option (Grid 12) := box30328_25_gram456_run32Rows.map Grid.ofRows
private theorem box30328_25_gram456_run32_eq : (box30328_25_gram456_run0.bind (run row30328Orientation.signs 32 0x60b86587b0878276728580738052605287b082508730658782b68073805287b086708250873082b68073805287b08670873082b68073805287b08670873082b68073805287b08670873082b68052867082b68073825387b032a08670a370a0b5)) = box30328_25_gram456_run32 := by decide +kernel

private def box30328_25_gram456_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram456_run32.bind (run row30328Orientation.signs 16 0x60b86587b0878276728580738052605287b082508730658782b68073805287b0))).map Grid.toRows)
private def box30328_25_gram456_run64 : Option (Grid 12) := box30328_25_gram456_run64Rows.map Grid.ofRows
private theorem box30328_25_gram456_run64_eq : (box30328_25_gram456_run32.bind (run row30328Orientation.signs 16 0x60b86587b0878276728580738052605287b082508730658782b68073805287b0)) = box30328_25_gram456_run64 := by decide +kernel

private theorem box30328_25_gram456_run : box30328_25_gram450_right.bind (run row30328Orientation.signs 80 0x60b86587b0878276728580738052605287b082508730658782b68073805287b086708250873082b68073805287b08670873082b68073805287b08670873082b68073805287b08670873082b68052867082b68073825387b032a08670a370a0b58073805287b082b6b0528052867082b68073825387b0b2a032a08670a370a0b58073b05287b0b2a082a08230a8b7b0a5a0738073a85387536072537072507230) = box30328_25_gram456_run64 :=
  run_from_eq row30328Orientation.signs 32 48 0x60b86587b0878276728580738052605287b082508730658782b68073805287b086708250873082b68073805287b08670873082b68073805287b08670873082b68073805287b08670873082b68052867082b68073825387b032a08670a370a0b58073805287b082b6b0528052867082b68073825387b0b2a032a08670a370a0b58073b05287b0b2a082a08230a8b7b0a5a0738073a85387536072537072507230 box30328_25_gram456_run0_eq (run_from_eq row30328Orientation.signs 32 16 0x60b86587b0878276728580738052605287b082508730658782b68073805287b086708250873082b68073805287b08670873082b68073805287b08670873082b68073805287b08670873082b68052867082b68073825387b032a08670a370a0b5 box30328_25_gram456_run32_eq (box30328_25_gram456_run64_eq))

private def box30328_25_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram456_run64 0 0 0 5 (174567631382846) false).map Grid.toRows)
private def box30328_25_gram456_left : Option (Grid 12) := box30328_25_gram456_leftRows.map Grid.ofRows
private theorem box30328_25_gram456_left_eq : splitChild? row30328Orientation.signs box30328_25_gram456_run64 0 0 0 5 (174567631382846) false = box30328_25_gram456_left := by decide +kernel

private def box30328_25_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_25_gram456_run64 0 0 0 5 (174567631382846) true).map Grid.toRows)
private def box30328_25_gram456_right : Option (Grid 12) := box30328_25_gram456_rightRows.map Grid.ofRows
private theorem box30328_25_gram456_right_eq : splitChild? row30328Orientation.signs box30328_25_gram456_run64 0 0 0 5 (174567631382846) true = box30328_25_gram456_right := by decide +kernel

private def box30328_25_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram456_left.bind (run row30328Orientation.signs 1 0x8520))).map Grid.toRows)
private def box30328_25_gram457_run0 : Option (Grid 12) := box30328_25_gram457_run0Rows.map Grid.ofRows
private theorem box30328_25_gram457_run0_eq : (box30328_25_gram456_left.bind (run row30328Orientation.signs 1 0x8520)) = box30328_25_gram457_run0 := by decide +kernel

private theorem box30328_25_gram457_run : box30328_25_gram456_left.bind (run row30328Orientation.signs 1 0x8520) = box30328_25_gram457_run0 :=
  box30328_25_gram457_run0_eq

def box30328_25_gram457 : Tree 12 := .close 1 0x8520
private theorem box30328_25_gram457_checked : box30328_25_gram457.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram456_left = true :=
  Tree.checkToFrom_close_eq box30328_25_gram457_run (by decide +kernel)

private def box30328_25_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_25_gram456_right.bind (run row30328Orientation.signs 1 0x6520))).map Grid.toRows)
private def box30328_25_gram458_run0 : Option (Grid 12) := box30328_25_gram458_run0Rows.map Grid.ofRows
private theorem box30328_25_gram458_run0_eq : (box30328_25_gram456_right.bind (run row30328Orientation.signs 1 0x6520)) = box30328_25_gram458_run0 := by decide +kernel

private theorem box30328_25_gram458_run : box30328_25_gram456_right.bind (run row30328Orientation.signs 1 0x6520) = box30328_25_gram458_run0 :=
  box30328_25_gram458_run0_eq

def box30328_25_gram458 : Tree 12 := .close 1 0x6520
private theorem box30328_25_gram458_checked : box30328_25_gram458.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram456_right = true :=
  Tree.checkToFrom_close_eq box30328_25_gram458_run (by decide +kernel)

def box30328_25_gram456 : Tree 12 := .split 80 0x60b86587b0878276728580738052605287b082508730658782b68073805287b086708250873082b68073805287b08670873082b68073805287b08670873082b68073805287b08670873082b68052867082b68073825387b032a08670a370a0b58073805287b082b6b0528052867082b68073825387b0b2a032a08670a370a0b58073b05287b0b2a082a08230a8b7b0a5a0738073a85387536072537072507230 0 5 (174567631382846) box30328_25_gram457 box30328_25_gram458
private theorem box30328_25_gram456_checked : box30328_25_gram456.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram450_right = true :=
  Tree.checkToFrom_split_eq box30328_25_gram456_run box30328_25_gram456_left_eq box30328_25_gram456_right_eq box30328_25_gram457_checked box30328_25_gram458_checked

def box30328_25_gram450 : Tree 12 := .split 17 0x637272b571a5b2a03270b052a1b0b2a072b5a0b5b052b2a0b0a7a0b5b0a5ba75b075 0 7 (106521794291261) box30328_25_gram451 box30328_25_gram456
theorem box30328_25_gram450_checked : box30328_25_gram450.checkToFrom row30328Orientation.signs (fun _ => false) box30328_25_gram449_left = true :=
  Tree.checkToFrom_split_eq box30328_25_gram450_run box30328_25_gram450_left_eq box30328_25_gram450_right_eq box30328_25_gram451_checked box30328_25_gram456_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
