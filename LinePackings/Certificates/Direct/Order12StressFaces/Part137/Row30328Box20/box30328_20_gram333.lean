module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box20.Bounds

/-! # Gram checks for row 30328 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_20_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram323_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_20_gram333_run0 : Option (Grid 12) := box30328_20_gram333_run0Rows.map Grid.ofRows
private theorem box30328_20_gram333_run0_eq : (box30328_20_gram323_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_20_gram333_run0 := by decide +kernel

private theorem box30328_20_gram333_run : box30328_20_gram323_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_20_gram333_run0 :=
  box30328_20_gram333_run0_eq

private def box30328_20_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram333_run0 0 0 5 7 (-144259190227577) false).map Grid.toRows)
private def box30328_20_gram333_left : Option (Grid 12) := box30328_20_gram333_leftRows.map Grid.ofRows
private theorem box30328_20_gram333_left_eq : splitChild? row30328Orientation.signs box30328_20_gram333_run0 0 0 5 7 (-144259190227577) false = box30328_20_gram333_left := by decide +kernel

private def box30328_20_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram333_run0 0 0 5 7 (-144259190227577) true).map Grid.toRows)
private def box30328_20_gram333_right : Option (Grid 12) := box30328_20_gram333_rightRows.map Grid.ofRows
private theorem box30328_20_gram333_right_eq : splitChild? row30328Orientation.signs box30328_20_gram333_run0 0 0 5 7 (-144259190227577) true = box30328_20_gram333_right := by decide +kernel

private def box30328_20_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram333_left.bind (run row30328Orientation.signs 12 0xb0526372327072b5a0b5b2a072a0b0a7a0b5b0a5ba75b075))).map Grid.toRows)
private def box30328_20_gram334_run0 : Option (Grid 12) := box30328_20_gram334_run0Rows.map Grid.ofRows
private theorem box30328_20_gram334_run0_eq : (box30328_20_gram333_left.bind (run row30328Orientation.signs 12 0xb0526372327072b5a0b5b2a072a0b0a7a0b5b0a5ba75b075)) = box30328_20_gram334_run0 := by decide +kernel

private theorem box30328_20_gram334_run : box30328_20_gram333_left.bind (run row30328Orientation.signs 12 0xb0526372327072b5a0b5b2a072a0b0a7a0b5b0a5ba75b075) = box30328_20_gram334_run0 :=
  box30328_20_gram334_run0_eq

private def box30328_20_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram334_run0 0 0 0 5 (173305477418108) false).map Grid.toRows)
private def box30328_20_gram334_left : Option (Grid 12) := box30328_20_gram334_leftRows.map Grid.ofRows
private theorem box30328_20_gram334_left_eq : splitChild? row30328Orientation.signs box30328_20_gram334_run0 0 0 0 5 (173305477418108) false = box30328_20_gram334_left := by decide +kernel

private def box30328_20_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram334_run0 0 0 0 5 (173305477418108) true).map Grid.toRows)
private def box30328_20_gram334_right : Option (Grid 12) := box30328_20_gram334_rightRows.map Grid.ofRows
private theorem box30328_20_gram334_right_eq : splitChild? row30328Orientation.signs box30328_20_gram334_run0 0 0 0 5 (173305477418108) true = box30328_20_gram334_right := by decide +kernel

private def box30328_20_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram334_left.bind (run row30328Orientation.signs 12 0xa051a1b072b5a0b571a5b052a1b0b2a0a0b5b052b2a02150))).map Grid.toRows)
private def box30328_20_gram335_run0 : Option (Grid 12) := box30328_20_gram335_run0Rows.map Grid.ofRows
private theorem box30328_20_gram335_run0_eq : (box30328_20_gram334_left.bind (run row30328Orientation.signs 12 0xa051a1b072b5a0b571a5b052a1b0b2a0a0b5b052b2a02150)) = box30328_20_gram335_run0 := by decide +kernel

private theorem box30328_20_gram335_run : box30328_20_gram334_left.bind (run row30328Orientation.signs 12 0xa051a1b072b5a0b571a5b052a1b0b2a0a0b5b052b2a02150) = box30328_20_gram335_run0 :=
  box30328_20_gram335_run0_eq

private def box30328_20_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram335_run0 0 0 0 7 (104582511931712) false).map Grid.toRows)
private def box30328_20_gram335_left : Option (Grid 12) := box30328_20_gram335_leftRows.map Grid.ofRows
private theorem box30328_20_gram335_left_eq : splitChild? row30328Orientation.signs box30328_20_gram335_run0 0 0 0 7 (104582511931712) false = box30328_20_gram335_left := by decide +kernel

private def box30328_20_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram335_run0 0 0 0 7 (104582511931712) true).map Grid.toRows)
private def box30328_20_gram335_right : Option (Grid 12) := box30328_20_gram335_rightRows.map Grid.ofRows
private theorem box30328_20_gram335_right_eq : splitChild? row30328Orientation.signs box30328_20_gram335_run0 0 0 0 7 (104582511931712) true = box30328_20_gram335_right := by decide +kernel

private def box30328_20_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram335_left.bind (run row30328Orientation.signs 32 0x852082b6807386538253538287628052653263b882b686738253b3a063b8b3a5867382738753a372b352531032106370317065203172607271b072a0327071207210))).map Grid.toRows)
private def box30328_20_gram336_run0 : Option (Grid 12) := box30328_20_gram336_run0Rows.map Grid.ofRows
private theorem box30328_20_gram336_run0_eq : (box30328_20_gram335_left.bind (run row30328Orientation.signs 32 0x852082b6807386538253538287628052653263b882b686738253b3a063b8b3a5867382738753a372b352531032106370317065203172607271b072a0327071207210)) = box30328_20_gram336_run0 := by decide +kernel

private def box30328_20_gram336_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram336_run0.bind (run row30328Orientation.signs 1 0x8520))).map Grid.toRows)
private def box30328_20_gram336_run32 : Option (Grid 12) := box30328_20_gram336_run32Rows.map Grid.ofRows
private theorem box30328_20_gram336_run32_eq : (box30328_20_gram336_run0.bind (run row30328Orientation.signs 1 0x8520)) = box30328_20_gram336_run32 := by decide +kernel

private theorem box30328_20_gram336_run : box30328_20_gram335_left.bind (run row30328Orientation.signs 33 0x852082b6807386538253538287628052653263b882b686738253b3a063b8b3a5867382738753a372b352531032106370317065203172607271b072a0327071207210) = box30328_20_gram336_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x852082b6807386538253538287628052653263b882b686738253b3a063b8b3a5867382738753a372b352531032106370317065203172607271b072a0327071207210 box30328_20_gram336_run0_eq (box30328_20_gram336_run32_eq)

def box30328_20_gram336 : Tree 12 := .close 33 0x852082b6807386538253538287628052653263b882b686738253b3a063b8b3a5867382738753a372b352531032106370317065203172607271b072a0327071207210
private theorem box30328_20_gram336_checked : box30328_20_gram336.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram335_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram336_run (by decide +kernel)

private def box30328_20_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram335_right.bind (run row30328Orientation.signs 32 0xa37272a032a086706370a8b7a2b5a0b58073a3726072b05287b071b0b2a072a032a0a0b58073a37232a0a372b05287b0b2a072a032a0a3708230b0a5a0738073))).map Grid.toRows)
private def box30328_20_gram337_run0 : Option (Grid 12) := box30328_20_gram337_run0Rows.map Grid.ofRows
private theorem box30328_20_gram337_run0_eq : (box30328_20_gram335_right.bind (run row30328Orientation.signs 32 0xa37272a032a086706370a8b7a2b5a0b58073a3726072b05287b071b0b2a072a032a0a0b58073a37232a0a372b05287b0b2a072a032a0a3708230b0a5a0738073)) = box30328_20_gram337_run0 := by decide +kernel

private theorem box30328_20_gram337_run : box30328_20_gram335_right.bind (run row30328Orientation.signs 32 0xa37272a032a086706370a8b7a2b5a0b58073a3726072b05287b071b0b2a072a032a0a0b58073a37232a0a372b05287b0b2a072a032a0a3708230b0a5a0738073) = box30328_20_gram337_run0 :=
  box30328_20_gram337_run0_eq

private def box30328_20_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram337_run0 0 0 5 7 (-154827151883199) false).map Grid.toRows)
private def box30328_20_gram337_left : Option (Grid 12) := box30328_20_gram337_leftRows.map Grid.ofRows
private theorem box30328_20_gram337_left_eq : splitChild? row30328Orientation.signs box30328_20_gram337_run0 0 0 5 7 (-154827151883199) false = box30328_20_gram337_left := by decide +kernel

private def box30328_20_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram337_run0 0 0 5 7 (-154827151883199) true).map Grid.toRows)
private def box30328_20_gram337_right : Option (Grid 12) := box30328_20_gram337_rightRows.map Grid.ofRows
private theorem box30328_20_gram337_right_eq : splitChild? row30328Orientation.signs box30328_20_gram337_run0 0 0 5 7 (-154827151883199) true = box30328_20_gram337_right := by decide +kernel

private def box30328_20_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram337_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_20_gram338_run0 : Option (Grid 12) := box30328_20_gram338_run0Rows.map Grid.ofRows
private theorem box30328_20_gram338_run0_eq : (box30328_20_gram337_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_20_gram338_run0 := by decide +kernel

private theorem box30328_20_gram338_run : box30328_20_gram337_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_20_gram338_run0 :=
  box30328_20_gram338_run0_eq

def box30328_20_gram338 : Tree 12 := .close 1 0x7150
private theorem box30328_20_gram338_checked : box30328_20_gram338.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram337_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram338_run (by decide +kernel)

private def box30328_20_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram337_right.bind (run row30328Orientation.signs 32 0x85638653538265728532653232a06370763063b860b8a3b782b680b6a2b5b3a58673807387538253b3706370b3105310321063b886736072b05287b0b3a0b2a082a072a0a3703170713063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75a8753172b3a032a0))).map Grid.toRows)
private def box30328_20_gram339_run0 : Option (Grid 12) := box30328_20_gram339_run0Rows.map Grid.ofRows
private theorem box30328_20_gram339_run0_eq : (box30328_20_gram337_right.bind (run row30328Orientation.signs 32 0x85638653538265728532653232a06370763063b860b8a3b782b680b6a2b5b3a58673807387538253b3706370b3105310321063b886736072b05287b0b3a0b2a082a072a0a3703170713063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75a8753172b3a032a0)) = box30328_20_gram339_run0 := by decide +kernel

private def box30328_20_gram339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram339_run0.bind (run row30328Orientation.signs 18 0x85638653538265728532653232a06370763063b860b8a3b782b680b6a2b5b3a586738073))).map Grid.toRows)
private def box30328_20_gram339_run32 : Option (Grid 12) := box30328_20_gram339_run32Rows.map Grid.ofRows
private theorem box30328_20_gram339_run32_eq : (box30328_20_gram339_run0.bind (run row30328Orientation.signs 18 0x85638653538265728532653232a06370763063b860b8a3b782b680b6a2b5b3a586738073)) = box30328_20_gram339_run32 := by decide +kernel

private theorem box30328_20_gram339_run : box30328_20_gram337_right.bind (run row30328Orientation.signs 50 0x85638653538265728532653232a06370763063b860b8a3b782b680b6a2b5b3a58673807387538253b3706370b3105310321063b886736072b05287b0b3a0b2a082a072a0a3703170713063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75a8753172b3a032a0) = box30328_20_gram339_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x85638653538265728532653232a06370763063b860b8a3b782b680b6a2b5b3a58673807387538253b3706370b3105310321063b886736072b05287b0b3a0b2a082a072a0a3703170713063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75a8753172b3a032a0 box30328_20_gram339_run0_eq (box30328_20_gram339_run32_eq)

def box30328_20_gram339 : Tree 12 := .close 50 0x85638653538265728532653232a06370763063b860b8a3b782b680b6a2b5b3a58673807387538253b3706370b3105310321063b886736072b05287b0b3a0b2a082a072a0a3703170713063b8b3a7a2b572b5a0b5b1a571a5b0a5ba75a8753172b3a032a0
private theorem box30328_20_gram339_checked : box30328_20_gram339.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram337_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram339_run (by decide +kernel)

def box30328_20_gram337 : Tree 12 := .split 32 0xa37272a032a086706370a8b7a2b5a0b58073a3726072b05287b071b0b2a072a032a0a0b58073a37232a0a372b05287b0b2a072a032a0a3708230b0a5a0738073 5 7 (-154827151883199) box30328_20_gram338 box30328_20_gram339
private theorem box30328_20_gram337_checked : box30328_20_gram337.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram335_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram337_run box30328_20_gram337_left_eq box30328_20_gram337_right_eq box30328_20_gram338_checked box30328_20_gram339_checked

def box30328_20_gram335 : Tree 12 := .split 12 0xa051a1b072b5a0b571a5b052a1b0b2a0a0b5b052b2a02150 0 7 (104582511931712) box30328_20_gram336 box30328_20_gram337
private theorem box30328_20_gram335_checked : box30328_20_gram335.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram334_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram335_run box30328_20_gram335_left_eq box30328_20_gram335_right_eq box30328_20_gram336_checked box30328_20_gram337_checked

private def box30328_20_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram334_right.bind (run row30328Orientation.signs 18 0xa0b5b052b2a072b5a0b571a5b052a1b0b2a08230a0b5b0a580738753b052b2a053702150))).map Grid.toRows)
private def box30328_20_gram340_run0 : Option (Grid 12) := box30328_20_gram340_run0Rows.map Grid.ofRows
private theorem box30328_20_gram340_run0_eq : (box30328_20_gram334_right.bind (run row30328Orientation.signs 18 0xa0b5b052b2a072b5a0b571a5b052a1b0b2a08230a0b5b0a580738753b052b2a053702150)) = box30328_20_gram340_run0 := by decide +kernel

private theorem box30328_20_gram340_run : box30328_20_gram334_right.bind (run row30328Orientation.signs 18 0xa0b5b052b2a072b5a0b571a5b052a1b0b2a08230a0b5b0a580738753b052b2a053702150) = box30328_20_gram340_run0 :=
  box30328_20_gram340_run0_eq

private def box30328_20_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram340_run0 0 0 0 7 (104582511931712) false).map Grid.toRows)
private def box30328_20_gram340_left : Option (Grid 12) := box30328_20_gram340_leftRows.map Grid.ofRows
private theorem box30328_20_gram340_left_eq : splitChild? row30328Orientation.signs box30328_20_gram340_run0 0 0 0 7 (104582511931712) false = box30328_20_gram340_left := by decide +kernel

private def box30328_20_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram340_run0 0 0 0 7 (104582511931712) true).map Grid.toRows)
private def box30328_20_gram340_right : Option (Grid 12) := box30328_20_gram340_rightRows.map Grid.ofRows
private theorem box30328_20_gram340_right_eq : splitChild? row30328Orientation.signs box30328_20_gram340_run0 0 0 0 7 (104582511931712) true = box30328_20_gram340_right := by decide +kernel

private def box30328_20_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram340_left.bind (run row30328Orientation.signs 32 0x82b686738073805287b082a0873063b882b686738073805287b082a063b882b686738073805287b082a063b882b686738073805287b082a063b882b686738073805287b063b882b68673805263b882b6867363b8867363b8867363b8867382a063b8a87586706370b310a8b78073a8538753317260725370327072507150))).map Grid.toRows)
private def box30328_20_gram341_run0 : Option (Grid 12) := box30328_20_gram341_run0Rows.map Grid.ofRows
private theorem box30328_20_gram341_run0_eq : (box30328_20_gram340_left.bind (run row30328Orientation.signs 32 0x82b686738073805287b082a0873063b882b686738073805287b082a063b882b686738073805287b082a063b882b686738073805287b082a063b882b686738073805287b063b882b68673805263b882b6867363b8867363b8867363b8867382a063b8a87586706370b310a8b78073a8538753317260725370327072507150)) = box30328_20_gram341_run0 := by decide +kernel

private def box30328_20_gram341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram341_run0.bind (run row30328Orientation.signs 31 0x82b686738073805287b082a0873063b882b686738073805287b082a063b882b686738073805287b082a063b882b686738073805287b082a063b882b68673))).map Grid.toRows)
private def box30328_20_gram341_run32 : Option (Grid 12) := box30328_20_gram341_run32Rows.map Grid.ofRows
private theorem box30328_20_gram341_run32_eq : (box30328_20_gram341_run0.bind (run row30328Orientation.signs 31 0x82b686738073805287b082a0873063b882b686738073805287b082a063b882b686738073805287b082a063b882b686738073805287b082a063b882b68673)) = box30328_20_gram341_run32 := by decide +kernel

private theorem box30328_20_gram341_run : box30328_20_gram340_left.bind (run row30328Orientation.signs 63 0x82b686738073805287b082a0873063b882b686738073805287b082a063b882b686738073805287b082a063b882b686738073805287b082a063b882b686738073805287b063b882b68673805263b882b6867363b8867363b8867363b8867382a063b8a87586706370b310a8b78073a8538753317260725370327072507150) = box30328_20_gram341_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0x82b686738073805287b082a0873063b882b686738073805287b082a063b882b686738073805287b082a063b882b686738073805287b082a063b882b686738073805287b063b882b68673805263b882b6867363b8867363b8867363b8867382a063b8a87586706370b310a8b78073a8538753317260725370327072507150 box30328_20_gram341_run0_eq (box30328_20_gram341_run32_eq)

private def box30328_20_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram341_run32 0 0 5 7 (-154827151883199) false).map Grid.toRows)
private def box30328_20_gram341_left : Option (Grid 12) := box30328_20_gram341_leftRows.map Grid.ofRows
private theorem box30328_20_gram341_left_eq : splitChild? row30328Orientation.signs box30328_20_gram341_run32 0 0 5 7 (-154827151883199) false = box30328_20_gram341_left := by decide +kernel

private def box30328_20_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram341_run32 0 0 5 7 (-154827151883199) true).map Grid.toRows)
private def box30328_20_gram341_right : Option (Grid 12) := box30328_20_gram341_rightRows.map Grid.ofRows
private theorem box30328_20_gram341_right_eq : splitChild? row30328Orientation.signs box30328_20_gram341_run32 0 0 5 7 (-154827151883199) true = box30328_20_gram341_right := by decide +kernel

private def box30328_20_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram341_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_20_gram342_run0 : Option (Grid 12) := box30328_20_gram342_run0Rows.map Grid.ofRows
private theorem box30328_20_gram342_run0_eq : (box30328_20_gram341_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_20_gram342_run0 := by decide +kernel

private theorem box30328_20_gram342_run : box30328_20_gram341_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_20_gram342_run0 :=
  box30328_20_gram342_run0_eq

def box30328_20_gram342 : Tree 12 := .close 1 0x7150
private theorem box30328_20_gram342_checked : box30328_20_gram342.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram341_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram342_run (by decide +kernel)

private def box30328_20_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram341_right.bind (run row30328Orientation.signs 32 0x8076768586758765807360736052653287b0873065205310321063b86587b0a58073b3a2a3728052a05187b0a1b0b2a08670327031708730b3a782b6a2b572b5a0b571a5b0a5ba7580738253805287b082a0867053708730))).map Grid.toRows)
private def box30328_20_gram343_run0 : Option (Grid 12) := box30328_20_gram343_run0Rows.map Grid.ofRows
private theorem box30328_20_gram343_run0_eq : (box30328_20_gram341_right.bind (run row30328Orientation.signs 32 0x8076768586758765807360736052653287b0873065205310321063b86587b0a58073b3a2a3728052a05187b0a1b0b2a08670327031708730b3a782b6a2b572b5a0b571a5b0a5ba7580738253805287b082a0867053708730)) = box30328_20_gram343_run0 := by decide +kernel

private def box30328_20_gram343_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram343_run0.bind (run row30328Orientation.signs 12 0x8076768586758765807360736052653287b0873065205310))).map Grid.toRows)
private def box30328_20_gram343_run32 : Option (Grid 12) := box30328_20_gram343_run32Rows.map Grid.ofRows
private theorem box30328_20_gram343_run32_eq : (box30328_20_gram343_run0.bind (run row30328Orientation.signs 12 0x8076768586758765807360736052653287b0873065205310)) = box30328_20_gram343_run32 := by decide +kernel

private theorem box30328_20_gram343_run : box30328_20_gram341_right.bind (run row30328Orientation.signs 44 0x8076768586758765807360736052653287b0873065205310321063b86587b0a58073b3a2a3728052a05187b0a1b0b2a08670327031708730b3a782b6a2b572b5a0b571a5b0a5ba7580738253805287b082a0867053708730) = box30328_20_gram343_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x8076768586758765807360736052653287b0873065205310321063b86587b0a58073b3a2a3728052a05187b0a1b0b2a08670327031708730b3a782b6a2b572b5a0b571a5b0a5ba7580738253805287b082a0867053708730 box30328_20_gram343_run0_eq (box30328_20_gram343_run32_eq)

def box30328_20_gram343 : Tree 12 := .close 44 0x8076768586758765807360736052653287b0873065205310321063b86587b0a58073b3a2a3728052a05187b0a1b0b2a08670327031708730b3a782b6a2b572b5a0b571a5b0a5ba7580738253805287b082a0867053708730
private theorem box30328_20_gram343_checked : box30328_20_gram343.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram341_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram343_run (by decide +kernel)

def box30328_20_gram341 : Tree 12 := .split 63 0x82b686738073805287b082a0873063b882b686738073805287b082a063b882b686738073805287b082a063b882b686738073805287b082a063b882b686738073805287b063b882b68673805263b882b6867363b8867363b8867363b8867382a063b8a87586706370b310a8b78073a8538753317260725370327072507150 5 7 (-154827151883199) box30328_20_gram342 box30328_20_gram343
private theorem box30328_20_gram341_checked : box30328_20_gram341.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram340_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram341_run box30328_20_gram341_left_eq box30328_20_gram341_right_eq box30328_20_gram342_checked box30328_20_gram343_checked

private def box30328_20_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram340_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_20_gram344_run0 : Option (Grid 12) := box30328_20_gram344_run0Rows.map Grid.ofRows
private theorem box30328_20_gram344_run0_eq : (box30328_20_gram340_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_20_gram344_run0 := by decide +kernel

private theorem box30328_20_gram344_run : box30328_20_gram340_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_20_gram344_run0 :=
  box30328_20_gram344_run0_eq

def box30328_20_gram344 : Tree 12 := .close 1 0x7150
private theorem box30328_20_gram344_checked : box30328_20_gram344.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram340_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram344_run (by decide +kernel)

def box30328_20_gram340 : Tree 12 := .split 18 0xa0b5b052b2a072b5a0b571a5b052a1b0b2a08230a0b5b0a580738753b052b2a053702150 0 7 (104582511931712) box30328_20_gram341 box30328_20_gram344
private theorem box30328_20_gram340_checked : box30328_20_gram340.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram334_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram340_run box30328_20_gram340_left_eq box30328_20_gram340_right_eq box30328_20_gram341_checked box30328_20_gram344_checked

def box30328_20_gram334 : Tree 12 := .split 12 0xb0526372327072b5a0b5b2a072a0b0a7a0b5b0a5ba75b075 0 5 (173305477418108) box30328_20_gram335 box30328_20_gram340
private theorem box30328_20_gram334_checked : box30328_20_gram334.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram333_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram334_run box30328_20_gram334_left_eq box30328_20_gram334_right_eq box30328_20_gram335_checked box30328_20_gram340_checked

private def box30328_20_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram333_right.bind (run row30328Orientation.signs 3 0x65a7b3a7ba75))).map Grid.toRows)
private def box30328_20_gram345_run0 : Option (Grid 12) := box30328_20_gram345_run0Rows.map Grid.ofRows
private theorem box30328_20_gram345_run0_eq : (box30328_20_gram333_right.bind (run row30328Orientation.signs 3 0x65a7b3a7ba75)) = box30328_20_gram345_run0 := by decide +kernel

private theorem box30328_20_gram345_run : box30328_20_gram333_right.bind (run row30328Orientation.signs 3 0x65a7b3a7ba75) = box30328_20_gram345_run0 :=
  box30328_20_gram345_run0_eq

private def box30328_20_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram345_run0 0 0 0 5 (173305477418108) false).map Grid.toRows)
private def box30328_20_gram345_left : Option (Grid 12) := box30328_20_gram345_leftRows.map Grid.ofRows
private theorem box30328_20_gram345_left_eq : splitChild? row30328Orientation.signs box30328_20_gram345_run0 0 0 0 5 (173305477418108) false = box30328_20_gram345_left := by decide +kernel

private def box30328_20_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram345_run0 0 0 0 5 (173305477418108) true).map Grid.toRows)
private def box30328_20_gram345_right : Option (Grid 12) := box30328_20_gram345_rightRows.map Grid.ofRows
private theorem box30328_20_gram345_right_eq : splitChild? row30328Orientation.signs box30328_20_gram345_run0 0 0 0 5 (173305477418108) true = box30328_20_gram345_right := by decide +kernel

private def box30328_20_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram345_left.bind (run row30328Orientation.signs 25 0x72b5a0b5b052b2a0a0b571a5b0a5b052a1b0b2a0a0b5b0a5b052b2a0b052b2a0a0b5b0a5b052b2a0a0b5b0a5b052b2512150))).map Grid.toRows)
private def box30328_20_gram346_run0 : Option (Grid 12) := box30328_20_gram346_run0Rows.map Grid.ofRows
private theorem box30328_20_gram346_run0_eq : (box30328_20_gram345_left.bind (run row30328Orientation.signs 25 0x72b5a0b5b052b2a0a0b571a5b0a5b052a1b0b2a0a0b5b0a5b052b2a0b052b2a0a0b5b0a5b052b2a0a0b5b0a5b052b2512150)) = box30328_20_gram346_run0 := by decide +kernel

private theorem box30328_20_gram346_run : box30328_20_gram345_left.bind (run row30328Orientation.signs 25 0x72b5a0b5b052b2a0a0b571a5b0a5b052a1b0b2a0a0b5b0a5b052b2a0b052b2a0a0b5b0a5b052b2a0a0b5b0a5b052b2512150) = box30328_20_gram346_run0 :=
  box30328_20_gram346_run0_eq

private def box30328_20_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram346_run0 0 0 0 7 (104582511931712) false).map Grid.toRows)
private def box30328_20_gram346_left : Option (Grid 12) := box30328_20_gram346_leftRows.map Grid.ofRows
private theorem box30328_20_gram346_left_eq : splitChild? row30328Orientation.signs box30328_20_gram346_run0 0 0 0 7 (104582511931712) false = box30328_20_gram346_left := by decide +kernel

private def box30328_20_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram346_run0 0 0 0 7 (104582511931712) true).map Grid.toRows)
private def box30328_20_gram346_right : Option (Grid 12) := box30328_20_gram346_rightRows.map Grid.ofRows
private theorem box30328_20_gram346_right_eq : splitChild? row30328Orientation.signs box30328_20_gram346_run0 0 0 0 7 (104582511931712) true = box30328_20_gram346_right := by decide +kernel

private def box30328_20_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram346_left.bind (run row30328Orientation.signs 32 0x76535382653282a0a83063b882b680b6a2b5b2758073a85386536572a07272a06370b3105310321063b8b1a58675876563a2a6726572a372a172a0726072b052a05131707120b3107210a2b572b5b1a571a5b275a175a1723172b052b271b07132707120721072b571a5a172b2717120721072b571a5a172b27172a0712072b5a0b571a5a172b05272a07120b2a772b5a0b571a56372a172b052b2a072a032707120))).map Grid.toRows)
private def box30328_20_gram347_run0 : Option (Grid 12) := box30328_20_gram347_run0Rows.map Grid.ofRows
private theorem box30328_20_gram347_run0_eq : (box30328_20_gram346_left.bind (run row30328Orientation.signs 32 0x76535382653282a0a83063b882b680b6a2b5b2758073a85386536572a07272a06370b3105310321063b8b1a58675876563a2a6726572a372a172a0726072b052a05131707120b3107210a2b572b5b1a571a5b275a175a1723172b052b271b07132707120721072b571a5a172b2717120721072b571a5a172b27172a0712072b5a0b571a5a172b05272a07120b2a772b5a0b571a56372a172b052b2a072a032707120)) = box30328_20_gram347_run0 := by decide +kernel

private def box30328_20_gram347_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram347_run0.bind (run row30328Orientation.signs 32 0x76535382653282a0a83063b882b680b6a2b5b2758073a85386536572a07272a06370b3105310321063b8b1a58675876563a2a6726572a372a172a0726072b052a05131707120b3107210a2b572b5b1a571a5b275a175a1723172b052b271b0713270))).map Grid.toRows)
private def box30328_20_gram347_run32 : Option (Grid 12) := box30328_20_gram347_run32Rows.map Grid.ofRows
private theorem box30328_20_gram347_run32_eq : (box30328_20_gram347_run0.bind (run row30328Orientation.signs 32 0x76535382653282a0a83063b882b680b6a2b5b2758073a85386536572a07272a06370b3105310321063b8b1a58675876563a2a6726572a372a172a0726072b052a05131707120b3107210a2b572b5b1a571a5b275a175a1723172b052b271b0713270)) = box30328_20_gram347_run32 := by decide +kernel

private def box30328_20_gram347_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram347_run32.bind (run row30328Orientation.signs 17 0x76535382653282a0a83063b882b680b6a2b5b2758073a85386536572a07272a06370))).map Grid.toRows)
private def box30328_20_gram347_run64 : Option (Grid 12) := box30328_20_gram347_run64Rows.map Grid.ofRows
private theorem box30328_20_gram347_run64_eq : (box30328_20_gram347_run32.bind (run row30328Orientation.signs 17 0x76535382653282a0a83063b882b680b6a2b5b2758073a85386536572a07272a06370)) = box30328_20_gram347_run64 := by decide +kernel

private theorem box30328_20_gram347_run : box30328_20_gram346_left.bind (run row30328Orientation.signs 81 0x76535382653282a0a83063b882b680b6a2b5b2758073a85386536572a07272a06370b3105310321063b8b1a58675876563a2a6726572a372a172a0726072b052a05131707120b3107210a2b572b5b1a571a5b275a175a1723172b052b271b07132707120721072b571a5a172b2717120721072b571a5a172b27172a0712072b5a0b571a5a172b05272a07120b2a772b5a0b571a56372a172b052b2a072a032707120) = box30328_20_gram347_run64 :=
  run_from_eq row30328Orientation.signs 32 49 0x76535382653282a0a83063b882b680b6a2b5b2758073a85386536572a07272a06370b3105310321063b8b1a58675876563a2a6726572a372a172a0726072b052a05131707120b3107210a2b572b5b1a571a5b275a175a1723172b052b271b07132707120721072b571a5a172b2717120721072b571a5a172b27172a0712072b5a0b571a5a172b05272a07120b2a772b5a0b571a56372a172b052b2a072a032707120 box30328_20_gram347_run0_eq (run_from_eq row30328Orientation.signs 32 17 0x76535382653282a0a83063b882b680b6a2b5b2758073a85386536572a07272a06370b3105310321063b8b1a58675876563a2a6726572a372a172a0726072b052a05131707120b3107210a2b572b5b1a571a5b275a175a1723172b052b271b0713270 box30328_20_gram347_run32_eq (box30328_20_gram347_run64_eq))

def box30328_20_gram347 : Tree 12 := .close 81 0x76535382653282a0a83063b882b680b6a2b5b2758073a85386536572a07272a06370b3105310321063b8b1a58675876563a2a6726572a372a172a0726072b052a05131707120b3107210a2b572b5b1a571a5b275a175a1723172b052b271b07132707120721072b571a5a172b2717120721072b571a5a172b27172a0712072b5a0b571a5a172b05272a07120b2a772b5a0b571a56372a172b052b2a072a032707120
private theorem box30328_20_gram347_checked : box30328_20_gram347.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram346_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram347_run (by decide +kernel)

private def box30328_20_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram346_right.bind (run row30328Orientation.signs 32 0x76535382653263b882b686538253653263708250b31063b8b1a5a17586738273807387537130b3105310321063b8b1a5b0a586756572a1726072b05272a0637031707130b310a2b572b5a0b5b1a571a5b27563a2a672a372a17231726072b052b2717130a2b572b571a53172a1b0b2a072a032707120a2b572b5a0b571a5b052a1b0b2a072a0a0b5b052b2a0b0a5a073637272a03270))).map Grid.toRows)
private def box30328_20_gram348_run0 : Option (Grid 12) := box30328_20_gram348_run0Rows.map Grid.ofRows
private theorem box30328_20_gram348_run0_eq : (box30328_20_gram346_right.bind (run row30328Orientation.signs 32 0x76535382653263b882b686538253653263708250b31063b8b1a5a17586738273807387537130b3105310321063b8b1a5b0a586756572a1726072b05272a0637031707130b310a2b572b5a0b5b1a571a5b27563a2a672a372a17231726072b052b2717130a2b572b571a53172a1b0b2a072a032707120a2b572b5a0b571a5b052a1b0b2a072a0a0b5b052b2a0b0a5a073637272a03270)) = box30328_20_gram348_run0 := by decide +kernel

private def box30328_20_gram348_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram348_run0.bind (run row30328Orientation.signs 32 0x76535382653263b882b686538253653263708250b31063b8b1a5a17586738273807387537130b3105310321063b8b1a5b0a586756572a1726072b05272a0637031707130b310a2b572b5a0b5b1a571a5b27563a2a672))).map Grid.toRows)
private def box30328_20_gram348_run32 : Option (Grid 12) := box30328_20_gram348_run32Rows.map Grid.ofRows
private theorem box30328_20_gram348_run32_eq : (box30328_20_gram348_run0.bind (run row30328Orientation.signs 32 0x76535382653263b882b686538253653263708250b31063b8b1a5a17586738273807387537130b3105310321063b8b1a5b0a586756572a1726072b05272a0637031707130b310a2b572b5a0b5b1a571a5b27563a2a672)) = box30328_20_gram348_run32 := by decide +kernel

private def box30328_20_gram348_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram348_run32.bind (run row30328Orientation.signs 11 0x76535382653263b882b686538253653263708250b310))).map Grid.toRows)
private def box30328_20_gram348_run64 : Option (Grid 12) := box30328_20_gram348_run64Rows.map Grid.ofRows
private theorem box30328_20_gram348_run64_eq : (box30328_20_gram348_run32.bind (run row30328Orientation.signs 11 0x76535382653263b882b686538253653263708250b310)) = box30328_20_gram348_run64 := by decide +kernel

private theorem box30328_20_gram348_run : box30328_20_gram346_right.bind (run row30328Orientation.signs 75 0x76535382653263b882b686538253653263708250b31063b8b1a5a17586738273807387537130b3105310321063b8b1a5b0a586756572a1726072b05272a0637031707130b310a2b572b5a0b5b1a571a5b27563a2a672a372a17231726072b052b2717130a2b572b571a53172a1b0b2a072a032707120a2b572b5a0b571a5b052a1b0b2a072a0a0b5b052b2a0b0a5a073637272a03270) = box30328_20_gram348_run64 :=
  run_from_eq row30328Orientation.signs 32 43 0x76535382653263b882b686538253653263708250b31063b8b1a5a17586738273807387537130b3105310321063b8b1a5b0a586756572a1726072b05272a0637031707130b310a2b572b5a0b5b1a571a5b27563a2a672a372a17231726072b052b2717130a2b572b571a53172a1b0b2a072a032707120a2b572b5a0b571a5b052a1b0b2a072a0a0b5b052b2a0b0a5a073637272a03270 box30328_20_gram348_run0_eq (run_from_eq row30328Orientation.signs 32 11 0x76535382653263b882b686538253653263708250b31063b8b1a5a17586738273807387537130b3105310321063b8b1a5b0a586756572a1726072b05272a0637031707130b310a2b572b5a0b5b1a571a5b27563a2a672 box30328_20_gram348_run32_eq (box30328_20_gram348_run64_eq))

def box30328_20_gram348 : Tree 12 := .close 75 0x76535382653263b882b686538253653263708250b31063b8b1a5a17586738273807387537130b3105310321063b8b1a5b0a586756572a1726072b05272a0637031707130b310a2b572b5a0b5b1a571a5b27563a2a672a372a17231726072b052b2717130a2b572b571a53172a1b0b2a072a032707120a2b572b5a0b571a5b052a1b0b2a072a0a0b5b052b2a0b0a5a073637272a03270
private theorem box30328_20_gram348_checked : box30328_20_gram348.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram346_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram348_run (by decide +kernel)

def box30328_20_gram346 : Tree 12 := .split 25 0x72b5a0b5b052b2a0a0b571a5b0a5b052a1b0b2a0a0b5b0a5b052b2a0b052b2a0a0b5b0a5b052b2a0a0b5b0a5b052b2512150 0 7 (104582511931712) box30328_20_gram347 box30328_20_gram348
private theorem box30328_20_gram346_checked : box30328_20_gram346.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram345_left = true :=
  Tree.checkToFrom_split_eq box30328_20_gram346_run box30328_20_gram346_left_eq box30328_20_gram346_right_eq box30328_20_gram347_checked box30328_20_gram348_checked

private def box30328_20_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram345_right.bind (run row30328Orientation.signs 32 0xa2b572b5a0b571a5b0a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5b1a5b052a1b0b2a0a2b5a0b5b1a5b0a5a1b0b2a0a2b5a0b5b052b2a0a2b5a0b5b0a56372b052b2a03270a0b5b0a5b052b2a072a072b5a0b5b0a5b052b2512150))).map Grid.toRows)
private def box30328_20_gram349_run0 : Option (Grid 12) := box30328_20_gram349_run0Rows.map Grid.ofRows
private theorem box30328_20_gram349_run0_eq : (box30328_20_gram345_right.bind (run row30328Orientation.signs 32 0xa2b572b5a0b571a5b0a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5b1a5b052a1b0b2a0a2b5a0b5b1a5b0a5a1b0b2a0a2b5a0b5b052b2a0a2b5a0b5b0a56372b052b2a03270a0b5b0a5b052b2a072a072b5a0b5b0a5b052b2512150)) = box30328_20_gram349_run0 := by decide +kernel

private def box30328_20_gram349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram349_run0.bind (run row30328Orientation.signs 31 0xa2b572b5a0b571a5b0a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5))).map Grid.toRows)
private def box30328_20_gram349_run32 : Option (Grid 12) := box30328_20_gram349_run32Rows.map Grid.ofRows
private theorem box30328_20_gram349_run32_eq : (box30328_20_gram349_run0.bind (run row30328Orientation.signs 31 0xa2b572b5a0b571a5b0a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5)) = box30328_20_gram349_run32 := by decide +kernel

private theorem box30328_20_gram349_run : box30328_20_gram345_right.bind (run row30328Orientation.signs 63 0xa2b572b5a0b571a5b0a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5b1a5b052a1b0b2a0a2b5a0b5b1a5b0a5a1b0b2a0a2b5a0b5b052b2a0a2b5a0b5b0a56372b052b2a03270a0b5b0a5b052b2a072a072b5a0b5b0a5b052b2512150) = box30328_20_gram349_run32 :=
  run_from_eq row30328Orientation.signs 32 31 0xa2b572b5a0b571a5b0a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5b1a5b052a1b0b2a0a2b5a0b5b1a5b0a5a1b0b2a0a2b5a0b5b052b2a0a2b5a0b5b0a56372b052b2a03270a0b5b0a5b052b2a072a072b5a0b5b0a5b052b2512150 box30328_20_gram349_run0_eq (box30328_20_gram349_run32_eq)

private def box30328_20_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram349_run32 0 0 0 7 (104582511931712) false).map Grid.toRows)
private def box30328_20_gram349_left : Option (Grid 12) := box30328_20_gram349_leftRows.map Grid.ofRows
private theorem box30328_20_gram349_left_eq : splitChild? row30328Orientation.signs box30328_20_gram349_run32 0 0 0 7 (104582511931712) false = box30328_20_gram349_left := by decide +kernel

private def box30328_20_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_20_gram349_run32 0 0 0 7 (104582511931712) true).map Grid.toRows)
private def box30328_20_gram349_right : Option (Grid 12) := box30328_20_gram349_rightRows.map Grid.ofRows
private theorem box30328_20_gram349_right_eq : splitChild? row30328Orientation.signs box30328_20_gram349_run32 0 0 0 7 (104582511931712) true = box30328_20_gram349_right := by decide +kernel

private def box30328_20_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram349_left.bind (run row30328Orientation.signs 32 0x76535382652063b882b66073865382536072653272a06370b31063b8a2b5b1a5a175867382738753a0726072b052b271b07172a063707130b3105310321063b8a2b5b1a58675a175a0726072b052b271b07172a0317071306520b310a2b572b5b1a571a5a17563a2a672a372a1723172a0726072b052b271b07172a032707130a2b572b5b1a571a5a1723172a072b2a072a0327071207210))).map Grid.toRows)
private def box30328_20_gram350_run0 : Option (Grid 12) := box30328_20_gram350_run0Rows.map Grid.ofRows
private theorem box30328_20_gram350_run0_eq : (box30328_20_gram349_left.bind (run row30328Orientation.signs 32 0x76535382652063b882b66073865382536072653272a06370b31063b8a2b5b1a5a175867382738753a0726072b052b271b07172a063707130b3105310321063b8a2b5b1a58675a175a0726072b052b271b07172a0317071306520b310a2b572b5b1a571a5a17563a2a672a372a1723172a0726072b052b271b07172a032707130a2b572b5b1a571a5a1723172a072b2a072a0327071207210)) = box30328_20_gram350_run0 := by decide +kernel

private def box30328_20_gram350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram350_run0.bind (run row30328Orientation.signs 32 0x76535382652063b882b66073865382536072653272a06370b31063b8a2b5b1a5a175867382738753a0726072b052b271b07172a063707130b3105310321063b8a2b5b1a58675a175a0726072b052b271b07172a031707130))).map Grid.toRows)
private def box30328_20_gram350_run32 : Option (Grid 12) := box30328_20_gram350_run32Rows.map Grid.ofRows
private theorem box30328_20_gram350_run32_eq : (box30328_20_gram350_run0.bind (run row30328Orientation.signs 32 0x76535382652063b882b66073865382536072653272a06370b31063b8a2b5b1a5a175867382738753a0726072b052b271b07172a063707130b3105310321063b8a2b5b1a58675a175a0726072b052b271b07172a031707130)) = box30328_20_gram350_run32 := by decide +kernel

private def box30328_20_gram350_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram350_run32.bind (run row30328Orientation.signs 12 0x76535382652063b882b66073865382536072653272a06370))).map Grid.toRows)
private def box30328_20_gram350_run64 : Option (Grid 12) := box30328_20_gram350_run64Rows.map Grid.ofRows
private theorem box30328_20_gram350_run64_eq : (box30328_20_gram350_run32.bind (run row30328Orientation.signs 12 0x76535382652063b882b66073865382536072653272a06370)) = box30328_20_gram350_run64 := by decide +kernel

private theorem box30328_20_gram350_run : box30328_20_gram349_left.bind (run row30328Orientation.signs 76 0x76535382652063b882b66073865382536072653272a06370b31063b8a2b5b1a5a175867382738753a0726072b052b271b07172a063707130b3105310321063b8a2b5b1a58675a175a0726072b052b271b07172a0317071306520b310a2b572b5b1a571a5a17563a2a672a372a1723172a0726072b052b271b07172a032707130a2b572b5b1a571a5a1723172a072b2a072a0327071207210) = box30328_20_gram350_run64 :=
  run_from_eq row30328Orientation.signs 32 44 0x76535382652063b882b66073865382536072653272a06370b31063b8a2b5b1a5a175867382738753a0726072b052b271b07172a063707130b3105310321063b8a2b5b1a58675a175a0726072b052b271b07172a0317071306520b310a2b572b5b1a571a5a17563a2a672a372a1723172a0726072b052b271b07172a032707130a2b572b5b1a571a5a1723172a072b2a072a0327071207210 box30328_20_gram350_run0_eq (run_from_eq row30328Orientation.signs 32 12 0x76535382652063b882b66073865382536072653272a06370b31063b8a2b5b1a5a175867382738753a0726072b052b271b07172a063707130b3105310321063b8a2b5b1a58675a175a0726072b052b271b07172a031707130 box30328_20_gram350_run32_eq (box30328_20_gram350_run64_eq))

def box30328_20_gram350 : Tree 12 := .close 76 0x76535382652063b882b66073865382536072653272a06370b31063b8a2b5b1a5a175867382738753a0726072b052b271b07172a063707130b3105310321063b8a2b5b1a58675a175a0726072b052b271b07172a0317071306520b310a2b572b5b1a571a5a17563a2a672a372a1723172a0726072b052b271b07172a032707130a2b572b5b1a571a5a1723172a072b2a072a0327071207210
private theorem box30328_20_gram350_checked : box30328_20_gram350.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram349_left = true :=
  Tree.checkToFrom_close_eq box30328_20_gram350_run (by decide +kernel)

private def box30328_20_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram349_right.bind (run row30328Orientation.signs 32 0x807387628052853282b686538253653232a06370531063b8a2b5a0b56572a372b052b2a082a072a032a086703170b310a8b7a2b572b5a0b5b1a571a5b275807363a2a672a37231726072b05287b0a1b0b2a072a032a0a370823071303120a0b5b0a5a073807387b03270))).map Grid.toRows)
private def box30328_20_gram351_run0 : Option (Grid 12) := box30328_20_gram351_run0Rows.map Grid.ofRows
private theorem box30328_20_gram351_run0_eq : (box30328_20_gram349_right.bind (run row30328Orientation.signs 32 0x807387628052853282b686538253653232a06370531063b8a2b5a0b56572a372b052b2a082a072a032a086703170b310a8b7a2b572b5a0b5b1a571a5b275807363a2a672a37231726072b05287b0a1b0b2a072a032a0a370823071303120a0b5b0a5a073807387b03270)) = box30328_20_gram351_run0 := by decide +kernel

private def box30328_20_gram351_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_20_gram351_run0.bind (run row30328Orientation.signs 21 0x807387628052853282b686538253653232a06370531063b8a2b5a0b56572a372b052b2a082a072a032a0))).map Grid.toRows)
private def box30328_20_gram351_run32 : Option (Grid 12) := box30328_20_gram351_run32Rows.map Grid.ofRows
private theorem box30328_20_gram351_run32_eq : (box30328_20_gram351_run0.bind (run row30328Orientation.signs 21 0x807387628052853282b686538253653232a06370531063b8a2b5a0b56572a372b052b2a082a072a032a0)) = box30328_20_gram351_run32 := by decide +kernel

private theorem box30328_20_gram351_run : box30328_20_gram349_right.bind (run row30328Orientation.signs 53 0x807387628052853282b686538253653232a06370531063b8a2b5a0b56572a372b052b2a082a072a032a086703170b310a8b7a2b572b5a0b5b1a571a5b275807363a2a672a37231726072b05287b0a1b0b2a072a032a0a370823071303120a0b5b0a5a073807387b03270) = box30328_20_gram351_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x807387628052853282b686538253653232a06370531063b8a2b5a0b56572a372b052b2a082a072a032a086703170b310a8b7a2b572b5a0b5b1a571a5b275807363a2a672a37231726072b05287b0a1b0b2a072a032a0a370823071303120a0b5b0a5a073807387b03270 box30328_20_gram351_run0_eq (box30328_20_gram351_run32_eq)

def box30328_20_gram351 : Tree 12 := .close 53 0x807387628052853282b686538253653232a06370531063b8a2b5a0b56572a372b052b2a082a072a032a086703170b310a8b7a2b572b5a0b5b1a571a5b275807363a2a672a37231726072b05287b0a1b0b2a072a032a0a370823071303120a0b5b0a5a073807387b03270
private theorem box30328_20_gram351_checked : box30328_20_gram351.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram349_right = true :=
  Tree.checkToFrom_close_eq box30328_20_gram351_run (by decide +kernel)

def box30328_20_gram349 : Tree 12 := .split 63 0xa2b572b5a0b571a5b0a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5b1a5b0a5b052a1b0b2a0a2b5a0b5b1a5b052a1b0b2a0a2b5a0b5b1a5b0a5a1b0b2a0a2b5a0b5b052b2a0a2b5a0b5b0a56372b052b2a03270a0b5b0a5b052b2a072a072b5a0b5b0a5b052b2512150 0 7 (104582511931712) box30328_20_gram350 box30328_20_gram351
private theorem box30328_20_gram349_checked : box30328_20_gram349.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram345_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram349_run box30328_20_gram349_left_eq box30328_20_gram349_right_eq box30328_20_gram350_checked box30328_20_gram351_checked

def box30328_20_gram345 : Tree 12 := .split 3 0x65a7b3a7ba75 0 5 (173305477418108) box30328_20_gram346 box30328_20_gram349
private theorem box30328_20_gram345_checked : box30328_20_gram345.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram333_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram345_run box30328_20_gram345_left_eq box30328_20_gram345_right_eq box30328_20_gram346_checked box30328_20_gram349_checked

def box30328_20_gram333 : Tree 12 := .split 1 0xa073 5 7 (-144259190227577) box30328_20_gram334 box30328_20_gram345
theorem box30328_20_gram333_checked : box30328_20_gram333.checkToFrom row30328Orientation.signs (fun _ => false) box30328_20_gram323_right = true :=
  Tree.checkToFrom_split_eq box30328_20_gram333_run box30328_20_gram333_left_eq box30328_20_gram333_right_eq box30328_20_gram334_checked box30328_20_gram345_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
