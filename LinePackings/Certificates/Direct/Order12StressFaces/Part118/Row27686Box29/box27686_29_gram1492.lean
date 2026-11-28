module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram1492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1491_left.bind (run row27686Orientation.signs 7 0x3210213032102130321021303271))).map Grid.toRows)
private def box27686_29_gram1492_run0 : Option (Grid 12) := box27686_29_gram1492_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1492_run0_eq : (box27686_29_gram1491_left.bind (run row27686Orientation.signs 7 0x3210213032102130321021303271)) = box27686_29_gram1492_run0 := by decide +kernel

private theorem box27686_29_gram1492_run : box27686_29_gram1491_left.bind (run row27686Orientation.signs 7 0x3210213032102130321021303271) = box27686_29_gram1492_run0 :=
  box27686_29_gram1492_run0_eq

private def box27686_29_gram1492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1492_run0 0 0 3 7 (91862013179071) false).map Grid.toRows)
private def box27686_29_gram1492_left : Option (Grid 12) := box27686_29_gram1492_leftRows.map Grid.ofRows
private theorem box27686_29_gram1492_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1492_run0 0 0 3 7 (91862013179071) false = box27686_29_gram1492_left := by decide +kernel

private def box27686_29_gram1492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1492_run0 0 0 3 7 (91862013179071) true).map Grid.toRows)
private def box27686_29_gram1492_right : Option (Grid 12) := box27686_29_gram1492_rightRows.map Grid.ofRows
private theorem box27686_29_gram1492_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1492_run0 0 0 3 7 (91862013179071) true = box27686_29_gram1492_right := by decide +kernel

private theorem box27686_29_gram1493_run : box27686_29_gram1492_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1492_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1492_left

private def box27686_29_gram1493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1492_left 0 0 1 10 (51827411798673) false).map Grid.toRows)
private def box27686_29_gram1493_left : Option (Grid 12) := box27686_29_gram1493_leftRows.map Grid.ofRows
private theorem box27686_29_gram1493_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1492_left 0 0 1 10 (51827411798673) false = box27686_29_gram1493_left := by decide +kernel

private def box27686_29_gram1493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1492_left 0 0 1 10 (51827411798673) true).map Grid.toRows)
private def box27686_29_gram1493_right : Option (Grid 12) := box27686_29_gram1493_rightRows.map Grid.ofRows
private theorem box27686_29_gram1493_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1492_left 0 0 1 10 (51827411798673) true = box27686_29_gram1493_right := by decide +kernel

private theorem box27686_29_gram1494_run : box27686_29_gram1493_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1493_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1493_left

private def box27686_29_gram1494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1493_left 0 0 1 7 (-95511602917857) false).map Grid.toRows)
private def box27686_29_gram1494_left : Option (Grid 12) := box27686_29_gram1494_leftRows.map Grid.ofRows
private theorem box27686_29_gram1494_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1493_left 0 0 1 7 (-95511602917857) false = box27686_29_gram1494_left := by decide +kernel

private def box27686_29_gram1494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1493_left 0 0 1 7 (-95511602917857) true).map Grid.toRows)
private def box27686_29_gram1494_right : Option (Grid 12) := box27686_29_gram1494_rightRows.map Grid.ofRows
private theorem box27686_29_gram1494_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1493_left 0 0 1 7 (-95511602917857) true = box27686_29_gram1494_right := by decide +kernel

private def box27686_29_gram1495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1494_left.bind (run row27686Orientation.signs 30 0x817471838173847287a182a1a251849098302130321082a781a78073873282a1a271a251843142302130321082a7827321734371a271327187317031))).map Grid.toRows)
private def box27686_29_gram1495_run0 : Option (Grid 12) := box27686_29_gram1495_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1495_run0_eq : (box27686_29_gram1494_left.bind (run row27686Orientation.signs 30 0x817471838173847287a182a1a251849098302130321082a781a78073873282a1a271a251843142302130321082a7827321734371a271327187317031)) = box27686_29_gram1495_run0 := by decide +kernel

private theorem box27686_29_gram1495_run : box27686_29_gram1494_left.bind (run row27686Orientation.signs 30 0x817471838173847287a182a1a251849098302130321082a781a78073873282a1a271a251843142302130321082a7827321734371a271327187317031) = box27686_29_gram1495_run0 :=
  box27686_29_gram1495_run0_eq

def box27686_29_gram1495 : Tree 12 := .close 30 0x817471838173847287a182a1a251849098302130321082a781a78073873282a1a271a251843142302130321082a7827321734371a271327187317031
private theorem box27686_29_gram1495_checked : box27686_29_gram1495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1494_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1495_run (by decide +kernel)

private def box27686_29_gram1496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1494_right.bind (run row27686Orientation.signs 4 0xa3418431a4714371))).map Grid.toRows)
private def box27686_29_gram1496_run0 : Option (Grid 12) := box27686_29_gram1496_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1496_run0_eq : (box27686_29_gram1494_right.bind (run row27686Orientation.signs 4 0xa3418431a4714371)) = box27686_29_gram1496_run0 := by decide +kernel

private theorem box27686_29_gram1496_run : box27686_29_gram1494_right.bind (run row27686Orientation.signs 4 0xa3418431a4714371) = box27686_29_gram1496_run0 :=
  box27686_29_gram1496_run0_eq

private def box27686_29_gram1496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1496_run0 0 0 3 7 (80115272322727) false).map Grid.toRows)
private def box27686_29_gram1496_left : Option (Grid 12) := box27686_29_gram1496_leftRows.map Grid.ofRows
private theorem box27686_29_gram1496_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1496_run0 0 0 3 7 (80115272322727) false = box27686_29_gram1496_left := by decide +kernel

private def box27686_29_gram1496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1496_run0 0 0 3 7 (80115272322727) true).map Grid.toRows)
private def box27686_29_gram1496_right : Option (Grid 12) := box27686_29_gram1496_rightRows.map Grid.ofRows
private theorem box27686_29_gram1496_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1496_run0 0 0 3 7 (80115272322727) true = box27686_29_gram1496_right := by decide +kernel

private def box27686_29_gram1497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1496_left.bind (run row27686Orientation.signs 10 0x87418490983084a78173807387a187a3a3717031))).map Grid.toRows)
private def box27686_29_gram1497_run0 : Option (Grid 12) := box27686_29_gram1497_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1497_run0_eq : (box27686_29_gram1496_left.bind (run row27686Orientation.signs 10 0x87418490983084a78173807387a187a3a3717031)) = box27686_29_gram1497_run0 := by decide +kernel

private theorem box27686_29_gram1497_run : box27686_29_gram1496_left.bind (run row27686Orientation.signs 10 0x87418490983084a78173807387a187a3a3717031) = box27686_29_gram1497_run0 :=
  box27686_29_gram1497_run0_eq

def box27686_29_gram1497 : Tree 12 := .close 10 0x87418490983084a78173807387a187a3a3717031
private theorem box27686_29_gram1497_checked : box27686_29_gram1497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1496_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1497_run (by decide +kernel)

private def box27686_29_gram1498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1496_right.bind (run row27686Orientation.signs 13 0x8741849098308173807387a1872182a1a2712130827332717031))).map Grid.toRows)
private def box27686_29_gram1498_run0 : Option (Grid 12) := box27686_29_gram1498_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1498_run0_eq : (box27686_29_gram1496_right.bind (run row27686Orientation.signs 13 0x8741849098308173807387a1872182a1a2712130827332717031)) = box27686_29_gram1498_run0 := by decide +kernel

private theorem box27686_29_gram1498_run : box27686_29_gram1496_right.bind (run row27686Orientation.signs 13 0x8741849098308173807387a1872182a1a2712130827332717031) = box27686_29_gram1498_run0 :=
  box27686_29_gram1498_run0_eq

def box27686_29_gram1498 : Tree 12 := .close 13 0x8741849098308173807387a1872182a1a2712130827332717031
private theorem box27686_29_gram1498_checked : box27686_29_gram1498.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1496_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1498_run (by decide +kernel)

def box27686_29_gram1496 : Tree 12 := .split 4 0xa3418431a4714371 3 7 (80115272322727) box27686_29_gram1497 box27686_29_gram1498
private theorem box27686_29_gram1496_checked : box27686_29_gram1496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1494_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1496_run box27686_29_gram1496_left_eq box27686_29_gram1496_right_eq box27686_29_gram1497_checked box27686_29_gram1498_checked

def box27686_29_gram1494 : Tree 12 := .split 0 0x0 1 7 (-95511602917857) box27686_29_gram1495 box27686_29_gram1496
private theorem box27686_29_gram1494_checked : box27686_29_gram1494.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1493_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1494_run box27686_29_gram1494_left_eq box27686_29_gram1494_right_eq box27686_29_gram1495_checked box27686_29_gram1496_checked

private theorem box27686_29_gram1499_run : box27686_29_gram1493_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1493_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1493_right

private def box27686_29_gram1499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1493_right 0 0 1 7 (-95511602917857) false).map Grid.toRows)
private def box27686_29_gram1499_left : Option (Grid 12) := box27686_29_gram1499_leftRows.map Grid.ofRows
private theorem box27686_29_gram1499_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1493_right 0 0 1 7 (-95511602917857) false = box27686_29_gram1499_left := by decide +kernel

private def box27686_29_gram1499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1493_right 0 0 1 7 (-95511602917857) true).map Grid.toRows)
private def box27686_29_gram1499_right : Option (Grid 12) := box27686_29_gram1499_rightRows.map Grid.ofRows
private theorem box27686_29_gram1499_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1493_right 0 0 1 7 (-95511602917857) true = box27686_29_gram1499_right := by decide +kernel

private def box27686_29_gram1500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1499_left.bind (run row27686Orientation.signs 30 0x8174817387a184a0849084a78493a083a073807398328732703282a1a2719231a321213032108273a271213032109230823021309173a47143713271))).map Grid.toRows)
private def box27686_29_gram1500_run0 : Option (Grid 12) := box27686_29_gram1500_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1500_run0_eq : (box27686_29_gram1499_left.bind (run row27686Orientation.signs 30 0x8174817387a184a0849084a78493a083a073807398328732703282a1a2719231a321213032108273a271213032109230823021309173a47143713271)) = box27686_29_gram1500_run0 := by decide +kernel

private theorem box27686_29_gram1500_run : box27686_29_gram1499_left.bind (run row27686Orientation.signs 30 0x8174817387a184a0849084a78493a083a073807398328732703282a1a2719231a321213032108273a271213032109230823021309173a47143713271) = box27686_29_gram1500_run0 :=
  box27686_29_gram1500_run0_eq

def box27686_29_gram1500 : Tree 12 := .close 30 0x8174817387a184a0849084a78493a083a073807398328732703282a1a2719231a321213032108273a271213032109230823021309173a47143713271
private theorem box27686_29_gram1500_checked : box27686_29_gram1500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1499_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1500_run (by decide +kernel)

private def box27686_29_gram1501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1499_right.bind (run row27686Orientation.signs 2 0xa4718471))).map Grid.toRows)
private def box27686_29_gram1501_run0 : Option (Grid 12) := box27686_29_gram1501_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1501_run0_eq : (box27686_29_gram1499_right.bind (run row27686Orientation.signs 2 0xa4718471)) = box27686_29_gram1501_run0 := by decide +kernel

private theorem box27686_29_gram1501_run : box27686_29_gram1499_right.bind (run row27686Orientation.signs 2 0xa4718471) = box27686_29_gram1501_run0 :=
  box27686_29_gram1501_run0_eq

private def box27686_29_gram1501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1501_run0 0 0 3 7 (80115272322727) false).map Grid.toRows)
private def box27686_29_gram1501_left : Option (Grid 12) := box27686_29_gram1501_leftRows.map Grid.ofRows
private theorem box27686_29_gram1501_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1501_run0 0 0 3 7 (80115272322727) false = box27686_29_gram1501_left := by decide +kernel

private def box27686_29_gram1501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1501_run0 0 0 3 7 (80115272322727) true).map Grid.toRows)
private def box27686_29_gram1501_right : Option (Grid 12) := box27686_29_gram1501_rightRows.map Grid.ofRows
private theorem box27686_29_gram1501_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1501_run0 0 0 3 7 (80115272322727) true = box27686_29_gram1501_right := by decide +kernel

private def box27686_29_gram1502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1501_left.bind (run row27686Orientation.signs 9 0x81748490983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_29_gram1502_run0 : Option (Grid 12) := box27686_29_gram1502_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1502_run0_eq : (box27686_29_gram1501_left.bind (run row27686Orientation.signs 9 0x81748490983084a7807387a187a3a3717031)) = box27686_29_gram1502_run0 := by decide +kernel

private theorem box27686_29_gram1502_run : box27686_29_gram1501_left.bind (run row27686Orientation.signs 9 0x81748490983084a7807387a187a3a3717031) = box27686_29_gram1502_run0 :=
  box27686_29_gram1502_run0_eq

def box27686_29_gram1502 : Tree 12 := .close 9 0x81748490983084a7807387a187a3a3717031
private theorem box27686_29_gram1502_checked : box27686_29_gram1502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1501_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1502_run (by decide +kernel)

private def box27686_29_gram1503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1501_right.bind (run row27686Orientation.signs 6 0xa3212130a273a37132717031))).map Grid.toRows)
private def box27686_29_gram1503_run0 : Option (Grid 12) := box27686_29_gram1503_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1503_run0_eq : (box27686_29_gram1501_right.bind (run row27686Orientation.signs 6 0xa3212130a273a37132717031)) = box27686_29_gram1503_run0 := by decide +kernel

private theorem box27686_29_gram1503_run : box27686_29_gram1501_right.bind (run row27686Orientation.signs 6 0xa3212130a273a37132717031) = box27686_29_gram1503_run0 :=
  box27686_29_gram1503_run0_eq

private def box27686_29_gram1503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1503_run0 0 0 1 10 (63077555366089) false).map Grid.toRows)
private def box27686_29_gram1503_left : Option (Grid 12) := box27686_29_gram1503_leftRows.map Grid.ofRows
private theorem box27686_29_gram1503_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1503_run0 0 0 1 10 (63077555366089) false = box27686_29_gram1503_left := by decide +kernel

private def box27686_29_gram1503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1503_run0 0 0 1 10 (63077555366089) true).map Grid.toRows)
private def box27686_29_gram1503_right : Option (Grid 12) := box27686_29_gram1503_rightRows.map Grid.ofRows
private theorem box27686_29_gram1503_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1503_run0 0 0 1 10 (63077555366089) true = box27686_29_gram1503_right := by decide +kernel

private def box27686_29_gram1504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1503_left.bind (run row27686Orientation.signs 6 0x8741849098308173807387a1))).map Grid.toRows)
private def box27686_29_gram1504_run0 : Option (Grid 12) := box27686_29_gram1504_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1504_run0_eq : (box27686_29_gram1503_left.bind (run row27686Orientation.signs 6 0x8741849098308173807387a1)) = box27686_29_gram1504_run0 := by decide +kernel

private theorem box27686_29_gram1504_run : box27686_29_gram1503_left.bind (run row27686Orientation.signs 6 0x8741849098308173807387a1) = box27686_29_gram1504_run0 :=
  box27686_29_gram1504_run0_eq

def box27686_29_gram1504 : Tree 12 := .close 6 0x8741849098308173807387a1
private theorem box27686_29_gram1504_checked : box27686_29_gram1504.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1503_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1504_run (by decide +kernel)

private def box27686_29_gram1505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1503_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a187a3a371))).map Grid.toRows)
private def box27686_29_gram1505_run0 : Option (Grid 12) := box27686_29_gram1505_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1505_run0_eq : (box27686_29_gram1503_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a187a3a371)) = box27686_29_gram1505_run0 := by decide +kernel

private theorem box27686_29_gram1505_run : box27686_29_gram1503_right.bind (run row27686Orientation.signs 9 0x87418490984084a78173807387a187a3a371) = box27686_29_gram1505_run0 :=
  box27686_29_gram1505_run0_eq

def box27686_29_gram1505 : Tree 12 := .close 9 0x87418490984084a78173807387a187a3a371
private theorem box27686_29_gram1505_checked : box27686_29_gram1505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1503_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1505_run (by decide +kernel)

def box27686_29_gram1503 : Tree 12 := .split 6 0xa3212130a273a37132717031 1 10 (63077555366089) box27686_29_gram1504 box27686_29_gram1505
private theorem box27686_29_gram1503_checked : box27686_29_gram1503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1501_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1503_run box27686_29_gram1503_left_eq box27686_29_gram1503_right_eq box27686_29_gram1504_checked box27686_29_gram1505_checked

def box27686_29_gram1501 : Tree 12 := .split 2 0xa4718471 3 7 (80115272322727) box27686_29_gram1502 box27686_29_gram1503
private theorem box27686_29_gram1501_checked : box27686_29_gram1501.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1499_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1501_run box27686_29_gram1501_left_eq box27686_29_gram1501_right_eq box27686_29_gram1502_checked box27686_29_gram1503_checked

def box27686_29_gram1499 : Tree 12 := .split 0 0x0 1 7 (-95511602917857) box27686_29_gram1500 box27686_29_gram1501
private theorem box27686_29_gram1499_checked : box27686_29_gram1499.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1493_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1499_run box27686_29_gram1499_left_eq box27686_29_gram1499_right_eq box27686_29_gram1500_checked box27686_29_gram1501_checked

def box27686_29_gram1493 : Tree 12 := .split 0 0x0 1 10 (51827411798673) box27686_29_gram1494 box27686_29_gram1499
private theorem box27686_29_gram1493_checked : box27686_29_gram1493.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1492_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1493_run box27686_29_gram1493_left_eq box27686_29_gram1493_right_eq box27686_29_gram1494_checked box27686_29_gram1499_checked

private def box27686_29_gram1506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1492_right.bind (run row27686Orientation.signs 14 0x71a881a787a187318721713282a1a271827321303210a25121303271))).map Grid.toRows)
private def box27686_29_gram1506_run0 : Option (Grid 12) := box27686_29_gram1506_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1506_run0_eq : (box27686_29_gram1492_right.bind (run row27686Orientation.signs 14 0x71a881a787a187318721713282a1a271827321303210a25121303271)) = box27686_29_gram1506_run0 := by decide +kernel

private theorem box27686_29_gram1506_run : box27686_29_gram1492_right.bind (run row27686Orientation.signs 14 0x71a881a787a187318721713282a1a271827321303210a25121303271) = box27686_29_gram1506_run0 :=
  box27686_29_gram1506_run0_eq

def box27686_29_gram1506 : Tree 12 := .close 14 0x71a881a787a187318721713282a1a271827321303210a25121303271
private theorem box27686_29_gram1506_checked : box27686_29_gram1506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1492_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1506_run (by decide +kernel)

def box27686_29_gram1492 : Tree 12 := .split 7 0x3210213032102130321021303271 3 7 (91862013179071) box27686_29_gram1493 box27686_29_gram1506
theorem box27686_29_gram1492_checked : box27686_29_gram1492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1491_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1492_run box27686_29_gram1492_left_eq box27686_29_gram1492_right_eq box27686_29_gram1493_checked box27686_29_gram1506_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
