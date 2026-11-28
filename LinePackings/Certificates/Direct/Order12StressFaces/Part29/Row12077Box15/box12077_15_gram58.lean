module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box15.Bounds

/-! # Gram checks for row 12077 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12077_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram26_right.bind (run row12077Orientation.signs 1 0xa085))).map Grid.toRows)
private def box12077_15_gram58_run0 : Option (Grid 12) := box12077_15_gram58_run0Rows.map Grid.ofRows
private theorem box12077_15_gram58_run0_eq : (box12077_15_gram26_right.bind (run row12077Orientation.signs 1 0xa085)) = box12077_15_gram58_run0 := by decide +kernel

private theorem box12077_15_gram58_run : box12077_15_gram26_right.bind (run row12077Orientation.signs 1 0xa085) = box12077_15_gram58_run0 :=
  box12077_15_gram58_run0_eq

private def box12077_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram58_run0 0 0 10 11 (-187221046937460) false).map Grid.toRows)
private def box12077_15_gram58_left : Option (Grid 12) := box12077_15_gram58_leftRows.map Grid.ofRows
private theorem box12077_15_gram58_left_eq : splitChild? row12077Orientation.signs box12077_15_gram58_run0 0 0 10 11 (-187221046937460) false = box12077_15_gram58_left := by decide +kernel

private def box12077_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram58_run0 0 0 10 11 (-187221046937460) true).map Grid.toRows)
private def box12077_15_gram58_right : Option (Grid 12) := box12077_15_gram58_rightRows.map Grid.ofRows
private theorem box12077_15_gram58_right_eq : splitChild? row12077Orientation.signs box12077_15_gram58_run0 0 0 10 11 (-187221046937460) true = box12077_15_gram58_right := by decide +kernel

private theorem box12077_15_gram59_run : box12077_15_gram58_left.bind (run row12077Orientation.signs 0 0x0) = box12077_15_gram58_left :=
  run_from_zero row12077Orientation.signs 0 box12077_15_gram58_left

private def box12077_15_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram58_left 0 0 8 10 (-51243314361845) false).map Grid.toRows)
private def box12077_15_gram59_left : Option (Grid 12) := box12077_15_gram59_leftRows.map Grid.ofRows
private theorem box12077_15_gram59_left_eq : splitChild? row12077Orientation.signs box12077_15_gram58_left 0 0 8 10 (-51243314361845) false = box12077_15_gram59_left := by decide +kernel

private def box12077_15_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram58_left 0 0 8 10 (-51243314361845) true).map Grid.toRows)
private def box12077_15_gram59_right : Option (Grid 12) := box12077_15_gram59_rightRows.map Grid.ofRows
private theorem box12077_15_gram59_right_eq : splitChild? row12077Orientation.signs box12077_15_gram58_left 0 0 8 10 (-51243314361845) true = box12077_15_gram59_right := by decide +kernel

private def box12077_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram59_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba))).map Grid.toRows)
private def box12077_15_gram60_run0 : Option (Grid 12) := box12077_15_gram60_run0Rows.map Grid.ofRows
private theorem box12077_15_gram60_run0_eq : (box12077_15_gram59_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba)) = box12077_15_gram60_run0 := by decide +kernel

private theorem box12077_15_gram60_run : box12077_15_gram59_left.bind (run row12077Orientation.signs 3 0xa9b797b887ba) = box12077_15_gram60_run0 :=
  box12077_15_gram60_run0_eq

private def box12077_15_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram60_run0 0 0 10 11 (-198459952293450) false).map Grid.toRows)
private def box12077_15_gram60_left : Option (Grid 12) := box12077_15_gram60_leftRows.map Grid.ofRows
private theorem box12077_15_gram60_left_eq : splitChild? row12077Orientation.signs box12077_15_gram60_run0 0 0 10 11 (-198459952293450) false = box12077_15_gram60_left := by decide +kernel

private def box12077_15_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram60_run0 0 0 10 11 (-198459952293450) true).map Grid.toRows)
private def box12077_15_gram60_right : Option (Grid 12) := box12077_15_gram60_rightRows.map Grid.ofRows
private theorem box12077_15_gram60_right_eq : splitChild? row12077Orientation.signs box12077_15_gram60_run0 0 0 10 11 (-198459952293450) true = box12077_15_gram60_right := by decide +kernel

private def box12077_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram60_left.bind (run row12077Orientation.signs 3 0x91a4a9b8a9b7))).map Grid.toRows)
private def box12077_15_gram61_run0 : Option (Grid 12) := box12077_15_gram61_run0Rows.map Grid.ofRows
private theorem box12077_15_gram61_run0_eq : (box12077_15_gram60_left.bind (run row12077Orientation.signs 3 0x91a4a9b8a9b7)) = box12077_15_gram61_run0 := by decide +kernel

private theorem box12077_15_gram61_run : box12077_15_gram60_left.bind (run row12077Orientation.signs 3 0x91a4a9b8a9b7) = box12077_15_gram61_run0 :=
  box12077_15_gram61_run0_eq

private def box12077_15_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram61_run0 0 0 8 10 (-61926785565966) false).map Grid.toRows)
private def box12077_15_gram61_left : Option (Grid 12) := box12077_15_gram61_leftRows.map Grid.ofRows
private theorem box12077_15_gram61_left_eq : splitChild? row12077Orientation.signs box12077_15_gram61_run0 0 0 8 10 (-61926785565966) false = box12077_15_gram61_left := by decide +kernel

private def box12077_15_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram61_run0 0 0 8 10 (-61926785565966) true).map Grid.toRows)
private def box12077_15_gram61_right : Option (Grid 12) := box12077_15_gram61_rightRows.map Grid.ofRows
private theorem box12077_15_gram61_right_eq : splitChild? row12077Orientation.signs box12077_15_gram61_run0 0 0 8 10 (-61926785565966) true = box12077_15_gram61_right := by decide +kernel

private def box12077_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram61_left.bind (run row12077Orientation.signs 9 0x312021977295917497ba74bab4a9a9b875a8))).map Grid.toRows)
private def box12077_15_gram62_run0 : Option (Grid 12) := box12077_15_gram62_run0Rows.map Grid.ofRows
private theorem box12077_15_gram62_run0_eq : (box12077_15_gram61_left.bind (run row12077Orientation.signs 9 0x312021977295917497ba74bab4a9a9b875a8)) = box12077_15_gram62_run0 := by decide +kernel

private theorem box12077_15_gram62_run : box12077_15_gram61_left.bind (run row12077Orientation.signs 9 0x312021977295917497ba74bab4a9a9b875a8) = box12077_15_gram62_run0 :=
  box12077_15_gram62_run0_eq

def box12077_15_gram62 : Tree 12 := .close 9 0x312021977295917497ba74bab4a9a9b875a8
private theorem box12077_15_gram62_checked : box12077_15_gram62.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram61_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram62_run (by decide +kernel)

private def box12077_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram61_right.bind (run row12077Orientation.signs 9 0x312021977295917497ba74bab4a9a9b875a8))).map Grid.toRows)
private def box12077_15_gram63_run0 : Option (Grid 12) := box12077_15_gram63_run0Rows.map Grid.ofRows
private theorem box12077_15_gram63_run0_eq : (box12077_15_gram61_right.bind (run row12077Orientation.signs 9 0x312021977295917497ba74bab4a9a9b875a8)) = box12077_15_gram63_run0 := by decide +kernel

private theorem box12077_15_gram63_run : box12077_15_gram61_right.bind (run row12077Orientation.signs 9 0x312021977295917497ba74bab4a9a9b875a8) = box12077_15_gram63_run0 :=
  box12077_15_gram63_run0_eq

def box12077_15_gram63 : Tree 12 := .close 9 0x312021977295917497ba74bab4a9a9b875a8
private theorem box12077_15_gram63_checked : box12077_15_gram63.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram61_right = true :=
  Tree.checkToFrom_close_eq box12077_15_gram63_run (by decide +kernel)

def box12077_15_gram61 : Tree 12 := .split 3 0x91a4a9b8a9b7 8 10 (-61926785565966) box12077_15_gram62 box12077_15_gram63
private theorem box12077_15_gram61_checked : box12077_15_gram61.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram60_left = true :=
  Tree.checkToFrom_split_eq box12077_15_gram61_run box12077_15_gram61_left_eq box12077_15_gram61_right_eq box12077_15_gram62_checked box12077_15_gram63_checked

private def box12077_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram60_right.bind (run row12077Orientation.signs 2 0x91a4a9b8))).map Grid.toRows)
private def box12077_15_gram64_run0 : Option (Grid 12) := box12077_15_gram64_run0Rows.map Grid.ofRows
private theorem box12077_15_gram64_run0_eq : (box12077_15_gram60_right.bind (run row12077Orientation.signs 2 0x91a4a9b8)) = box12077_15_gram64_run0 := by decide +kernel

private theorem box12077_15_gram64_run : box12077_15_gram60_right.bind (run row12077Orientation.signs 2 0x91a4a9b8) = box12077_15_gram64_run0 :=
  box12077_15_gram64_run0_eq

private def box12077_15_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram64_run0 0 0 8 10 (-61926785565966) false).map Grid.toRows)
private def box12077_15_gram64_left : Option (Grid 12) := box12077_15_gram64_leftRows.map Grid.ofRows
private theorem box12077_15_gram64_left_eq : splitChild? row12077Orientation.signs box12077_15_gram64_run0 0 0 8 10 (-61926785565966) false = box12077_15_gram64_left := by decide +kernel

private def box12077_15_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram64_run0 0 0 8 10 (-61926785565966) true).map Grid.toRows)
private def box12077_15_gram64_right : Option (Grid 12) := box12077_15_gram64_rightRows.map Grid.ofRows
private theorem box12077_15_gram64_right_eq : splitChild? row12077Orientation.signs box12077_15_gram64_run0 0 0 8 10 (-61926785565966) true = box12077_15_gram64_right := by decide +kernel

private def box12077_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram64_left.bind (run row12077Orientation.signs 9 0x312021977295917497ba74bab4a9a9b875a8))).map Grid.toRows)
private def box12077_15_gram65_run0 : Option (Grid 12) := box12077_15_gram65_run0Rows.map Grid.ofRows
private theorem box12077_15_gram65_run0_eq : (box12077_15_gram64_left.bind (run row12077Orientation.signs 9 0x312021977295917497ba74bab4a9a9b875a8)) = box12077_15_gram65_run0 := by decide +kernel

private theorem box12077_15_gram65_run : box12077_15_gram64_left.bind (run row12077Orientation.signs 9 0x312021977295917497ba74bab4a9a9b875a8) = box12077_15_gram65_run0 :=
  box12077_15_gram65_run0_eq

def box12077_15_gram65 : Tree 12 := .close 9 0x312021977295917497ba74bab4a9a9b875a8
private theorem box12077_15_gram65_checked : box12077_15_gram65.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram64_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram65_run (by decide +kernel)

private def box12077_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram64_right.bind (run row12077Orientation.signs 9 0x312021977295917497ba74bab4a9a9b875a8))).map Grid.toRows)
private def box12077_15_gram66_run0 : Option (Grid 12) := box12077_15_gram66_run0Rows.map Grid.ofRows
private theorem box12077_15_gram66_run0_eq : (box12077_15_gram64_right.bind (run row12077Orientation.signs 9 0x312021977295917497ba74bab4a9a9b875a8)) = box12077_15_gram66_run0 := by decide +kernel

private theorem box12077_15_gram66_run : box12077_15_gram64_right.bind (run row12077Orientation.signs 9 0x312021977295917497ba74bab4a9a9b875a8) = box12077_15_gram66_run0 :=
  box12077_15_gram66_run0_eq

def box12077_15_gram66 : Tree 12 := .close 9 0x312021977295917497ba74bab4a9a9b875a8
private theorem box12077_15_gram66_checked : box12077_15_gram66.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram64_right = true :=
  Tree.checkToFrom_close_eq box12077_15_gram66_run (by decide +kernel)

def box12077_15_gram64 : Tree 12 := .split 2 0x91a4a9b8 8 10 (-61926785565966) box12077_15_gram65 box12077_15_gram66
private theorem box12077_15_gram64_checked : box12077_15_gram64.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram60_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram64_run box12077_15_gram64_left_eq box12077_15_gram64_right_eq box12077_15_gram65_checked box12077_15_gram66_checked

def box12077_15_gram60 : Tree 12 := .split 3 0xa9b797b887ba 10 11 (-198459952293450) box12077_15_gram61 box12077_15_gram64
private theorem box12077_15_gram60_checked : box12077_15_gram60.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram59_left = true :=
  Tree.checkToFrom_split_eq box12077_15_gram60_run box12077_15_gram60_left_eq box12077_15_gram60_right_eq box12077_15_gram61_checked box12077_15_gram64_checked

private def box12077_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram59_right.bind (run row12077Orientation.signs 10 0x6130a9b7213097b875a8b295329587bab5a853a8))).map Grid.toRows)
private def box12077_15_gram67_run0 : Option (Grid 12) := box12077_15_gram67_run0Rows.map Grid.ofRows
private theorem box12077_15_gram67_run0_eq : (box12077_15_gram59_right.bind (run row12077Orientation.signs 10 0x6130a9b7213097b875a8b295329587bab5a853a8)) = box12077_15_gram67_run0 := by decide +kernel

private theorem box12077_15_gram67_run : box12077_15_gram59_right.bind (run row12077Orientation.signs 10 0x6130a9b7213097b875a8b295329587bab5a853a8) = box12077_15_gram67_run0 :=
  box12077_15_gram67_run0_eq

private def box12077_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram67_run0 0 0 10 11 (-198459952293450) false).map Grid.toRows)
private def box12077_15_gram67_left : Option (Grid 12) := box12077_15_gram67_leftRows.map Grid.ofRows
private theorem box12077_15_gram67_left_eq : splitChild? row12077Orientation.signs box12077_15_gram67_run0 0 0 10 11 (-198459952293450) false = box12077_15_gram67_left := by decide +kernel

private def box12077_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram67_run0 0 0 10 11 (-198459952293450) true).map Grid.toRows)
private def box12077_15_gram67_right : Option (Grid 12) := box12077_15_gram67_rightRows.map Grid.ofRows
private theorem box12077_15_gram67_right_eq : splitChild? row12077Orientation.signs box12077_15_gram67_run0 0 0 10 11 (-198459952293450) true = box12077_15_gram67_right := by decide +kernel

private def box12077_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram67_left.bind (run row12077Orientation.signs 32 0x7196917461747483436174ba84b96198b4a781a761a791a4a194917297ba74baa6b9b4a9a9b8a9b772a5a28597b876b875a882b6b28682a58173a26387baa6b8))).map Grid.toRows)
private def box12077_15_gram68_run0 : Option (Grid 12) := box12077_15_gram68_run0Rows.map Grid.ofRows
private theorem box12077_15_gram68_run0_eq : (box12077_15_gram67_left.bind (run row12077Orientation.signs 32 0x7196917461747483436174ba84b96198b4a781a761a791a4a194917297ba74baa6b9b4a9a9b8a9b772a5a28597b876b875a882b6b28682a58173a26387baa6b8)) = box12077_15_gram68_run0 := by decide +kernel

private theorem box12077_15_gram68_run : box12077_15_gram67_left.bind (run row12077Orientation.signs 32 0x7196917461747483436174ba84b96198b4a781a761a791a4a194917297ba74baa6b9b4a9a9b8a9b772a5a28597b876b875a882b6b28682a58173a26387baa6b8) = box12077_15_gram68_run0 :=
  box12077_15_gram68_run0_eq

def box12077_15_gram68 : Tree 12 := .close 32 0x7196917461747483436174ba84b96198b4a781a761a791a4a194917297ba74baa6b9b4a9a9b8a9b772a5a28597b876b875a882b6b28682a58173a26387baa6b8
private theorem box12077_15_gram68_checked : box12077_15_gram68.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram67_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram68_run (by decide +kernel)

private def box12077_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram67_right.bind (run row12077Orientation.signs 22 0x917661949174617474ba76a861a7b4a6a194917221303210a6b876b82197729591a497ba87baa6b9b4a9a9b8))).map Grid.toRows)
private def box12077_15_gram69_run0 : Option (Grid 12) := box12077_15_gram69_run0Rows.map Grid.ofRows
private theorem box12077_15_gram69_run0_eq : (box12077_15_gram67_right.bind (run row12077Orientation.signs 22 0x917661949174617474ba76a861a7b4a6a194917221303210a6b876b82197729591a497ba87baa6b9b4a9a9b8)) = box12077_15_gram69_run0 := by decide +kernel

private theorem box12077_15_gram69_run : box12077_15_gram67_right.bind (run row12077Orientation.signs 22 0x917661949174617474ba76a861a7b4a6a194917221303210a6b876b82197729591a497ba87baa6b9b4a9a9b8) = box12077_15_gram69_run0 :=
  box12077_15_gram69_run0_eq

def box12077_15_gram69 : Tree 12 := .close 22 0x917661949174617474ba76a861a7b4a6a194917221303210a6b876b82197729591a497ba87baa6b9b4a9a9b8
private theorem box12077_15_gram69_checked : box12077_15_gram69.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram67_right = true :=
  Tree.checkToFrom_close_eq box12077_15_gram69_run (by decide +kernel)

def box12077_15_gram67 : Tree 12 := .split 10 0x6130a9b7213097b875a8b295329587bab5a853a8 10 11 (-198459952293450) box12077_15_gram68 box12077_15_gram69
private theorem box12077_15_gram67_checked : box12077_15_gram67.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram59_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram67_run box12077_15_gram67_left_eq box12077_15_gram67_right_eq box12077_15_gram68_checked box12077_15_gram69_checked

def box12077_15_gram59 : Tree 12 := .split 0 0x0 8 10 (-51243314361845) box12077_15_gram60 box12077_15_gram67
private theorem box12077_15_gram59_checked : box12077_15_gram59.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram58_left = true :=
  Tree.checkToFrom_split_eq box12077_15_gram59_run box12077_15_gram59_left_eq box12077_15_gram59_right_eq box12077_15_gram60_checked box12077_15_gram67_checked

private def box12077_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram58_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8))).map Grid.toRows)
private def box12077_15_gram70_run0 : Option (Grid 12) := box12077_15_gram70_run0Rows.map Grid.ofRows
private theorem box12077_15_gram70_run0_eq : (box12077_15_gram58_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8)) = box12077_15_gram70_run0 := by decide +kernel

private theorem box12077_15_gram70_run : box12077_15_gram58_right.bind (run row12077Orientation.signs 2 0xa6b9a9b8) = box12077_15_gram70_run0 :=
  box12077_15_gram70_run0_eq

private def box12077_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram70_run0 0 0 8 10 (-51243314361845) false).map Grid.toRows)
private def box12077_15_gram70_left : Option (Grid 12) := box12077_15_gram70_leftRows.map Grid.ofRows
private theorem box12077_15_gram70_left_eq : splitChild? row12077Orientation.signs box12077_15_gram70_run0 0 0 8 10 (-51243314361845) false = box12077_15_gram70_left := by decide +kernel

private def box12077_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram70_run0 0 0 8 10 (-51243314361845) true).map Grid.toRows)
private def box12077_15_gram70_right : Option (Grid 12) := box12077_15_gram70_rightRows.map Grid.ofRows
private theorem box12077_15_gram70_right_eq : splitChild? row12077Orientation.signs box12077_15_gram70_run0 0 0 8 10 (-51243314361845) true = box12077_15_gram70_right := by decide +kernel

private def box12077_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram70_left.bind (run row12077Orientation.signs 7 0x75a887a6a6b876b887baa6b9a9b8))).map Grid.toRows)
private def box12077_15_gram71_run0 : Option (Grid 12) := box12077_15_gram71_run0Rows.map Grid.ofRows
private theorem box12077_15_gram71_run0_eq : (box12077_15_gram70_left.bind (run row12077Orientation.signs 7 0x75a887a6a6b876b887baa6b9a9b8)) = box12077_15_gram71_run0 := by decide +kernel

private theorem box12077_15_gram71_run : box12077_15_gram70_left.bind (run row12077Orientation.signs 7 0x75a887a6a6b876b887baa6b9a9b8) = box12077_15_gram71_run0 :=
  box12077_15_gram71_run0_eq

private def box12077_15_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram71_run0 0 0 10 11 (-175982141581470) false).map Grid.toRows)
private def box12077_15_gram71_left : Option (Grid 12) := box12077_15_gram71_leftRows.map Grid.ofRows
private theorem box12077_15_gram71_left_eq : splitChild? row12077Orientation.signs box12077_15_gram71_run0 0 0 10 11 (-175982141581470) false = box12077_15_gram71_left := by decide +kernel

private def box12077_15_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram71_run0 0 0 10 11 (-175982141581470) true).map Grid.toRows)
private def box12077_15_gram71_right : Option (Grid 12) := box12077_15_gram71_rightRows.map Grid.ofRows
private theorem box12077_15_gram71_right_eq : splitChild? row12077Orientation.signs box12077_15_gram71_run0 0 0 10 11 (-175982141581470) true = box12077_15_gram71_right := by decide +kernel

private def box12077_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram71_left.bind (run row12077Orientation.signs 32 0xb1a991b8b1a791a781a7b197b1a4a194719491a7a1949172723021307064603240313260431060a840a6a064a0b7b084706440314310403143a6729576a875a863a8a38791a497ba87ba74ba84b9b4a9a9b8a6b8))).map Grid.toRows)
private def box12077_15_gram72_run0 : Option (Grid 12) := box12077_15_gram72_run0Rows.map Grid.ofRows
private theorem box12077_15_gram72_run0_eq : (box12077_15_gram71_left.bind (run row12077Orientation.signs 32 0xb1a991b8b1a791a781a7b197b1a4a194719491a7a1949172723021307064603240313260431060a840a6a064a0b7b084706440314310403143a6729576a875a863a8a38791a497ba87ba74ba84b9b4a9a9b8a6b8)) = box12077_15_gram72_run0 := by decide +kernel

private def box12077_15_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram72_run0.bind (run row12077Orientation.signs 10 0xb1a991b8b1a791a781a7b197b1a4a194719491a7))).map Grid.toRows)
private def box12077_15_gram72_run32 : Option (Grid 12) := box12077_15_gram72_run32Rows.map Grid.ofRows
private theorem box12077_15_gram72_run32_eq : (box12077_15_gram72_run0.bind (run row12077Orientation.signs 10 0xb1a991b8b1a791a781a7b197b1a4a194719491a7)) = box12077_15_gram72_run32 := by decide +kernel

private theorem box12077_15_gram72_run : box12077_15_gram71_left.bind (run row12077Orientation.signs 42 0xb1a991b8b1a791a781a7b197b1a4a194719491a7a1949172723021307064603240313260431060a840a6a064a0b7b084706440314310403143a6729576a875a863a8a38791a497ba87ba74ba84b9b4a9a9b8a6b8) = box12077_15_gram72_run32 :=
  run_from_eq row12077Orientation.signs 32 10 0xb1a991b8b1a791a781a7b197b1a4a194719491a7a1949172723021307064603240313260431060a840a6a064a0b7b084706440314310403143a6729576a875a863a8a38791a497ba87ba74ba84b9b4a9a9b8a6b8 box12077_15_gram72_run0_eq (box12077_15_gram72_run32_eq)

def box12077_15_gram72 : Tree 12 := .close 42 0xb1a991b8b1a791a781a7b197b1a4a194719491a7a1949172723021307064603240313260431060a840a6a064a0b7b084706440314310403143a6729576a875a863a8a38791a497ba87ba74ba84b9b4a9a9b8a6b8
private theorem box12077_15_gram72_checked : box12077_15_gram72.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram71_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram72_run (by decide +kernel)

private def box12077_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram71_right.bind (run row12077Orientation.signs 32 0x917474837183436161a084908130613090b863a8b0a860a891a781a790b680a6a194a364a064807391726032403132607230432060a8b064a0647064603240313260432060a8a0b743a6b0847064403142b963a843a6b286a3767295826565b876a875a863a84297a3878295729591a497ba87ba74ba65b984b9b4a9a9b8a6b895b8b5a8b5a7))).map Grid.toRows)
private def box12077_15_gram73_run0 : Option (Grid 12) := box12077_15_gram73_run0Rows.map Grid.ofRows
private theorem box12077_15_gram73_run0_eq : (box12077_15_gram71_right.bind (run row12077Orientation.signs 32 0x917474837183436161a084908130613090b863a8b0a860a891a781a790b680a6a194a364a064807391726032403132607230432060a8b064a0647064603240313260432060a8a0b743a6b0847064403142b963a843a6b286a3767295826565b876a875a863a84297a3878295729591a497ba87ba74ba65b984b9b4a9a9b8a6b895b8b5a8b5a7)) = box12077_15_gram73_run0 := by decide +kernel

private def box12077_15_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram73_run0.bind (run row12077Orientation.signs 32 0x917474837183436161a084908130613090b863a8b0a860a891a781a790b680a6a194a364a064807391726032403132607230432060a8b064a0647064603240313260432060a8))).map Grid.toRows)
private def box12077_15_gram73_run32 : Option (Grid 12) := box12077_15_gram73_run32Rows.map Grid.ofRows
private theorem box12077_15_gram73_run32_eq : (box12077_15_gram73_run0.bind (run row12077Orientation.signs 32 0x917474837183436161a084908130613090b863a8b0a860a891a781a790b680a6a194a364a064807391726032403132607230432060a8b064a0647064603240313260432060a8)) = box12077_15_gram73_run32 := by decide +kernel

private def box12077_15_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram73_run32.bind (run row12077Orientation.signs 3 0x917474837183))).map Grid.toRows)
private def box12077_15_gram73_run64 : Option (Grid 12) := box12077_15_gram73_run64Rows.map Grid.ofRows
private theorem box12077_15_gram73_run64_eq : (box12077_15_gram73_run32.bind (run row12077Orientation.signs 3 0x917474837183)) = box12077_15_gram73_run64 := by decide +kernel

private theorem box12077_15_gram73_run : box12077_15_gram71_right.bind (run row12077Orientation.signs 67 0x917474837183436161a084908130613090b863a8b0a860a891a781a790b680a6a194a364a064807391726032403132607230432060a8b064a0647064603240313260432060a8a0b743a6b0847064403142b963a843a6b286a3767295826565b876a875a863a84297a3878295729591a497ba87ba74ba65b984b9b4a9a9b8a6b895b8b5a8b5a7) = box12077_15_gram73_run64 :=
  run_from_eq row12077Orientation.signs 32 35 0x917474837183436161a084908130613090b863a8b0a860a891a781a790b680a6a194a364a064807391726032403132607230432060a8b064a0647064603240313260432060a8a0b743a6b0847064403142b963a843a6b286a3767295826565b876a875a863a84297a3878295729591a497ba87ba74ba65b984b9b4a9a9b8a6b895b8b5a8b5a7 box12077_15_gram73_run0_eq (run_from_eq row12077Orientation.signs 32 3 0x917474837183436161a084908130613090b863a8b0a860a891a781a790b680a6a194a364a064807391726032403132607230432060a8b064a0647064603240313260432060a8 box12077_15_gram73_run32_eq (box12077_15_gram73_run64_eq))

def box12077_15_gram73 : Tree 12 := .close 67 0x917474837183436161a084908130613090b863a8b0a860a891a781a790b680a6a194a364a064807391726032403132607230432060a8b064a0647064603240313260432060a8a0b743a6b0847064403142b963a843a6b286a3767295826565b876a875a863a84297a3878295729591a497ba87ba74ba65b984b9b4a9a9b8a6b895b8b5a8b5a7
private theorem box12077_15_gram73_checked : box12077_15_gram73.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram71_right = true :=
  Tree.checkToFrom_close_eq box12077_15_gram73_run (by decide +kernel)

def box12077_15_gram71 : Tree 12 := .split 7 0x75a887a6a6b876b887baa6b9a9b8 10 11 (-175982141581470) box12077_15_gram72 box12077_15_gram73
private theorem box12077_15_gram71_checked : box12077_15_gram71.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram70_left = true :=
  Tree.checkToFrom_split_eq box12077_15_gram71_run box12077_15_gram71_left_eq box12077_15_gram71_right_eq box12077_15_gram72_checked box12077_15_gram73_checked

private def box12077_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram70_right.bind (run row12077Orientation.signs 8 0x613075a86032a986329587baa6b853a8))).map Grid.toRows)
private def box12077_15_gram74_run0 : Option (Grid 12) := box12077_15_gram74_run0Rows.map Grid.ofRows
private theorem box12077_15_gram74_run0_eq : (box12077_15_gram70_right.bind (run row12077Orientation.signs 8 0x613075a86032a986329587baa6b853a8)) = box12077_15_gram74_run0 := by decide +kernel

private theorem box12077_15_gram74_run : box12077_15_gram70_right.bind (run row12077Orientation.signs 8 0x613075a86032a986329587baa6b853a8) = box12077_15_gram74_run0 :=
  box12077_15_gram74_run0_eq

private def box12077_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram74_run0 0 0 10 11 (-175982141581470) false).map Grid.toRows)
private def box12077_15_gram74_left : Option (Grid 12) := box12077_15_gram74_leftRows.map Grid.ofRows
private theorem box12077_15_gram74_left_eq : splitChild? row12077Orientation.signs box12077_15_gram74_run0 0 0 10 11 (-175982141581470) false = box12077_15_gram74_left := by decide +kernel

private def box12077_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_15_gram74_run0 0 0 10 11 (-175982141581470) true).map Grid.toRows)
private def box12077_15_gram74_right : Option (Grid 12) := box12077_15_gram74_rightRows.map Grid.ofRows
private theorem box12077_15_gram74_right_eq : splitChild? row12077Orientation.signs box12077_15_gram74_run0 0 0 10 11 (-175982141581470) true = box12077_15_gram74_right := by decide +kernel

private def box12077_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram74_left.bind (run row12077Orientation.signs 17 0x61a76197a194619491749172213076a8729591a497ba87ba74bab4a9a9b8a6b8b4a6))).map Grid.toRows)
private def box12077_15_gram75_run0 : Option (Grid 12) := box12077_15_gram75_run0Rows.map Grid.ofRows
private theorem box12077_15_gram75_run0_eq : (box12077_15_gram74_left.bind (run row12077Orientation.signs 17 0x61a76197a194619491749172213076a8729591a497ba87ba74bab4a9a9b8a6b8b4a6)) = box12077_15_gram75_run0 := by decide +kernel

private theorem box12077_15_gram75_run : box12077_15_gram74_left.bind (run row12077Orientation.signs 17 0x61a76197a194619491749172213076a8729591a497ba87ba74bab4a9a9b8a6b8b4a6) = box12077_15_gram75_run0 :=
  box12077_15_gram75_run0_eq

def box12077_15_gram75 : Tree 12 := .close 17 0x61a76197a194619491749172213076a8729591a497ba87ba74bab4a9a9b8a6b8b4a6
private theorem box12077_15_gram75_checked : box12077_15_gram75.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram74_left = true :=
  Tree.checkToFrom_close_eq box12077_15_gram75_run (by decide +kernel)

private def box12077_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_15_gram74_right.bind (run row12077Orientation.signs 16 0x9176619491746174613074ba76a863a8a387b4a691a497ba87bab4a9a9b8a6b8))).map Grid.toRows)
private def box12077_15_gram76_run0 : Option (Grid 12) := box12077_15_gram76_run0Rows.map Grid.ofRows
private theorem box12077_15_gram76_run0_eq : (box12077_15_gram74_right.bind (run row12077Orientation.signs 16 0x9176619491746174613074ba76a863a8a387b4a691a497ba87bab4a9a9b8a6b8)) = box12077_15_gram76_run0 := by decide +kernel

private theorem box12077_15_gram76_run : box12077_15_gram74_right.bind (run row12077Orientation.signs 16 0x9176619491746174613074ba76a863a8a387b4a691a497ba87bab4a9a9b8a6b8) = box12077_15_gram76_run0 :=
  box12077_15_gram76_run0_eq

def box12077_15_gram76 : Tree 12 := .close 16 0x9176619491746174613074ba76a863a8a387b4a691a497ba87bab4a9a9b8a6b8
private theorem box12077_15_gram76_checked : box12077_15_gram76.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram74_right = true :=
  Tree.checkToFrom_close_eq box12077_15_gram76_run (by decide +kernel)

def box12077_15_gram74 : Tree 12 := .split 8 0x613075a86032a986329587baa6b853a8 10 11 (-175982141581470) box12077_15_gram75 box12077_15_gram76
private theorem box12077_15_gram74_checked : box12077_15_gram74.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram70_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram74_run box12077_15_gram74_left_eq box12077_15_gram74_right_eq box12077_15_gram75_checked box12077_15_gram76_checked

def box12077_15_gram70 : Tree 12 := .split 2 0xa6b9a9b8 8 10 (-51243314361845) box12077_15_gram71 box12077_15_gram74
private theorem box12077_15_gram70_checked : box12077_15_gram70.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram58_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram70_run box12077_15_gram70_left_eq box12077_15_gram70_right_eq box12077_15_gram71_checked box12077_15_gram74_checked

def box12077_15_gram58 : Tree 12 := .split 1 0xa085 10 11 (-187221046937460) box12077_15_gram59 box12077_15_gram70
theorem box12077_15_gram58_checked : box12077_15_gram58.checkToFrom row12077Orientation.signs (fun _ => false) box12077_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box12077_15_gram58_run box12077_15_gram58_left_eq box12077_15_gram58_right_eq box12077_15_gram59_checked box12077_15_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
