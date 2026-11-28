module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box27.Bounds

/-! # Gram checks for row 30328 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_27_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram626_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
private def box30328_27_gram694_run0 : Option (Grid 12) := box30328_27_gram694_run0Rows.map Grid.ofRows
private theorem box30328_27_gram694_run0_eq : (box30328_27_gram626_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_27_gram694_run0 := by decide +kernel

private theorem box30328_27_gram694_run : box30328_27_gram626_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_27_gram694_run0 :=
  box30328_27_gram694_run0_eq

private def box30328_27_gram694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram694_run0 0 0 0 5 (163777510561230) false).map Grid.toRows)
private def box30328_27_gram694_left : Option (Grid 12) := box30328_27_gram694_leftRows.map Grid.ofRows
private theorem box30328_27_gram694_left_eq : splitChild? row30328Orientation.signs box30328_27_gram694_run0 0 0 0 5 (163777510561230) false = box30328_27_gram694_left := by decide +kernel

private def box30328_27_gram694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram694_run0 0 0 0 5 (163777510561230) true).map Grid.toRows)
private def box30328_27_gram694_right : Option (Grid 12) := box30328_27_gram694_rightRows.map Grid.ofRows
private theorem box30328_27_gram694_right_eq : splitChild? row30328Orientation.signs box30328_27_gram694_run0 0 0 0 5 (163777510561230) true = box30328_27_gram694_right := by decide +kernel

private theorem box30328_27_gram695_run : box30328_27_gram694_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram694_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram694_left

private def box30328_27_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram694_left 0 0 0 7 (163777510561230) false).map Grid.toRows)
private def box30328_27_gram695_left : Option (Grid 12) := box30328_27_gram695_leftRows.map Grid.ofRows
private theorem box30328_27_gram695_left_eq : splitChild? row30328Orientation.signs box30328_27_gram694_left 0 0 0 7 (163777510561230) false = box30328_27_gram695_left := by decide +kernel

private def box30328_27_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram694_left 0 0 0 7 (163777510561230) true).map Grid.toRows)
private def box30328_27_gram695_right : Option (Grid 12) := box30328_27_gram695_rightRows.map Grid.ofRows
private theorem box30328_27_gram695_right_eq : splitChild? row30328Orientation.signs box30328_27_gram694_left 0 0 0 7 (163777510561230) true = box30328_27_gram695_right := by decide +kernel

private theorem box30328_27_gram696_run : box30328_27_gram695_left.bind (run row30328Orientation.signs 0 0x0) = box30328_27_gram695_left :=
  run_from_zero row30328Orientation.signs 0 box30328_27_gram695_left

private def box30328_27_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram695_left 0 0 5 7 (-90521301504966) false).map Grid.toRows)
private def box30328_27_gram696_left : Option (Grid 12) := box30328_27_gram696_leftRows.map Grid.ofRows
private theorem box30328_27_gram696_left_eq : splitChild? row30328Orientation.signs box30328_27_gram695_left 0 0 5 7 (-90521301504966) false = box30328_27_gram696_left := by decide +kernel

private def box30328_27_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram695_left 0 0 5 7 (-90521301504966) true).map Grid.toRows)
private def box30328_27_gram696_right : Option (Grid 12) := box30328_27_gram696_rightRows.map Grid.ofRows
private theorem box30328_27_gram696_right_eq : splitChild? row30328Orientation.signs box30328_27_gram695_left 0 0 5 7 (-90521301504966) true = box30328_27_gram696_right := by decide +kernel

private def box30328_27_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram696_left.bind (run row30328Orientation.signs 7 0x80738765605265b7b3a7b2a6ba75))).map Grid.toRows)
private def box30328_27_gram697_run0 : Option (Grid 12) := box30328_27_gram697_run0Rows.map Grid.ofRows
private theorem box30328_27_gram697_run0_eq : (box30328_27_gram696_left.bind (run row30328Orientation.signs 7 0x80738765605265b7b3a7b2a6ba75)) = box30328_27_gram697_run0 := by decide +kernel

private theorem box30328_27_gram697_run : box30328_27_gram696_left.bind (run row30328Orientation.signs 7 0x80738765605265b7b3a7b2a6ba75) = box30328_27_gram697_run0 :=
  box30328_27_gram697_run0_eq

private def box30328_27_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram697_run0 0 0 0 5 (141186272924059) false).map Grid.toRows)
private def box30328_27_gram697_left : Option (Grid 12) := box30328_27_gram697_leftRows.map Grid.ofRows
private theorem box30328_27_gram697_left_eq : splitChild? row30328Orientation.signs box30328_27_gram697_run0 0 0 0 5 (141186272924059) false = box30328_27_gram697_left := by decide +kernel

private def box30328_27_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram697_run0 0 0 0 5 (141186272924059) true).map Grid.toRows)
private def box30328_27_gram697_right : Option (Grid 12) := box30328_27_gram697_rightRows.map Grid.ofRows
private theorem box30328_27_gram697_right_eq : splitChild? row30328Orientation.signs box30328_27_gram697_run0 0 0 0 5 (141186272924059) true = box30328_27_gram697_right := by decide +kernel

private def box30328_27_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram697_left.bind (run row30328Orientation.signs 2 0x82b68650))).map Grid.toRows)
private def box30328_27_gram698_run0 : Option (Grid 12) := box30328_27_gram698_run0Rows.map Grid.ofRows
private theorem box30328_27_gram698_run0_eq : (box30328_27_gram697_left.bind (run row30328Orientation.signs 2 0x82b68650)) = box30328_27_gram698_run0 := by decide +kernel

private theorem box30328_27_gram698_run : box30328_27_gram697_left.bind (run row30328Orientation.signs 2 0x82b68650) = box30328_27_gram698_run0 :=
  box30328_27_gram698_run0_eq

private def box30328_27_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram698_run0 0 0 0 7 (141186272924059) false).map Grid.toRows)
private def box30328_27_gram698_left : Option (Grid 12) := box30328_27_gram698_leftRows.map Grid.ofRows
private theorem box30328_27_gram698_left_eq : splitChild? row30328Orientation.signs box30328_27_gram698_run0 0 0 0 7 (141186272924059) false = box30328_27_gram698_left := by decide +kernel

private def box30328_27_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram698_run0 0 0 0 7 (141186272924059) true).map Grid.toRows)
private def box30328_27_gram698_right : Option (Grid 12) := box30328_27_gram698_rightRows.map Grid.ofRows
private theorem box30328_27_gram698_right_eq : splitChild? row30328Orientation.signs box30328_27_gram698_run0 0 0 0 7 (141186272924059) true = box30328_27_gram698_right := by decide +kernel

private def box30328_27_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram698_left.bind (run row30328Orientation.signs 17 0x605353626352605263b853b76587b3878730805282b6867587308052825082303270))).map Grid.toRows)
private def box30328_27_gram699_run0 : Option (Grid 12) := box30328_27_gram699_run0Rows.map Grid.ofRows
private theorem box30328_27_gram699_run0_eq : (box30328_27_gram698_left.bind (run row30328Orientation.signs 17 0x605353626352605263b853b76587b3878730805282b6867587308052825082303270)) = box30328_27_gram699_run0 := by decide +kernel

private theorem box30328_27_gram699_run : box30328_27_gram698_left.bind (run row30328Orientation.signs 17 0x605353626352605263b853b76587b3878730805282b6867587308052825082303270) = box30328_27_gram699_run0 :=
  box30328_27_gram699_run0_eq

def box30328_27_gram699 : Tree 12 := .close 17 0x605353626352605263b853b76587b3878730805282b6867587308052825082303270
private theorem box30328_27_gram699_checked : box30328_27_gram699.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram698_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram699_run (by decide +kernel)

private def box30328_27_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram698_right.bind (run row30328Orientation.signs 24 0x763063b860b8b3878052873082b66072b0528052865082508230b0a782b6b2a672a6a0738073a672a072607232707230))).map Grid.toRows)
private def box30328_27_gram700_run0 : Option (Grid 12) := box30328_27_gram700_run0Rows.map Grid.ofRows
private theorem box30328_27_gram700_run0_eq : (box30328_27_gram698_right.bind (run row30328Orientation.signs 24 0x763063b860b8b3878052873082b66072b0528052865082508230b0a782b6b2a672a6a0738073a672a072607232707230)) = box30328_27_gram700_run0 := by decide +kernel

private theorem box30328_27_gram700_run : box30328_27_gram698_right.bind (run row30328Orientation.signs 24 0x763063b860b8b3878052873082b66072b0528052865082508230b0a782b6b2a672a6a0738073a672a072607232707230) = box30328_27_gram700_run0 :=
  box30328_27_gram700_run0_eq

def box30328_27_gram700 : Tree 12 := .close 24 0x763063b860b8b3878052873082b66072b0528052865082508230b0a782b6b2a672a6a0738073a672a072607232707230
private theorem box30328_27_gram700_checked : box30328_27_gram700.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram698_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram700_run (by decide +kernel)

def box30328_27_gram698 : Tree 12 := .split 2 0x82b68650 0 7 (141186272924059) box30328_27_gram699 box30328_27_gram700
private theorem box30328_27_gram698_checked : box30328_27_gram698.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram697_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram698_run box30328_27_gram698_left_eq box30328_27_gram698_right_eq box30328_27_gram699_checked box30328_27_gram700_checked

private def box30328_27_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram697_right.bind (run row30328Orientation.signs 3 0x82b686506052))).map Grid.toRows)
private def box30328_27_gram701_run0 : Option (Grid 12) := box30328_27_gram701_run0Rows.map Grid.ofRows
private theorem box30328_27_gram701_run0_eq : (box30328_27_gram697_right.bind (run row30328Orientation.signs 3 0x82b686506052)) = box30328_27_gram701_run0 := by decide +kernel

private theorem box30328_27_gram701_run : box30328_27_gram697_right.bind (run row30328Orientation.signs 3 0x82b686506052) = box30328_27_gram701_run0 :=
  box30328_27_gram701_run0_eq

private def box30328_27_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram701_run0 0 0 0 7 (141186272924059) false).map Grid.toRows)
private def box30328_27_gram701_left : Option (Grid 12) := box30328_27_gram701_leftRows.map Grid.ofRows
private theorem box30328_27_gram701_left_eq : splitChild? row30328Orientation.signs box30328_27_gram701_run0 0 0 0 7 (141186272924059) false = box30328_27_gram701_left := by decide +kernel

private def box30328_27_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram701_run0 0 0 0 7 (141186272924059) true).map Grid.toRows)
private def box30328_27_gram701_right : Option (Grid 12) := box30328_27_gram701_rightRows.map Grid.ofRows
private theorem box30328_27_gram701_right_eq : splitChild? row30328Orientation.signs box30328_27_gram701_run0 0 0 0 7 (141186272924059) true = box30328_27_gram701_right := by decide +kernel

private def box30328_27_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram701_left.bind (run row30328Orientation.signs 9 0x763063b8b387867587308052825082303270))).map Grid.toRows)
private def box30328_27_gram702_run0 : Option (Grid 12) := box30328_27_gram702_run0Rows.map Grid.ofRows
private theorem box30328_27_gram702_run0_eq : (box30328_27_gram701_left.bind (run row30328Orientation.signs 9 0x763063b8b387867587308052825082303270)) = box30328_27_gram702_run0 := by decide +kernel

private theorem box30328_27_gram702_run : box30328_27_gram701_left.bind (run row30328Orientation.signs 9 0x763063b8b387867587308052825082303270) = box30328_27_gram702_run0 :=
  box30328_27_gram702_run0_eq

def box30328_27_gram702 : Tree 12 := .close 9 0x763063b8b387867587308052825082303270
private theorem box30328_27_gram702_checked : box30328_27_gram702.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram701_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram702_run (by decide +kernel)

private def box30328_27_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram701_right.bind (run row30328Orientation.signs 18 0x76858730652060b8b052805286508250b0a782b6b2a68273a0738073a672a07232707230))).map Grid.toRows)
private def box30328_27_gram703_run0 : Option (Grid 12) := box30328_27_gram703_run0Rows.map Grid.ofRows
private theorem box30328_27_gram703_run0_eq : (box30328_27_gram701_right.bind (run row30328Orientation.signs 18 0x76858730652060b8b052805286508250b0a782b6b2a68273a0738073a672a07232707230)) = box30328_27_gram703_run0 := by decide +kernel

private theorem box30328_27_gram703_run : box30328_27_gram701_right.bind (run row30328Orientation.signs 18 0x76858730652060b8b052805286508250b0a782b6b2a68273a0738073a672a07232707230) = box30328_27_gram703_run0 :=
  box30328_27_gram703_run0_eq

def box30328_27_gram703 : Tree 12 := .close 18 0x76858730652060b8b052805286508250b0a782b6b2a68273a0738073a672a07232707230
private theorem box30328_27_gram703_checked : box30328_27_gram703.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram701_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram703_run (by decide +kernel)

def box30328_27_gram701 : Tree 12 := .split 3 0x82b686506052 0 7 (141186272924059) box30328_27_gram702 box30328_27_gram703
private theorem box30328_27_gram701_checked : box30328_27_gram701.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram697_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram701_run box30328_27_gram701_left_eq box30328_27_gram701_right_eq box30328_27_gram702_checked box30328_27_gram703_checked

def box30328_27_gram697 : Tree 12 := .split 7 0x80738765605265b7b3a7b2a6ba75 0 5 (141186272924059) box30328_27_gram698 box30328_27_gram701
private theorem box30328_27_gram697_checked : box30328_27_gram697.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram696_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram697_run box30328_27_gram697_left_eq box30328_27_gram697_right_eq box30328_27_gram698_checked box30328_27_gram701_checked

private def box30328_27_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram696_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_27_gram704_run0 : Option (Grid 12) := box30328_27_gram704_run0Rows.map Grid.ofRows
private theorem box30328_27_gram704_run0_eq : (box30328_27_gram696_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_27_gram704_run0 := by decide +kernel

private theorem box30328_27_gram704_run : box30328_27_gram696_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_27_gram704_run0 :=
  box30328_27_gram704_run0_eq

def box30328_27_gram704 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_27_gram704_checked : box30328_27_gram704.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram696_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram704_run (by decide +kernel)

def box30328_27_gram696 : Tree 12 := .split 0 0x0 5 7 (-90521301504966) box30328_27_gram697 box30328_27_gram704
private theorem box30328_27_gram696_checked : box30328_27_gram696.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram695_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram696_run box30328_27_gram696_left_eq box30328_27_gram696_right_eq box30328_27_gram697_checked box30328_27_gram704_checked

private def box30328_27_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram695_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230))).map Grid.toRows)
private def box30328_27_gram705_run0 : Option (Grid 12) := box30328_27_gram705_run0Rows.map Grid.ofRows
private theorem box30328_27_gram705_run0_eq : (box30328_27_gram695_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230)) = box30328_27_gram705_run0 := by decide +kernel

private theorem box30328_27_gram705_run : box30328_27_gram695_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230) = box30328_27_gram705_run0 :=
  box30328_27_gram705_run0_eq

def box30328_27_gram705 : Tree 12 := .close 5 0x723032a7a37232707230
private theorem box30328_27_gram705_checked : box30328_27_gram705.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram695_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram705_run (by decide +kernel)

def box30328_27_gram695 : Tree 12 := .split 0 0x0 0 7 (163777510561230) box30328_27_gram696 box30328_27_gram705
private theorem box30328_27_gram695_checked : box30328_27_gram695.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram694_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram695_run box30328_27_gram695_left_eq box30328_27_gram695_right_eq box30328_27_gram696_checked box30328_27_gram705_checked

private def box30328_27_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram694_right.bind (run row30328Orientation.signs 4 0x70a3a3723270a052))).map Grid.toRows)
private def box30328_27_gram706_run0 : Option (Grid 12) := box30328_27_gram706_run0Rows.map Grid.ofRows
private theorem box30328_27_gram706_run0_eq : (box30328_27_gram694_right.bind (run row30328Orientation.signs 4 0x70a3a3723270a052)) = box30328_27_gram706_run0 := by decide +kernel

private theorem box30328_27_gram706_run : box30328_27_gram694_right.bind (run row30328Orientation.signs 4 0x70a3a3723270a052) = box30328_27_gram706_run0 :=
  box30328_27_gram706_run0_eq

private def box30328_27_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram706_run0 0 0 0 7 (161495593221564) false).map Grid.toRows)
private def box30328_27_gram706_left : Option (Grid 12) := box30328_27_gram706_leftRows.map Grid.ofRows
private theorem box30328_27_gram706_left_eq : splitChild? row30328Orientation.signs box30328_27_gram706_run0 0 0 0 7 (161495593221564) false = box30328_27_gram706_left := by decide +kernel

private def box30328_27_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram706_run0 0 0 0 7 (161495593221564) true).map Grid.toRows)
private def box30328_27_gram706_right : Option (Grid 12) := box30328_27_gram706_rightRows.map Grid.ofRows
private theorem box30328_27_gram706_right_eq : splitChild? row30328Orientation.signs box30328_27_gram706_run0 0 0 0 7 (161495593221564) true = box30328_27_gram706_right := by decide +kernel

private def box30328_27_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram706_left.bind (run row30328Orientation.signs 1 0x3270))).map Grid.toRows)
private def box30328_27_gram707_run0 : Option (Grid 12) := box30328_27_gram707_run0Rows.map Grid.ofRows
private theorem box30328_27_gram707_run0_eq : (box30328_27_gram706_left.bind (run row30328Orientation.signs 1 0x3270)) = box30328_27_gram707_run0 := by decide +kernel

private theorem box30328_27_gram707_run : box30328_27_gram706_left.bind (run row30328Orientation.signs 1 0x3270) = box30328_27_gram707_run0 :=
  box30328_27_gram707_run0_eq

private def box30328_27_gram707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram707_run0 0 0 5 7 (-90521301504966) false).map Grid.toRows)
private def box30328_27_gram707_left : Option (Grid 12) := box30328_27_gram707_leftRows.map Grid.ofRows
private theorem box30328_27_gram707_left_eq : splitChild? row30328Orientation.signs box30328_27_gram707_run0 0 0 5 7 (-90521301504966) false = box30328_27_gram707_left := by decide +kernel

private def box30328_27_gram707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram707_run0 0 0 5 7 (-90521301504966) true).map Grid.toRows)
private def box30328_27_gram707_right : Option (Grid 12) := box30328_27_gram707_rightRows.map Grid.ofRows
private theorem box30328_27_gram707_right_eq : splitChild? row30328Orientation.signs box30328_27_gram707_run0 0 0 5 7 (-90521301504966) true = box30328_27_gram707_right := by decide +kernel

private def box30328_27_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram707_left.bind (run row30328Orientation.signs 11 0x82308073867587656052a8b765b7b3a7b2a6ba758765))).map Grid.toRows)
private def box30328_27_gram708_run0 : Option (Grid 12) := box30328_27_gram708_run0Rows.map Grid.ofRows
private theorem box30328_27_gram708_run0_eq : (box30328_27_gram707_left.bind (run row30328Orientation.signs 11 0x82308073867587656052a8b765b7b3a7b2a6ba758765)) = box30328_27_gram708_run0 := by decide +kernel

private theorem box30328_27_gram708_run : box30328_27_gram707_left.bind (run row30328Orientation.signs 11 0x82308073867587656052a8b765b7b3a7b2a6ba758765) = box30328_27_gram708_run0 :=
  box30328_27_gram708_run0_eq

private def box30328_27_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram708_run0 0 0 0 5 (186368748198401) false).map Grid.toRows)
private def box30328_27_gram708_left : Option (Grid 12) := box30328_27_gram708_leftRows.map Grid.ofRows
private theorem box30328_27_gram708_left_eq : splitChild? row30328Orientation.signs box30328_27_gram708_run0 0 0 0 5 (186368748198401) false = box30328_27_gram708_left := by decide +kernel

private def box30328_27_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram708_run0 0 0 0 5 (186368748198401) true).map Grid.toRows)
private def box30328_27_gram708_right : Option (Grid 12) := box30328_27_gram708_rightRows.map Grid.ofRows
private theorem box30328_27_gram708_right_eq : splitChild? row30328Orientation.signs box30328_27_gram708_run0 0 0 0 5 (186368748198401) true = box30328_27_gram708_right := by decide +kernel

private def box30328_27_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram708_left.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_27_gram709_run0 : Option (Grid 12) := box30328_27_gram709_run0Rows.map Grid.ofRows
private theorem box30328_27_gram709_run0_eq : (box30328_27_gram708_left.bind (run row30328Orientation.signs 1 0x6052)) = box30328_27_gram709_run0 := by decide +kernel

private theorem box30328_27_gram709_run : box30328_27_gram708_left.bind (run row30328Orientation.signs 1 0x6052) = box30328_27_gram709_run0 :=
  box30328_27_gram709_run0_eq

private def box30328_27_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram709_run0 0 0 0 7 (140045314254226) false).map Grid.toRows)
private def box30328_27_gram709_left : Option (Grid 12) := box30328_27_gram709_leftRows.map Grid.ofRows
private theorem box30328_27_gram709_left_eq : splitChild? row30328Orientation.signs box30328_27_gram709_run0 0 0 0 7 (140045314254226) false = box30328_27_gram709_left := by decide +kernel

private def box30328_27_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_27_gram709_run0 0 0 0 7 (140045314254226) true).map Grid.toRows)
private def box30328_27_gram709_right : Option (Grid 12) := box30328_27_gram709_rightRows.map Grid.ofRows
private theorem box30328_27_gram709_right_eq : splitChild? row30328Orientation.signs box30328_27_gram709_run0 0 0 0 7 (140045314254226) true = box30328_27_gram709_right := by decide +kernel

private def box30328_27_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram709_left.bind (run row30328Orientation.signs 22 0x50626587876560738730652063b8b3768673607380528250823063b8b3766370327082b6637272a086703270))).map Grid.toRows)
private def box30328_27_gram710_run0 : Option (Grid 12) := box30328_27_gram710_run0Rows.map Grid.ofRows
private theorem box30328_27_gram710_run0_eq : (box30328_27_gram709_left.bind (run row30328Orientation.signs 22 0x50626587876560738730652063b8b3768673607380528250823063b8b3766370327082b6637272a086703270)) = box30328_27_gram710_run0 := by decide +kernel

private theorem box30328_27_gram710_run : box30328_27_gram709_left.bind (run row30328Orientation.signs 22 0x50626587876560738730652063b8b3768673607380528250823063b8b3766370327082b6637272a086703270) = box30328_27_gram710_run0 :=
  box30328_27_gram710_run0_eq

def box30328_27_gram710 : Tree 12 := .close 22 0x50626587876560738730652063b8b3768673607380528250823063b8b3766370327082b6637272a086703270
private theorem box30328_27_gram710_checked : box30328_27_gram710.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram709_left = true :=
  Tree.checkToFrom_close_eq box30328_27_gram710_run (by decide +kernel)

private def box30328_27_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram709_right.bind (run row30328Orientation.signs 22 0x8073805287a0a860a8508250a83082b6a3728052605286a065a072a0823082b6b2a6a0738073a67232707230))).map Grid.toRows)
private def box30328_27_gram711_run0 : Option (Grid 12) := box30328_27_gram711_run0Rows.map Grid.ofRows
private theorem box30328_27_gram711_run0_eq : (box30328_27_gram709_right.bind (run row30328Orientation.signs 22 0x8073805287a0a860a8508250a83082b6a3728052605286a065a072a0823082b6b2a6a0738073a67232707230)) = box30328_27_gram711_run0 := by decide +kernel

private theorem box30328_27_gram711_run : box30328_27_gram709_right.bind (run row30328Orientation.signs 22 0x8073805287a0a860a8508250a83082b6a3728052605286a065a072a0823082b6b2a6a0738073a67232707230) = box30328_27_gram711_run0 :=
  box30328_27_gram711_run0_eq

def box30328_27_gram711 : Tree 12 := .close 22 0x8073805287a0a860a8508250a83082b6a3728052605286a065a072a0823082b6b2a6a0738073a67232707230
private theorem box30328_27_gram711_checked : box30328_27_gram711.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram709_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram711_run (by decide +kernel)

def box30328_27_gram709 : Tree 12 := .split 1 0x6052 0 7 (140045314254226) box30328_27_gram710 box30328_27_gram711
private theorem box30328_27_gram709_checked : box30328_27_gram709.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram708_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram709_run box30328_27_gram709_left_eq box30328_27_gram709_right_eq box30328_27_gram710_checked box30328_27_gram711_checked

private def box30328_27_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram708_right.bind (run row30328Orientation.signs 32 0x80767685867587658073607370636582605265a082a0a860a8508730a820852063b86587b38782b6a085a87586758765a873a372805265a082a032a0a8508730a8b782b68675a372805232a08250873082b686758073a3728052605232a08250873082b6867587658073a3726372805265a0825082b6867587658073605265a082a032a0a8b78765a372605265a0a052))).map Grid.toRows)
private def box30328_27_gram712_run0 : Option (Grid 12) := box30328_27_gram712_run0Rows.map Grid.ofRows
private theorem box30328_27_gram712_run0_eq : (box30328_27_gram708_right.bind (run row30328Orientation.signs 32 0x80767685867587658073607370636582605265a082a0a860a8508730a820852063b86587b38782b6a085a87586758765a873a372805265a082a032a0a8508730a8b782b68675a372805232a08250873082b686758073a3728052605232a08250873082b6867587658073a3726372805265a0825082b6867587658073605265a082a032a0a8b78765a372605265a0a052)) = box30328_27_gram712_run0 := by decide +kernel

private def box30328_27_gram712_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram712_run0.bind (run row30328Orientation.signs 32 0x80767685867587658073607370636582605265a082a0a860a8508730a820852063b86587b38782b6a085a87586758765a873a372805265a082a032a0a8508730a8b782b68675a372805232a082508730))).map Grid.toRows)
private def box30328_27_gram712_run32 : Option (Grid 12) := box30328_27_gram712_run32Rows.map Grid.ofRows
private theorem box30328_27_gram712_run32_eq : (box30328_27_gram712_run0.bind (run row30328Orientation.signs 32 0x80767685867587658073607370636582605265a082a0a860a8508730a820852063b86587b38782b6a085a87586758765a873a372805265a082a032a0a8508730a8b782b68675a372805232a082508730)) = box30328_27_gram712_run32 := by decide +kernel

private def box30328_27_gram712_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram712_run32.bind (run row30328Orientation.signs 8 0x80767685867587658073607370636582))).map Grid.toRows)
private def box30328_27_gram712_run64 : Option (Grid 12) := box30328_27_gram712_run64Rows.map Grid.ofRows
private theorem box30328_27_gram712_run64_eq : (box30328_27_gram712_run32.bind (run row30328Orientation.signs 8 0x80767685867587658073607370636582)) = box30328_27_gram712_run64 := by decide +kernel

private theorem box30328_27_gram712_run : box30328_27_gram708_right.bind (run row30328Orientation.signs 72 0x80767685867587658073607370636582605265a082a0a860a8508730a820852063b86587b38782b6a085a87586758765a873a372805265a082a032a0a8508730a8b782b68675a372805232a08250873082b686758073a3728052605232a08250873082b6867587658073a3726372805265a0825082b6867587658073605265a082a032a0a8b78765a372605265a0a052) = box30328_27_gram712_run64 :=
  run_from_eq row30328Orientation.signs 32 40 0x80767685867587658073607370636582605265a082a0a860a8508730a820852063b86587b38782b6a085a87586758765a873a372805265a082a032a0a8508730a8b782b68675a372805232a08250873082b686758073a3728052605232a08250873082b6867587658073a3726372805265a0825082b6867587658073605265a082a032a0a8b78765a372605265a0a052 box30328_27_gram712_run0_eq (run_from_eq row30328Orientation.signs 32 8 0x80767685867587658073607370636582605265a082a0a860a8508730a820852063b86587b38782b6a085a87586758765a873a372805265a082a032a0a8508730a8b782b68675a372805232a082508730 box30328_27_gram712_run32_eq (box30328_27_gram712_run64_eq))

def box30328_27_gram712 : Tree 12 := .close 72 0x80767685867587658073607370636582605265a082a0a860a8508730a820852063b86587b38782b6a085a87586758765a873a372805265a082a032a0a8508730a8b782b68675a372805232a08250873082b686758073a3728052605232a08250873082b6867587658073a3726372805265a0825082b6867587658073605265a082a032a0a8b78765a372605265a0a052
private theorem box30328_27_gram712_checked : box30328_27_gram712.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram708_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram712_run (by decide +kernel)

def box30328_27_gram708 : Tree 12 := .split 11 0x82308073867587656052a8b765b7b3a7b2a6ba758765 0 5 (186368748198401) box30328_27_gram709 box30328_27_gram712
private theorem box30328_27_gram708_checked : box30328_27_gram708.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram707_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram708_run box30328_27_gram708_left_eq box30328_27_gram708_right_eq box30328_27_gram709_checked box30328_27_gram712_checked

private def box30328_27_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram707_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_27_gram713_run0 : Option (Grid 12) := box30328_27_gram713_run0Rows.map Grid.ofRows
private theorem box30328_27_gram713_run0_eq : (box30328_27_gram707_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_27_gram713_run0 := by decide +kernel

private theorem box30328_27_gram713_run : box30328_27_gram707_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_27_gram713_run0 :=
  box30328_27_gram713_run0_eq

def box30328_27_gram713 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_27_gram713_checked : box30328_27_gram713.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram707_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram713_run (by decide +kernel)

def box30328_27_gram707 : Tree 12 := .split 1 0x3270 5 7 (-90521301504966) box30328_27_gram708 box30328_27_gram713
private theorem box30328_27_gram707_checked : box30328_27_gram707.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram706_left = true :=
  Tree.checkToFrom_split_eq box30328_27_gram707_run box30328_27_gram707_left_eq box30328_27_gram707_right_eq box30328_27_gram708_checked box30328_27_gram713_checked

private def box30328_27_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_27_gram706_right.bind (run row30328Orientation.signs 8 0xa32032a7a276a07376a2a37232707230))).map Grid.toRows)
private def box30328_27_gram714_run0 : Option (Grid 12) := box30328_27_gram714_run0Rows.map Grid.ofRows
private theorem box30328_27_gram714_run0_eq : (box30328_27_gram706_right.bind (run row30328Orientation.signs 8 0xa32032a7a276a07376a2a37232707230)) = box30328_27_gram714_run0 := by decide +kernel

private theorem box30328_27_gram714_run : box30328_27_gram706_right.bind (run row30328Orientation.signs 8 0xa32032a7a276a07376a2a37232707230) = box30328_27_gram714_run0 :=
  box30328_27_gram714_run0_eq

def box30328_27_gram714 : Tree 12 := .close 8 0xa32032a7a276a07376a2a37232707230
private theorem box30328_27_gram714_checked : box30328_27_gram714.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram706_right = true :=
  Tree.checkToFrom_close_eq box30328_27_gram714_run (by decide +kernel)

def box30328_27_gram706 : Tree 12 := .split 4 0x70a3a3723270a052 0 7 (161495593221564) box30328_27_gram707 box30328_27_gram714
private theorem box30328_27_gram706_checked : box30328_27_gram706.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram694_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram706_run box30328_27_gram706_left_eq box30328_27_gram706_right_eq box30328_27_gram707_checked box30328_27_gram714_checked

def box30328_27_gram694 : Tree 12 := .split 1 0x65a7 0 5 (163777510561230) box30328_27_gram695 box30328_27_gram706
theorem box30328_27_gram694_checked : box30328_27_gram694.checkToFrom row30328Orientation.signs (fun _ => false) box30328_27_gram626_right = true :=
  Tree.checkToFrom_split_eq box30328_27_gram694_run box30328_27_gram694_left_eq box30328_27_gram694_right_eq box30328_27_gram695_checked box30328_27_gram706_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
