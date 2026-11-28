module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box23.Bounds

/-! # Gram checks for row 30328 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_23_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram504_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
private def box30328_23_gram570_run0 : Option (Grid 12) := box30328_23_gram570_run0Rows.map Grid.ofRows
private theorem box30328_23_gram570_run0_eq : (box30328_23_gram504_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_23_gram570_run0 := by decide +kernel

private theorem box30328_23_gram570_run : box30328_23_gram504_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_23_gram570_run0 :=
  box30328_23_gram570_run0_eq

private def box30328_23_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram570_run0 0 0 0 5 (162676291391895) false).map Grid.toRows)
private def box30328_23_gram570_left : Option (Grid 12) := box30328_23_gram570_leftRows.map Grid.ofRows
private theorem box30328_23_gram570_left_eq : splitChild? row30328Orientation.signs box30328_23_gram570_run0 0 0 0 5 (162676291391895) false = box30328_23_gram570_left := by decide +kernel

private def box30328_23_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram570_run0 0 0 0 5 (162676291391895) true).map Grid.toRows)
private def box30328_23_gram570_right : Option (Grid 12) := box30328_23_gram570_rightRows.map Grid.ofRows
private theorem box30328_23_gram570_right_eq : splitChild? row30328Orientation.signs box30328_23_gram570_run0 0 0 0 5 (162676291391895) true = box30328_23_gram570_right := by decide +kernel

private theorem box30328_23_gram571_run : box30328_23_gram570_left.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram570_left :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram570_left

private def box30328_23_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram570_left 0 0 0 7 (162676291391895) false).map Grid.toRows)
private def box30328_23_gram571_left : Option (Grid 12) := box30328_23_gram571_leftRows.map Grid.ofRows
private theorem box30328_23_gram571_left_eq : splitChild? row30328Orientation.signs box30328_23_gram570_left 0 0 0 7 (162676291391895) false = box30328_23_gram571_left := by decide +kernel

private def box30328_23_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram570_left 0 0 0 7 (162676291391895) true).map Grid.toRows)
private def box30328_23_gram571_right : Option (Grid 12) := box30328_23_gram571_rightRows.map Grid.ofRows
private theorem box30328_23_gram571_right_eq : splitChild? row30328Orientation.signs box30328_23_gram570_left 0 0 0 7 (162676291391895) true = box30328_23_gram571_right := by decide +kernel

private theorem box30328_23_gram572_run : box30328_23_gram571_left.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram571_left :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram571_left

private def box30328_23_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram571_left 0 0 5 7 (-86948049968411) false).map Grid.toRows)
private def box30328_23_gram572_left : Option (Grid 12) := box30328_23_gram572_leftRows.map Grid.ofRows
private theorem box30328_23_gram572_left_eq : splitChild? row30328Orientation.signs box30328_23_gram571_left 0 0 5 7 (-86948049968411) false = box30328_23_gram572_left := by decide +kernel

private def box30328_23_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram571_left 0 0 5 7 (-86948049968411) true).map Grid.toRows)
private def box30328_23_gram572_right : Option (Grid 12) := box30328_23_gram572_rightRows.map Grid.ofRows
private theorem box30328_23_gram572_right_eq : splitChild? row30328Orientation.signs box30328_23_gram571_left 0 0 5 7 (-86948049968411) true = box30328_23_gram572_right := by decide +kernel

private def box30328_23_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram572_left.bind (run row30328Orientation.signs 9 0xb2a672a680736052a6b765b7b3a787b5ba75))).map Grid.toRows)
private def box30328_23_gram573_run0 : Option (Grid 12) := box30328_23_gram573_run0Rows.map Grid.ofRows
private theorem box30328_23_gram573_run0_eq : (box30328_23_gram572_left.bind (run row30328Orientation.signs 9 0xb2a672a680736052a6b765b7b3a787b5ba75)) = box30328_23_gram573_run0 := by decide +kernel

private theorem box30328_23_gram573_run : box30328_23_gram572_left.bind (run row30328Orientation.signs 9 0xb2a672a680736052a6b765b7b3a787b5ba75) = box30328_23_gram573_run0 :=
  box30328_23_gram573_run0_eq

private def box30328_23_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram573_run0 0 0 0 5 (139903880076989) false).map Grid.toRows)
private def box30328_23_gram573_left : Option (Grid 12) := box30328_23_gram573_leftRows.map Grid.ofRows
private theorem box30328_23_gram573_left_eq : splitChild? row30328Orientation.signs box30328_23_gram573_run0 0 0 0 5 (139903880076989) false = box30328_23_gram573_left := by decide +kernel

private def box30328_23_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram573_run0 0 0 0 5 (139903880076989) true).map Grid.toRows)
private def box30328_23_gram573_right : Option (Grid 12) := box30328_23_gram573_rightRows.map Grid.ofRows
private theorem box30328_23_gram573_right_eq : splitChild? row30328Orientation.signs box30328_23_gram573_run0 0 0 0 5 (139903880076989) true = box30328_23_gram573_right := by decide +kernel

private def box30328_23_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram573_left.bind (run row30328Orientation.signs 2 0x82b68650))).map Grid.toRows)
private def box30328_23_gram574_run0 : Option (Grid 12) := box30328_23_gram574_run0Rows.map Grid.ofRows
private theorem box30328_23_gram574_run0_eq : (box30328_23_gram573_left.bind (run row30328Orientation.signs 2 0x82b68650)) = box30328_23_gram574_run0 := by decide +kernel

private theorem box30328_23_gram574_run : box30328_23_gram573_left.bind (run row30328Orientation.signs 2 0x82b68650) = box30328_23_gram574_run0 :=
  box30328_23_gram574_run0_eq

private def box30328_23_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram574_run0 0 0 0 7 (139903880076989) false).map Grid.toRows)
private def box30328_23_gram574_left : Option (Grid 12) := box30328_23_gram574_leftRows.map Grid.ofRows
private theorem box30328_23_gram574_left_eq : splitChild? row30328Orientation.signs box30328_23_gram574_run0 0 0 0 7 (139903880076989) false = box30328_23_gram574_left := by decide +kernel

private def box30328_23_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram574_run0 0 0 0 7 (139903880076989) true).map Grid.toRows)
private def box30328_23_gram574_right : Option (Grid 12) := box30328_23_gram574_rightRows.map Grid.ofRows
private theorem box30328_23_gram574_right_eq : splitChild? row30328Orientation.signs box30328_23_gram574_run0 0 0 0 7 (139903880076989) true = box30328_23_gram574_right := by decide +kernel

private def box30328_23_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram574_left.bind (run row30328Orientation.signs 20 0x6520658760736052873063b86587b3878052873082b6867580528250873080526370823063723270))).map Grid.toRows)
private def box30328_23_gram575_run0 : Option (Grid 12) := box30328_23_gram575_run0Rows.map Grid.ofRows
private theorem box30328_23_gram575_run0_eq : (box30328_23_gram574_left.bind (run row30328Orientation.signs 20 0x6520658760736052873063b86587b3878052873082b6867580528250873080526370823063723270)) = box30328_23_gram575_run0 := by decide +kernel

private theorem box30328_23_gram575_run : box30328_23_gram574_left.bind (run row30328Orientation.signs 20 0x6520658760736052873063b86587b3878052873082b6867580528250873080526370823063723270) = box30328_23_gram575_run0 :=
  box30328_23_gram575_run0_eq

def box30328_23_gram575 : Tree 12 := .close 20 0x6520658760736052873063b86587b3878052873082b6867580528250873080526370823063723270
private theorem box30328_23_gram575_checked : box30328_23_gram575.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram574_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram575_run (by decide +kernel)

private def box30328_23_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram574_right.bind (run row30328Orientation.signs 11 0x763063b8b38786758730805282508230807332707230))).map Grid.toRows)
private def box30328_23_gram576_run0 : Option (Grid 12) := box30328_23_gram576_run0Rows.map Grid.ofRows
private theorem box30328_23_gram576_run0_eq : (box30328_23_gram574_right.bind (run row30328Orientation.signs 11 0x763063b8b38786758730805282508230807332707230)) = box30328_23_gram576_run0 := by decide +kernel

private theorem box30328_23_gram576_run : box30328_23_gram574_right.bind (run row30328Orientation.signs 11 0x763063b8b38786758730805282508230807332707230) = box30328_23_gram576_run0 :=
  box30328_23_gram576_run0_eq

def box30328_23_gram576 : Tree 12 := .close 11 0x763063b8b38786758730805282508230807332707230
private theorem box30328_23_gram576_checked : box30328_23_gram576.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram574_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram576_run (by decide +kernel)

def box30328_23_gram574 : Tree 12 := .split 2 0x82b68650 0 7 (139903880076989) box30328_23_gram575 box30328_23_gram576
private theorem box30328_23_gram574_checked : box30328_23_gram574.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram573_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram574_run box30328_23_gram574_left_eq box30328_23_gram574_right_eq box30328_23_gram575_checked box30328_23_gram576_checked

private def box30328_23_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram573_right.bind (run row30328Orientation.signs 3 0x82b686506052))).map Grid.toRows)
private def box30328_23_gram577_run0 : Option (Grid 12) := box30328_23_gram577_run0Rows.map Grid.ofRows
private theorem box30328_23_gram577_run0_eq : (box30328_23_gram573_right.bind (run row30328Orientation.signs 3 0x82b686506052)) = box30328_23_gram577_run0 := by decide +kernel

private theorem box30328_23_gram577_run : box30328_23_gram573_right.bind (run row30328Orientation.signs 3 0x82b686506052) = box30328_23_gram577_run0 :=
  box30328_23_gram577_run0_eq

private def box30328_23_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram577_run0 0 0 0 7 (139903880076989) false).map Grid.toRows)
private def box30328_23_gram577_left : Option (Grid 12) := box30328_23_gram577_leftRows.map Grid.ofRows
private theorem box30328_23_gram577_left_eq : splitChild? row30328Orientation.signs box30328_23_gram577_run0 0 0 0 7 (139903880076989) false = box30328_23_gram577_left := by decide +kernel

private def box30328_23_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram577_run0 0 0 0 7 (139903880076989) true).map Grid.toRows)
private def box30328_23_gram577_right : Option (Grid 12) := box30328_23_gram577_rightRows.map Grid.ofRows
private theorem box30328_23_gram577_right_eq : splitChild? row30328Orientation.signs box30328_23_gram577_run0 0 0 0 7 (139903880076989) true = box30328_23_gram577_right := by decide +kernel

private def box30328_23_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram577_left.bind (run row30328Orientation.signs 8 0x763063b8b38786708730805282303270))).map Grid.toRows)
private def box30328_23_gram578_run0 : Option (Grid 12) := box30328_23_gram578_run0Rows.map Grid.ofRows
private theorem box30328_23_gram578_run0_eq : (box30328_23_gram577_left.bind (run row30328Orientation.signs 8 0x763063b8b38786708730805282303270)) = box30328_23_gram578_run0 := by decide +kernel

private theorem box30328_23_gram578_run : box30328_23_gram577_left.bind (run row30328Orientation.signs 8 0x763063b8b38786708730805282303270) = box30328_23_gram578_run0 :=
  box30328_23_gram578_run0_eq

def box30328_23_gram578 : Tree 12 := .close 8 0x763063b8b38786708730805282303270
private theorem box30328_23_gram578_checked : box30328_23_gram578.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram577_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram578_run (by decide +kernel)

private def box30328_23_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram577_right.bind (run row30328Orientation.signs 18 0x87658730652060b8b0528052865082508230b0a782b6b2a6a0738073a672a07232707230))).map Grid.toRows)
private def box30328_23_gram579_run0 : Option (Grid 12) := box30328_23_gram579_run0Rows.map Grid.ofRows
private theorem box30328_23_gram579_run0_eq : (box30328_23_gram577_right.bind (run row30328Orientation.signs 18 0x87658730652060b8b0528052865082508230b0a782b6b2a6a0738073a672a07232707230)) = box30328_23_gram579_run0 := by decide +kernel

private theorem box30328_23_gram579_run : box30328_23_gram577_right.bind (run row30328Orientation.signs 18 0x87658730652060b8b0528052865082508230b0a782b6b2a6a0738073a672a07232707230) = box30328_23_gram579_run0 :=
  box30328_23_gram579_run0_eq

def box30328_23_gram579 : Tree 12 := .close 18 0x87658730652060b8b0528052865082508230b0a782b6b2a6a0738073a672a07232707230
private theorem box30328_23_gram579_checked : box30328_23_gram579.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram577_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram579_run (by decide +kernel)

def box30328_23_gram577 : Tree 12 := .split 3 0x82b686506052 0 7 (139903880076989) box30328_23_gram578 box30328_23_gram579
private theorem box30328_23_gram577_checked : box30328_23_gram577.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram573_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram577_run box30328_23_gram577_left_eq box30328_23_gram577_right_eq box30328_23_gram578_checked box30328_23_gram579_checked

def box30328_23_gram573 : Tree 12 := .split 9 0xb2a672a680736052a6b765b7b3a787b5ba75 0 5 (139903880076989) box30328_23_gram574 box30328_23_gram577
private theorem box30328_23_gram573_checked : box30328_23_gram573.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram572_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram573_run box30328_23_gram573_left_eq box30328_23_gram573_right_eq box30328_23_gram574_checked box30328_23_gram577_checked

private def box30328_23_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram572_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_23_gram580_run0 : Option (Grid 12) := box30328_23_gram580_run0Rows.map Grid.ofRows
private theorem box30328_23_gram580_run0_eq : (box30328_23_gram572_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_23_gram580_run0 := by decide +kernel

private theorem box30328_23_gram580_run : box30328_23_gram572_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_23_gram580_run0 :=
  box30328_23_gram580_run0_eq

def box30328_23_gram580 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_23_gram580_checked : box30328_23_gram580.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram572_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram580_run (by decide +kernel)

def box30328_23_gram572 : Tree 12 := .split 0 0x0 5 7 (-86948049968411) box30328_23_gram573 box30328_23_gram580
private theorem box30328_23_gram572_checked : box30328_23_gram572.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram571_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram572_run box30328_23_gram572_left_eq box30328_23_gram572_right_eq box30328_23_gram573_checked box30328_23_gram580_checked

private def box30328_23_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram571_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230))).map Grid.toRows)
private def box30328_23_gram581_run0 : Option (Grid 12) := box30328_23_gram581_run0Rows.map Grid.ofRows
private theorem box30328_23_gram581_run0_eq : (box30328_23_gram571_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230)) = box30328_23_gram581_run0 := by decide +kernel

private theorem box30328_23_gram581_run : box30328_23_gram571_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230) = box30328_23_gram581_run0 :=
  box30328_23_gram581_run0_eq

def box30328_23_gram581 : Tree 12 := .close 7 0x723032a772a6a672a37232707230
private theorem box30328_23_gram581_checked : box30328_23_gram581.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram571_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram581_run (by decide +kernel)

def box30328_23_gram571 : Tree 12 := .split 0 0x0 0 7 (162676291391895) box30328_23_gram572 box30328_23_gram581
private theorem box30328_23_gram571_checked : box30328_23_gram571.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram570_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram571_run box30328_23_gram571_left_eq box30328_23_gram571_right_eq box30328_23_gram572_checked box30328_23_gram581_checked

private def box30328_23_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram570_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_23_gram582_run0 : Option (Grid 12) := box30328_23_gram582_run0Rows.map Grid.ofRows
private theorem box30328_23_gram582_run0_eq : (box30328_23_gram570_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_23_gram582_run0 := by decide +kernel

private theorem box30328_23_gram582_run : box30328_23_gram570_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_23_gram582_run0 :=
  box30328_23_gram582_run0_eq

private def box30328_23_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram582_run0 0 0 0 7 (162676291391895) false).map Grid.toRows)
private def box30328_23_gram582_left : Option (Grid 12) := box30328_23_gram582_leftRows.map Grid.ofRows
private theorem box30328_23_gram582_left_eq : splitChild? row30328Orientation.signs box30328_23_gram582_run0 0 0 0 7 (162676291391895) false = box30328_23_gram582_left := by decide +kernel

private def box30328_23_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram582_run0 0 0 0 7 (162676291391895) true).map Grid.toRows)
private def box30328_23_gram582_right : Option (Grid 12) := box30328_23_gram582_rightRows.map Grid.ofRows
private theorem box30328_23_gram582_right_eq : splitChild? row30328Orientation.signs box30328_23_gram582_run0 0 0 0 7 (162676291391895) true = box30328_23_gram582_right := by decide +kernel

private theorem box30328_23_gram583_run : box30328_23_gram582_left.bind (run row30328Orientation.signs 0 0x0) = box30328_23_gram582_left :=
  run_from_zero row30328Orientation.signs 0 box30328_23_gram582_left

private def box30328_23_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram582_left 0 0 5 7 (-86948049968411) false).map Grid.toRows)
private def box30328_23_gram583_left : Option (Grid 12) := box30328_23_gram583_leftRows.map Grid.ofRows
private theorem box30328_23_gram583_left_eq : splitChild? row30328Orientation.signs box30328_23_gram582_left 0 0 5 7 (-86948049968411) false = box30328_23_gram583_left := by decide +kernel

private def box30328_23_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram582_left 0 0 5 7 (-86948049968411) true).map Grid.toRows)
private def box30328_23_gram583_right : Option (Grid 12) := box30328_23_gram583_rightRows.map Grid.ofRows
private theorem box30328_23_gram583_right_eq : splitChild? row30328Orientation.signs box30328_23_gram582_left 0 0 5 7 (-86948049968411) true = box30328_23_gram583_right := by decide +kernel

private def box30328_23_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram583_left.bind (run row30328Orientation.signs 10 0x3270b2a672a686756052a6b765b7b3a787b5ba75))).map Grid.toRows)
private def box30328_23_gram584_run0 : Option (Grid 12) := box30328_23_gram584_run0Rows.map Grid.ofRows
private theorem box30328_23_gram584_run0_eq : (box30328_23_gram583_left.bind (run row30328Orientation.signs 10 0x3270b2a672a686756052a6b765b7b3a787b5ba75)) = box30328_23_gram584_run0 := by decide +kernel

private theorem box30328_23_gram584_run : box30328_23_gram583_left.bind (run row30328Orientation.signs 10 0x3270b2a672a686756052a6b765b7b3a787b5ba75) = box30328_23_gram584_run0 :=
  box30328_23_gram584_run0_eq

private def box30328_23_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram584_run0 0 0 0 5 (185448702706801) false).map Grid.toRows)
private def box30328_23_gram584_left : Option (Grid 12) := box30328_23_gram584_leftRows.map Grid.ofRows
private theorem box30328_23_gram584_left_eq : splitChild? row30328Orientation.signs box30328_23_gram584_run0 0 0 0 5 (185448702706801) false = box30328_23_gram584_left := by decide +kernel

private def box30328_23_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram584_run0 0 0 0 5 (185448702706801) true).map Grid.toRows)
private def box30328_23_gram584_right : Option (Grid 12) := box30328_23_gram584_rightRows.map Grid.ofRows
private theorem box30328_23_gram584_right_eq : splitChild? row30328Orientation.signs box30328_23_gram584_run0 0 0 0 5 (185448702706801) true = box30328_23_gram584_right := by decide +kernel

private def box30328_23_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram584_left.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_23_gram585_run0 : Option (Grid 12) := box30328_23_gram585_run0Rows.map Grid.ofRows
private theorem box30328_23_gram585_run0_eq : (box30328_23_gram584_left.bind (run row30328Orientation.signs 1 0x6052)) = box30328_23_gram585_run0 := by decide +kernel

private theorem box30328_23_gram585_run : box30328_23_gram584_left.bind (run row30328Orientation.signs 1 0x6052) = box30328_23_gram585_run0 :=
  box30328_23_gram585_run0_eq

private def box30328_23_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram585_run0 0 0 0 7 (139903880076989) false).map Grid.toRows)
private def box30328_23_gram585_left : Option (Grid 12) := box30328_23_gram585_leftRows.map Grid.ofRows
private theorem box30328_23_gram585_left_eq : splitChild? row30328Orientation.signs box30328_23_gram585_run0 0 0 0 7 (139903880076989) false = box30328_23_gram585_left := by decide +kernel

private def box30328_23_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_23_gram585_run0 0 0 0 7 (139903880076989) true).map Grid.toRows)
private def box30328_23_gram585_right : Option (Grid 12) := box30328_23_gram585_rightRows.map Grid.ofRows
private theorem box30328_23_gram585_right_eq : splitChild? row30328Orientation.signs box30328_23_gram585_run0 0 0 0 7 (139903880076989) true = box30328_23_gram585_right := by decide +kernel

private def box30328_23_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram585_left.bind (run row30328Orientation.signs 17 0x763063b8b3768675605263707630652063b8b3768673607363b8b376637063723270))).map Grid.toRows)
private def box30328_23_gram586_run0 : Option (Grid 12) := box30328_23_gram586_run0Rows.map Grid.ofRows
private theorem box30328_23_gram586_run0_eq : (box30328_23_gram585_left.bind (run row30328Orientation.signs 17 0x763063b8b3768675605263707630652063b8b3768673607363b8b376637063723270)) = box30328_23_gram586_run0 := by decide +kernel

private theorem box30328_23_gram586_run : box30328_23_gram585_left.bind (run row30328Orientation.signs 17 0x763063b8b3768675605263707630652063b8b3768673607363b8b376637063723270) = box30328_23_gram586_run0 :=
  box30328_23_gram586_run0_eq

def box30328_23_gram586 : Tree 12 := .close 17 0x763063b8b3768675605263707630652063b8b3768673607363b8b376637063723270
private theorem box30328_23_gram586_checked : box30328_23_gram586.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram585_left = true :=
  Tree.checkToFrom_close_eq box30328_23_gram586_run (by decide +kernel)

private def box30328_23_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram585_right.bind (run row30328Orientation.signs 21 0x8073805287a0a860a850a83082b68675a3728052605265a08250823082b6b2a6a0738073a67232707230))).map Grid.toRows)
private def box30328_23_gram587_run0 : Option (Grid 12) := box30328_23_gram587_run0Rows.map Grid.ofRows
private theorem box30328_23_gram587_run0_eq : (box30328_23_gram585_right.bind (run row30328Orientation.signs 21 0x8073805287a0a860a850a83082b68675a3728052605265a08250823082b6b2a6a0738073a67232707230)) = box30328_23_gram587_run0 := by decide +kernel

private theorem box30328_23_gram587_run : box30328_23_gram585_right.bind (run row30328Orientation.signs 21 0x8073805287a0a860a850a83082b68675a3728052605265a08250823082b6b2a6a0738073a67232707230) = box30328_23_gram587_run0 :=
  box30328_23_gram587_run0_eq

def box30328_23_gram587 : Tree 12 := .close 21 0x8073805287a0a860a850a83082b68675a3728052605265a08250823082b6b2a6a0738073a67232707230
private theorem box30328_23_gram587_checked : box30328_23_gram587.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram585_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram587_run (by decide +kernel)

def box30328_23_gram585 : Tree 12 := .split 1 0x6052 0 7 (139903880076989) box30328_23_gram586 box30328_23_gram587
private theorem box30328_23_gram585_checked : box30328_23_gram585.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram584_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram585_run box30328_23_gram585_left_eq box30328_23_gram585_right_eq box30328_23_gram586_checked box30328_23_gram587_checked

private def box30328_23_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram584_right.bind (run row30328Orientation.signs 32 0x7653538263725362653253a082a032a0531063b8a3b76587b38782b6a085a8758675a8733180a85081508730a3b7b38780528250873082b68675807380528250873082b68675876580528250873082b686758073805265a082508730876580738052605265a0825082b68675876580738052605265a0825082b6867587658073605265a082a08230a8b787658073605265a08765605265a0a052))).map Grid.toRows)
private def box30328_23_gram588_run0 : Option (Grid 12) := box30328_23_gram588_run0Rows.map Grid.ofRows
private theorem box30328_23_gram588_run0_eq : (box30328_23_gram584_right.bind (run row30328Orientation.signs 32 0x7653538263725362653253a082a032a0531063b8a3b76587b38782b6a085a8758675a8733180a85081508730a3b7b38780528250873082b68675807380528250873082b68675876580528250873082b686758073805265a082508730876580738052605265a0825082b68675876580738052605265a0825082b6867587658073605265a082a08230a8b787658073605265a08765605265a0a052)) = box30328_23_gram588_run0 := by decide +kernel

private def box30328_23_gram588_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram588_run0.bind (run row30328Orientation.signs 32 0x7653538263725362653253a082a032a0531063b8a3b76587b38782b6a085a8758675a8733180a85081508730a3b7b38780528250873082b68675807380528250873082b68675876580528250873082b686758073805265a08250))).map Grid.toRows)
private def box30328_23_gram588_run32 : Option (Grid 12) := box30328_23_gram588_run32Rows.map Grid.ofRows
private theorem box30328_23_gram588_run32_eq : (box30328_23_gram588_run0.bind (run row30328Orientation.signs 32 0x7653538263725362653253a082a032a0531063b8a3b76587b38782b6a085a8758675a8733180a85081508730a3b7b38780528250873082b68675807380528250873082b68675876580528250873082b686758073805265a08250)) = box30328_23_gram588_run32 := by decide +kernel

private def box30328_23_gram588_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram588_run32.bind (run row30328Orientation.signs 13 0x7653538263725362653253a082a032a0531063b8a3b76587b387))).map Grid.toRows)
private def box30328_23_gram588_run64 : Option (Grid 12) := box30328_23_gram588_run64Rows.map Grid.ofRows
private theorem box30328_23_gram588_run64_eq : (box30328_23_gram588_run32.bind (run row30328Orientation.signs 13 0x7653538263725362653253a082a032a0531063b8a3b76587b387)) = box30328_23_gram588_run64 := by decide +kernel

private theorem box30328_23_gram588_run : box30328_23_gram584_right.bind (run row30328Orientation.signs 77 0x7653538263725362653253a082a032a0531063b8a3b76587b38782b6a085a8758675a8733180a85081508730a3b7b38780528250873082b68675807380528250873082b68675876580528250873082b686758073805265a082508730876580738052605265a0825082b68675876580738052605265a0825082b6867587658073605265a082a08230a8b787658073605265a08765605265a0a052) = box30328_23_gram588_run64 :=
  run_from_eq row30328Orientation.signs 32 45 0x7653538263725362653253a082a032a0531063b8a3b76587b38782b6a085a8758675a8733180a85081508730a3b7b38780528250873082b68675807380528250873082b68675876580528250873082b686758073805265a082508730876580738052605265a0825082b68675876580738052605265a0825082b6867587658073605265a082a08230a8b787658073605265a08765605265a0a052 box30328_23_gram588_run0_eq (run_from_eq row30328Orientation.signs 32 13 0x7653538263725362653253a082a032a0531063b8a3b76587b38782b6a085a8758675a8733180a85081508730a3b7b38780528250873082b68675807380528250873082b68675876580528250873082b686758073805265a08250 box30328_23_gram588_run32_eq (box30328_23_gram588_run64_eq))

def box30328_23_gram588 : Tree 12 := .close 77 0x7653538263725362653253a082a032a0531063b8a3b76587b38782b6a085a8758675a8733180a85081508730a3b7b38780528250873082b68675807380528250873082b68675876580528250873082b686758073805265a082508730876580738052605265a0825082b68675876580738052605265a0825082b6867587658073605265a082a08230a8b787658073605265a08765605265a0a052
private theorem box30328_23_gram588_checked : box30328_23_gram588.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram584_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram588_run (by decide +kernel)

def box30328_23_gram584 : Tree 12 := .split 10 0x3270b2a672a686756052a6b765b7b3a787b5ba75 0 5 (185448702706801) box30328_23_gram585 box30328_23_gram588
private theorem box30328_23_gram584_checked : box30328_23_gram584.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram583_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram584_run box30328_23_gram584_left_eq box30328_23_gram584_right_eq box30328_23_gram585_checked box30328_23_gram588_checked

private def box30328_23_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram583_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_23_gram589_run0 : Option (Grid 12) := box30328_23_gram589_run0Rows.map Grid.ofRows
private theorem box30328_23_gram589_run0_eq : (box30328_23_gram583_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_23_gram589_run0 := by decide +kernel

private theorem box30328_23_gram589_run : box30328_23_gram583_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_23_gram589_run0 :=
  box30328_23_gram589_run0_eq

def box30328_23_gram589 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_23_gram589_checked : box30328_23_gram589.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram583_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram589_run (by decide +kernel)

def box30328_23_gram583 : Tree 12 := .split 0 0x0 5 7 (-86948049968411) box30328_23_gram584 box30328_23_gram589
private theorem box30328_23_gram583_checked : box30328_23_gram583.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram582_left = true :=
  Tree.checkToFrom_split_eq box30328_23_gram583_run box30328_23_gram583_left_eq box30328_23_gram583_right_eq box30328_23_gram584_checked box30328_23_gram589_checked

private def box30328_23_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_23_gram582_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230))).map Grid.toRows)
private def box30328_23_gram590_run0 : Option (Grid 12) := box30328_23_gram590_run0Rows.map Grid.ofRows
private theorem box30328_23_gram590_run0_eq : (box30328_23_gram582_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230)) = box30328_23_gram590_run0 := by decide +kernel

private theorem box30328_23_gram590_run : box30328_23_gram582_right.bind (run row30328Orientation.signs 7 0x723032a772a6a672a37232707230) = box30328_23_gram590_run0 :=
  box30328_23_gram590_run0_eq

def box30328_23_gram590 : Tree 12 := .close 7 0x723032a772a6a672a37232707230
private theorem box30328_23_gram590_checked : box30328_23_gram590.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram582_right = true :=
  Tree.checkToFrom_close_eq box30328_23_gram590_run (by decide +kernel)

def box30328_23_gram582 : Tree 12 := .split 1 0xa052 0 7 (162676291391895) box30328_23_gram583 box30328_23_gram590
private theorem box30328_23_gram582_checked : box30328_23_gram582.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram570_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram582_run box30328_23_gram582_left_eq box30328_23_gram582_right_eq box30328_23_gram583_checked box30328_23_gram590_checked

def box30328_23_gram570 : Tree 12 := .split 1 0x65a7 0 5 (162676291391895) box30328_23_gram571 box30328_23_gram582
theorem box30328_23_gram570_checked : box30328_23_gram570.checkToFrom row30328Orientation.signs (fun _ => false) box30328_23_gram504_right = true :=
  Tree.checkToFrom_split_eq box30328_23_gram570_run box30328_23_gram570_left_eq box30328_23_gram570_right_eq box30328_23_gram571_checked box30328_23_gram582_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
