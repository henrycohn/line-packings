module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_2_gram569_run : box17503_2_gram568_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram568_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram568_left

private def box17503_2_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram568_left 0 0 8 10 (-118038431887948) false).map Grid.toRows)
private def box17503_2_gram569_left : Option (Grid 11) := box17503_2_gram569_leftRows.map Grid.ofRows
private theorem box17503_2_gram569_left_eq : splitChild? row17503Orientation.signs box17503_2_gram568_left 0 0 8 10 (-118038431887948) false = box17503_2_gram569_left := by decide +kernel

private def box17503_2_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram568_left 0 0 8 10 (-118038431887948) true).map Grid.toRows)
private def box17503_2_gram569_right : Option (Grid 11) := box17503_2_gram569_rightRows.map Grid.ofRows
private theorem box17503_2_gram569_right_eq : splitChild? row17503Orientation.signs box17503_2_gram568_left 0 0 8 10 (-118038431887948) true = box17503_2_gram569_right := by decide +kernel

private def box17503_2_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram569_left.bind (run row17503Orientation.signs 4 0x91a882a5a28591a4))).map Grid.toRows)
private def box17503_2_gram570_run0 : Option (Grid 11) := box17503_2_gram570_run0Rows.map Grid.ofRows
private theorem box17503_2_gram570_run0_eq : (box17503_2_gram569_left.bind (run row17503Orientation.signs 4 0x91a882a5a28591a4)) = box17503_2_gram570_run0 := by decide +kernel

private theorem box17503_2_gram570_run : box17503_2_gram569_left.bind (run row17503Orientation.signs 4 0x91a882a5a28591a4) = box17503_2_gram570_run0 :=
  box17503_2_gram570_run0_eq

private def box17503_2_gram570_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram570_run0 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram570_left : Option (Grid 11) := box17503_2_gram570_leftRows.map Grid.ofRows
private theorem box17503_2_gram570_left_eq : splitChild? row17503Orientation.signs box17503_2_gram570_run0 0 0 1 8 (120579426961502) false = box17503_2_gram570_left := by decide +kernel

private def box17503_2_gram570_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram570_run0 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram570_right : Option (Grid 11) := box17503_2_gram570_rightRows.map Grid.ofRows
private theorem box17503_2_gram570_right_eq : splitChild? row17503Orientation.signs box17503_2_gram570_run0 0 0 1 8 (120579426961502) true = box17503_2_gram570_right := by decide +kernel

private def box17503_2_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram570_left.bind (run row17503Orientation.signs 6 0x4081903191a4a98193818031))).map Grid.toRows)
private def box17503_2_gram571_run0 : Option (Grid 11) := box17503_2_gram571_run0Rows.map Grid.ofRows
private theorem box17503_2_gram571_run0_eq : (box17503_2_gram570_left.bind (run row17503Orientation.signs 6 0x4081903191a4a98193818031)) = box17503_2_gram571_run0 := by decide +kernel

private theorem box17503_2_gram571_run : box17503_2_gram570_left.bind (run row17503Orientation.signs 6 0x4081903191a4a98193818031) = box17503_2_gram571_run0 :=
  box17503_2_gram571_run0_eq

private def box17503_2_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram571_run0 0 0 1 10 (156772880508141) false).map Grid.toRows)
private def box17503_2_gram571_left : Option (Grid 11) := box17503_2_gram571_leftRows.map Grid.ofRows
private theorem box17503_2_gram571_left_eq : splitChild? row17503Orientation.signs box17503_2_gram571_run0 0 0 1 10 (156772880508141) false = box17503_2_gram571_left := by decide +kernel

private def box17503_2_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram571_run0 0 0 1 10 (156772880508141) true).map Grid.toRows)
private def box17503_2_gram571_right : Option (Grid 11) := box17503_2_gram571_rightRows.map Grid.ofRows
private theorem box17503_2_gram571_right_eq : splitChild? row17503Orientation.signs box17503_2_gram571_run0 0 0 1 10 (156772880508141) true = box17503_2_gram571_right := by decide +kernel

private def box17503_2_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram571_left.bind (run row17503Orientation.signs 8 0x51a4504354a1a981438153a851a851a484a1a371))).map Grid.toRows)
private def box17503_2_gram572_run0 : Option (Grid 11) := box17503_2_gram572_run0Rows.map Grid.ofRows
private theorem box17503_2_gram572_run0_eq : (box17503_2_gram571_left.bind (run row17503Orientation.signs 8 0x51a4504354a1a981438153a851a851a484a1a371)) = box17503_2_gram572_run0 := by decide +kernel

private def box17503_2_gram572_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram572_run0.bind (run row17503Orientation.signs 2 0x51a45043))).map Grid.toRows)
private def box17503_2_gram572_run8 : Option (Grid 11) := box17503_2_gram572_run8Rows.map Grid.ofRows
private theorem box17503_2_gram572_run8_eq : (box17503_2_gram572_run0.bind (run row17503Orientation.signs 2 0x51a45043)) = box17503_2_gram572_run8 := by decide +kernel

private theorem box17503_2_gram572_run : box17503_2_gram571_left.bind (run row17503Orientation.signs 10 0x51a4504354a1a981438153a851a851a484a1a371) = box17503_2_gram572_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x51a4504354a1a981438153a851a851a484a1a371 box17503_2_gram572_run0_eq (box17503_2_gram572_run8_eq)

private def box17503_2_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram572_run8 0 0 8 10 (-130949914761346) false).map Grid.toRows)
private def box17503_2_gram572_left : Option (Grid 11) := box17503_2_gram572_leftRows.map Grid.ofRows
private theorem box17503_2_gram572_left_eq : splitChild? row17503Orientation.signs box17503_2_gram572_run8 0 0 8 10 (-130949914761346) false = box17503_2_gram572_left := by decide +kernel

private def box17503_2_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram572_run8 0 0 8 10 (-130949914761346) true).map Grid.toRows)
private def box17503_2_gram572_right : Option (Grid 11) := box17503_2_gram572_rightRows.map Grid.ofRows
private theorem box17503_2_gram572_right_eq : splitChild? row17503Orientation.signs box17503_2_gram572_run8 0 0 8 10 (-130949914761346) true = box17503_2_gram572_right := by decide +kernel

private def box17503_2_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram572_left.bind (run row17503Orientation.signs 8 0xa932a92191802130321032a921a9a2859052a981938192818231a321321091a4954392a1a98193813281218053a891a850a882a5a285))).map Grid.toRows)
private def box17503_2_gram573_run0 : Option (Grid 11) := box17503_2_gram573_run0Rows.map Grid.ofRows
private theorem box17503_2_gram573_run0_eq : (box17503_2_gram572_left.bind (run row17503Orientation.signs 8 0xa932a92191802130321032a921a9a2859052a981938192818231a321321091a4954392a1a98193813281218053a891a850a882a5a285)) = box17503_2_gram573_run0 := by decide +kernel

private def box17503_2_gram573_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram573_run0.bind (run row17503Orientation.signs 8 0xa932a92191802130321032a921a9a2859052a981938192818231a321321091a4954392a1a981))).map Grid.toRows)
private def box17503_2_gram573_run8 : Option (Grid 11) := box17503_2_gram573_run8Rows.map Grid.ofRows
private theorem box17503_2_gram573_run8_eq : (box17503_2_gram573_run0.bind (run row17503Orientation.signs 8 0xa932a92191802130321032a921a9a2859052a981938192818231a321321091a4954392a1a981)) = box17503_2_gram573_run8 := by decide +kernel

private def box17503_2_gram573_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram573_run8.bind (run row17503Orientation.signs 8 0xa932a92191802130321032a921a9a2859052a9819381))).map Grid.toRows)
private def box17503_2_gram573_run16 : Option (Grid 11) := box17503_2_gram573_run16Rows.map Grid.ofRows
private theorem box17503_2_gram573_run16_eq : (box17503_2_gram573_run8.bind (run row17503Orientation.signs 8 0xa932a92191802130321032a921a9a2859052a9819381)) = box17503_2_gram573_run16 := by decide +kernel

private def box17503_2_gram573_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram573_run16.bind (run row17503Orientation.signs 3 0xa932a9219180))).map Grid.toRows)
private def box17503_2_gram573_run24 : Option (Grid 11) := box17503_2_gram573_run24Rows.map Grid.ofRows
private theorem box17503_2_gram573_run24_eq : (box17503_2_gram573_run16.bind (run row17503Orientation.signs 3 0xa932a9219180)) = box17503_2_gram573_run24 := by decide +kernel

private theorem box17503_2_gram573_run : box17503_2_gram572_left.bind (run row17503Orientation.signs 27 0xa932a92191802130321032a921a9a2859052a981938192818231a321321091a4954392a1a98193813281218053a891a850a882a5a285) = box17503_2_gram573_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa932a92191802130321032a921a9a2859052a981938192818231a321321091a4954392a1a98193813281218053a891a850a882a5a285 box17503_2_gram573_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa932a92191802130321032a921a9a2859052a981938192818231a321321091a4954392a1a981 box17503_2_gram573_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa932a92191802130321032a921a9a2859052a9819381 box17503_2_gram573_run16_eq (box17503_2_gram573_run24_eq)))

def box17503_2_gram573 : Tree 11 := .close 27 0xa932a92191802130321032a921a9a2859052a981938192818231a321321091a4954392a1a98193813281218053a891a850a882a5a285
private theorem box17503_2_gram573_checked : box17503_2_gram573.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram572_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram573_run (by decide +kernel)

private def box17503_2_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram572_right.bind (run row17503Orientation.signs 8 0x9062908160818690619491a28692905292a12180642091a8a2859543908182a04280612060524281a25142512180215050a8a081a04154a1408151a884a1))).map Grid.toRows)
private def box17503_2_gram574_run0 : Option (Grid 11) := box17503_2_gram574_run0Rows.map Grid.ofRows
private theorem box17503_2_gram574_run0_eq : (box17503_2_gram572_right.bind (run row17503Orientation.signs 8 0x9062908160818690619491a28692905292a12180642091a8a2859543908182a04280612060524281a25142512180215050a8a081a04154a1408151a884a1)) = box17503_2_gram574_run0 := by decide +kernel

private def box17503_2_gram574_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram574_run0.bind (run row17503Orientation.signs 8 0x9062908160818690619491a28692905292a12180642091a8a2859543908182a04280612060524281a25142512180))).map Grid.toRows)
private def box17503_2_gram574_run8 : Option (Grid 11) := box17503_2_gram574_run8Rows.map Grid.ofRows
private theorem box17503_2_gram574_run8_eq : (box17503_2_gram574_run0.bind (run row17503Orientation.signs 8 0x9062908160818690619491a28692905292a12180642091a8a2859543908182a04280612060524281a25142512180)) = box17503_2_gram574_run8 := by decide +kernel

private def box17503_2_gram574_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram574_run8.bind (run row17503Orientation.signs 8 0x9062908160818690619491a28692905292a12180642091a8a28595439081))).map Grid.toRows)
private def box17503_2_gram574_run16 : Option (Grid 11) := box17503_2_gram574_run16Rows.map Grid.ofRows
private theorem box17503_2_gram574_run16_eq : (box17503_2_gram574_run8.bind (run row17503Orientation.signs 8 0x9062908160818690619491a28692905292a12180642091a8a28595439081)) = box17503_2_gram574_run16 := by decide +kernel

private def box17503_2_gram574_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram574_run16.bind (run row17503Orientation.signs 7 0x9062908160818690619491a28692))).map Grid.toRows)
private def box17503_2_gram574_run24 : Option (Grid 11) := box17503_2_gram574_run24Rows.map Grid.ofRows
private theorem box17503_2_gram574_run24_eq : (box17503_2_gram574_run16.bind (run row17503Orientation.signs 7 0x9062908160818690619491a28692)) = box17503_2_gram574_run24 := by decide +kernel

private theorem box17503_2_gram574_run : box17503_2_gram572_right.bind (run row17503Orientation.signs 31 0x9062908160818690619491a28692905292a12180642091a8a2859543908182a04280612060524281a25142512180215050a8a081a04154a1408151a884a1) = box17503_2_gram574_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x9062908160818690619491a28692905292a12180642091a8a2859543908182a04280612060524281a25142512180215050a8a081a04154a1408151a884a1 box17503_2_gram574_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x9062908160818690619491a28692905292a12180642091a8a2859543908182a04280612060524281a25142512180 box17503_2_gram574_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x9062908160818690619491a28692905292a12180642091a8a28595439081 box17503_2_gram574_run16_eq (box17503_2_gram574_run24_eq)))

def box17503_2_gram574 : Tree 11 := .close 31 0x9062908160818690619491a28692905292a12180642091a8a2859543908182a04280612060524281a25142512180215050a8a081a04154a1408151a884a1
private theorem box17503_2_gram574_checked : box17503_2_gram574.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram572_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram574_run (by decide +kernel)

def box17503_2_gram572 : Tree 11 := .split 10 0x51a4504354a1a981438153a851a851a484a1a371 8 10 (-130949914761346) box17503_2_gram573 box17503_2_gram574
private theorem box17503_2_gram572_checked : box17503_2_gram572.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram571_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram572_run box17503_2_gram572_left_eq box17503_2_gram572_right_eq box17503_2_gram573_checked box17503_2_gram574_checked

private def box17503_2_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram571_right.bind (run row17503Orientation.signs 8 0x91a454a1a98153a891a451a4a981438184a1a081a371))).map Grid.toRows)
private def box17503_2_gram575_run0 : Option (Grid 11) := box17503_2_gram575_run0Rows.map Grid.ofRows
private theorem box17503_2_gram575_run0_eq : (box17503_2_gram571_right.bind (run row17503Orientation.signs 8 0x91a454a1a98153a891a451a4a981438184a1a081a371)) = box17503_2_gram575_run0 := by decide +kernel

private def box17503_2_gram575_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram575_run0.bind (run row17503Orientation.signs 3 0x91a454a1a981))).map Grid.toRows)
private def box17503_2_gram575_run8 : Option (Grid 11) := box17503_2_gram575_run8Rows.map Grid.ofRows
private theorem box17503_2_gram575_run8_eq : (box17503_2_gram575_run0.bind (run row17503Orientation.signs 3 0x91a454a1a981)) = box17503_2_gram575_run8 := by decide +kernel

private theorem box17503_2_gram575_run : box17503_2_gram571_right.bind (run row17503Orientation.signs 11 0x91a454a1a98153a891a451a4a981438184a1a081a371) = box17503_2_gram575_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x91a454a1a98153a891a451a4a981438184a1a081a371 box17503_2_gram575_run0_eq (box17503_2_gram575_run8_eq)

private def box17503_2_gram575_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram575_run8 0 0 8 10 (-130949914761346) false).map Grid.toRows)
private def box17503_2_gram575_left : Option (Grid 11) := box17503_2_gram575_leftRows.map Grid.ofRows
private theorem box17503_2_gram575_left_eq : splitChild? row17503Orientation.signs box17503_2_gram575_run8 0 0 8 10 (-130949914761346) false = box17503_2_gram575_left := by decide +kernel

private def box17503_2_gram575_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram575_run8 0 0 8 10 (-130949914761346) true).map Grid.toRows)
private def box17503_2_gram575_right : Option (Grid 11) := box17503_2_gram575_rightRows.map Grid.ofRows
private theorem box17503_2_gram575_right_eq : splitChild? row17503Orientation.signs box17503_2_gram575_run8 0 0 8 10 (-130949914761346) true = box17503_2_gram575_right := by decide +kernel

private def box17503_2_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram575_left.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a94182313210218091a882a5))).map Grid.toRows)
private def box17503_2_gram576_run0 : Option (Grid 11) := box17503_2_gram576_run0Rows.map Grid.ofRows
private theorem box17503_2_gram576_run0_eq : (box17503_2_gram575_left.bind (run row17503Orientation.signs 8 0x321032a921a9a28591a49381a94182313210218091a882a5)) = box17503_2_gram576_run0 := by decide +kernel

private def box17503_2_gram576_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram576_run0.bind (run row17503Orientation.signs 4 0x321032a921a9a285))).map Grid.toRows)
private def box17503_2_gram576_run8 : Option (Grid 11) := box17503_2_gram576_run8Rows.map Grid.ofRows
private theorem box17503_2_gram576_run8_eq : (box17503_2_gram576_run0.bind (run row17503Orientation.signs 4 0x321032a921a9a285)) = box17503_2_gram576_run8 := by decide +kernel

private theorem box17503_2_gram576_run : box17503_2_gram575_left.bind (run row17503Orientation.signs 12 0x321032a921a9a28591a49381a94182313210218091a882a5) = box17503_2_gram576_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x321032a921a9a28591a49381a94182313210218091a882a5 box17503_2_gram576_run0_eq (box17503_2_gram576_run8_eq)

def box17503_2_gram576 : Tree 11 := .close 12 0x321032a921a9a28591a49381a94182313210218091a882a5
private theorem box17503_2_gram576_checked : box17503_2_gram576.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram575_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram576_run (by decide +kernel)

private def box17503_2_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram575_right.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a941215095a850a85198a09891a45043a981908195a891a8a98591a4954354a1a98193815198a98591a4954354a1938191a85198a985954354a191a85198a985954354a15198954354a15198954354a15198954354a15198954354a1938153a891a851a851a454a3a381))).map Grid.toRows)
private def box17503_2_gram577_run0 : Option (Grid 11) := box17503_2_gram577_run0Rows.map Grid.ofRows
private theorem box17503_2_gram577_run0_eq : (box17503_2_gram575_right.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a941215095a850a85198a09891a45043a981908195a891a8a98591a4954354a1a98193815198a98591a4954354a1938191a85198a985954354a191a85198a985954354a15198954354a15198954354a15198954354a15198954354a1938153a891a851a851a454a3a381)) = box17503_2_gram577_run0 := by decide +kernel

private def box17503_2_gram577_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram577_run0.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a941215095a850a85198a09891a45043a981908195a891a8a98591a4954354a1a98193815198a98591a4954354a1938191a85198a985954354a191a85198a985954354a15198954354a15198954354a15198954354a151989543))).map Grid.toRows)
private def box17503_2_gram577_run8 : Option (Grid 11) := box17503_2_gram577_run8Rows.map Grid.ofRows
private theorem box17503_2_gram577_run8_eq : (box17503_2_gram577_run0.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a941215095a850a85198a09891a45043a981908195a891a8a98591a4954354a1a98193815198a98591a4954354a1938191a85198a985954354a191a85198a985954354a15198954354a15198954354a15198954354a151989543)) = box17503_2_gram577_run8 := by decide +kernel

private def box17503_2_gram577_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram577_run8.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a941215095a850a85198a09891a45043a981908195a891a8a98591a4954354a1a98193815198a98591a4954354a1938191a85198a985954354a191a85198a985954354a15198954354a1))).map Grid.toRows)
private def box17503_2_gram577_run16 : Option (Grid 11) := box17503_2_gram577_run16Rows.map Grid.ofRows
private theorem box17503_2_gram577_run16_eq : (box17503_2_gram577_run8.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a941215095a850a85198a09891a45043a981908195a891a8a98591a4954354a1a98193815198a98591a4954354a1938191a85198a985954354a191a85198a985954354a15198954354a1)) = box17503_2_gram577_run16 := by decide +kernel

private def box17503_2_gram577_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram577_run16.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a941215095a850a85198a09891a45043a981908195a891a8a98591a4954354a1a98193815198a98591a4954354a1938191a85198a985954354a1))).map Grid.toRows)
private def box17503_2_gram577_run24 : Option (Grid 11) := box17503_2_gram577_run24Rows.map Grid.ofRows
private theorem box17503_2_gram577_run24_eq : (box17503_2_gram577_run16.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a941215095a850a85198a09891a45043a981908195a891a8a98591a4954354a1a98193815198a98591a4954354a1938191a85198a985954354a1)) = box17503_2_gram577_run24 := by decide +kernel

private def box17503_2_gram577_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram577_run24.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a941215095a850a85198a09891a45043a981908195a891a8a98591a4954354a1a98193815198a98591a4))).map Grid.toRows)
private def box17503_2_gram577_run32 : Option (Grid 11) := box17503_2_gram577_run32Rows.map Grid.ofRows
private theorem box17503_2_gram577_run32_eq : (box17503_2_gram577_run24.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a941215095a850a85198a09891a45043a981908195a891a8a98591a4954354a1a98193815198a98591a4)) = box17503_2_gram577_run32 := by decide +kernel

private def box17503_2_gram577_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram577_run32.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a941215095a850a85198a09891a45043a981908195a891a8a985))).map Grid.toRows)
private def box17503_2_gram577_run40 : Option (Grid 11) := box17503_2_gram577_run40Rows.map Grid.ofRows
private theorem box17503_2_gram577_run40_eq : (box17503_2_gram577_run32.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a941215095a850a85198a09891a45043a981908195a891a8a985)) = box17503_2_gram577_run40 := by decide +kernel

private def box17503_2_gram577_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram577_run40.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a941215095a850a85198))).map Grid.toRows)
private def box17503_2_gram577_run48 : Option (Grid 11) := box17503_2_gram577_run48Rows.map Grid.ofRows
private theorem box17503_2_gram577_run48_eq : (box17503_2_gram577_run40.bind (run row17503Orientation.signs 8 0x3190931091a4905292a19381a941215095a850a85198)) = box17503_2_gram577_run48 := by decide +kernel

private def box17503_2_gram577_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram577_run48.bind (run row17503Orientation.signs 3 0x3190931091a4))).map Grid.toRows)
private def box17503_2_gram577_run56 : Option (Grid 11) := box17503_2_gram577_run56Rows.map Grid.ofRows
private theorem box17503_2_gram577_run56_eq : (box17503_2_gram577_run48.bind (run row17503Orientation.signs 3 0x3190931091a4)) = box17503_2_gram577_run56 := by decide +kernel

private theorem box17503_2_gram577_run : box17503_2_gram575_right.bind (run row17503Orientation.signs 59 0x3190931091a4905292a19381a941215095a850a85198a09891a45043a981908195a891a8a98591a4954354a1a98193815198a98591a4954354a1938191a85198a985954354a191a85198a985954354a15198954354a15198954354a15198954354a15198954354a1938153a891a851a851a454a3a381) = box17503_2_gram577_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x3190931091a4905292a19381a941215095a850a85198a09891a45043a981908195a891a8a98591a4954354a1a98193815198a98591a4954354a1938191a85198a985954354a191a85198a985954354a15198954354a15198954354a15198954354a15198954354a1938153a891a851a851a454a3a381 box17503_2_gram577_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x3190931091a4905292a19381a941215095a850a85198a09891a45043a981908195a891a8a98591a4954354a1a98193815198a98591a4954354a1938191a85198a985954354a191a85198a985954354a15198954354a15198954354a15198954354a151989543 box17503_2_gram577_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x3190931091a4905292a19381a941215095a850a85198a09891a45043a981908195a891a8a98591a4954354a1a98193815198a98591a4954354a1938191a85198a985954354a191a85198a985954354a15198954354a1 box17503_2_gram577_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x3190931091a4905292a19381a941215095a850a85198a09891a45043a981908195a891a8a98591a4954354a1a98193815198a98591a4954354a1938191a85198a985954354a1 box17503_2_gram577_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x3190931091a4905292a19381a941215095a850a85198a09891a45043a981908195a891a8a98591a4954354a1a98193815198a98591a4 box17503_2_gram577_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x3190931091a4905292a19381a941215095a850a85198a09891a45043a981908195a891a8a985 box17503_2_gram577_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x3190931091a4905292a19381a941215095a850a85198 box17503_2_gram577_run48_eq (box17503_2_gram577_run56_eq)))))))

def box17503_2_gram577 : Tree 11 := .close 59 0x3190931091a4905292a19381a941215095a850a85198a09891a45043a981908195a891a8a98591a4954354a1a98193815198a98591a4954354a1938191a85198a985954354a191a85198a985954354a15198954354a15198954354a15198954354a15198954354a1938153a891a851a851a454a3a381
private theorem box17503_2_gram577_checked : box17503_2_gram577.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram575_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram577_run (by decide +kernel)

def box17503_2_gram575 : Tree 11 := .split 11 0x91a454a1a98153a891a451a4a981438184a1a081a371 8 10 (-130949914761346) box17503_2_gram576 box17503_2_gram577
private theorem box17503_2_gram575_checked : box17503_2_gram575.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram571_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram575_run box17503_2_gram575_left_eq box17503_2_gram575_right_eq box17503_2_gram576_checked box17503_2_gram577_checked

def box17503_2_gram571 : Tree 11 := .split 6 0x4081903191a4a98193818031 1 10 (156772880508141) box17503_2_gram572 box17503_2_gram575
private theorem box17503_2_gram571_checked : box17503_2_gram571.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram570_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram571_run box17503_2_gram571_left_eq box17503_2_gram571_right_eq box17503_2_gram572_checked box17503_2_gram575_checked

private def box17503_2_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram570_right.bind (run row17503Orientation.signs 8 0x6120519895a360527451a94150a8519895a3504354a1938153a8519891a451a495a393814381a371a94175a853a891a8718387a184a140a1a0818031))).map Grid.toRows)
private def box17503_2_gram578_run0 : Option (Grid 11) := box17503_2_gram578_run0Rows.map Grid.ofRows
private theorem box17503_2_gram578_run0_eq : (box17503_2_gram570_right.bind (run row17503Orientation.signs 8 0x6120519895a360527451a94150a8519895a3504354a1938153a8519891a451a495a393814381a371a94175a853a891a8718387a184a140a1a0818031)) = box17503_2_gram578_run0 := by decide +kernel

private def box17503_2_gram578_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram578_run0.bind (run row17503Orientation.signs 8 0x6120519895a360527451a94150a8519895a3504354a1938153a8519891a451a495a393814381a371a94175a8))).map Grid.toRows)
private def box17503_2_gram578_run8 : Option (Grid 11) := box17503_2_gram578_run8Rows.map Grid.ofRows
private theorem box17503_2_gram578_run8_eq : (box17503_2_gram578_run0.bind (run row17503Orientation.signs 8 0x6120519895a360527451a94150a8519895a3504354a1938153a8519891a451a495a393814381a371a94175a8)) = box17503_2_gram578_run8 := by decide +kernel

private def box17503_2_gram578_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram578_run8.bind (run row17503Orientation.signs 8 0x6120519895a360527451a94150a8519895a3504354a1938153a85198))).map Grid.toRows)
private def box17503_2_gram578_run16 : Option (Grid 11) := box17503_2_gram578_run16Rows.map Grid.ofRows
private theorem box17503_2_gram578_run16_eq : (box17503_2_gram578_run8.bind (run row17503Orientation.signs 8 0x6120519895a360527451a94150a8519895a3504354a1938153a85198)) = box17503_2_gram578_run16 := by decide +kernel

private def box17503_2_gram578_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram578_run16.bind (run row17503Orientation.signs 6 0x6120519895a360527451a941))).map Grid.toRows)
private def box17503_2_gram578_run24 : Option (Grid 11) := box17503_2_gram578_run24Rows.map Grid.ofRows
private theorem box17503_2_gram578_run24_eq : (box17503_2_gram578_run16.bind (run row17503Orientation.signs 6 0x6120519895a360527451a941)) = box17503_2_gram578_run24 := by decide +kernel

private theorem box17503_2_gram578_run : box17503_2_gram570_right.bind (run row17503Orientation.signs 30 0x6120519895a360527451a94150a8519895a3504354a1938153a8519891a451a495a393814381a371a94175a853a891a8718387a184a140a1a0818031) = box17503_2_gram578_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x6120519895a360527451a94150a8519895a3504354a1938153a8519891a451a495a393814381a371a94175a853a891a8718387a184a140a1a0818031 box17503_2_gram578_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x6120519895a360527451a94150a8519895a3504354a1938153a8519891a451a495a393814381a371a94175a8 box17503_2_gram578_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x6120519895a360527451a94150a8519895a3504354a1938153a85198 box17503_2_gram578_run16_eq (box17503_2_gram578_run24_eq)))

private def box17503_2_gram578_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram578_run24 0 0 1 10 (156772880508141) false).map Grid.toRows)
private def box17503_2_gram578_left : Option (Grid 11) := box17503_2_gram578_leftRows.map Grid.ofRows
private theorem box17503_2_gram578_left_eq : splitChild? row17503Orientation.signs box17503_2_gram578_run24 0 0 1 10 (156772880508141) false = box17503_2_gram578_left := by decide +kernel

private def box17503_2_gram578_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram578_run24 0 0 1 10 (156772880508141) true).map Grid.toRows)
private def box17503_2_gram578_right : Option (Grid 11) := box17503_2_gram578_rightRows.map Grid.ofRows
private theorem box17503_2_gram578_right_eq : splitChild? row17503Orientation.signs box17503_2_gram578_run24 0 0 1 10 (156772880508141) true = box17503_2_gram578_right := by decide +kernel

private def box17503_2_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram578_left.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661949543605297a154a197819081657164806120619460528671657164a7619475a174a190317031519864a791a47183954387a174a154a1a941))).map Grid.toRows)
private def box17503_2_gram579_run0 : Option (Grid 11) := box17503_2_gram579_run0Rows.map Grid.ofRows
private theorem box17503_2_gram579_run0_eq : (box17503_2_gram578_left.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661949543605297a154a197819081657164806120619460528671657164a7619475a174a190317031519864a791a47183954387a174a154a1a941)) = box17503_2_gram579_run0 := by decide +kernel

private def box17503_2_gram579_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram579_run0.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661949543605297a154a197819081657164806120619460528671657164a7619475a174a1903170315198))).map Grid.toRows)
private def box17503_2_gram579_run8 : Option (Grid 11) := box17503_2_gram579_run8Rows.map Grid.ofRows
private theorem box17503_2_gram579_run8_eq : (box17503_2_gram579_run0.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661949543605297a154a197819081657164806120619460528671657164a7619475a174a1903170315198)) = box17503_2_gram579_run8 := by decide +kernel

private def box17503_2_gram579_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram579_run8.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661949543605297a154a197819081657164806120619460528671))).map Grid.toRows)
private def box17503_2_gram579_run16 : Option (Grid 11) := box17503_2_gram579_run16Rows.map Grid.ofRows
private theorem box17503_2_gram579_run16_eq : (box17503_2_gram579_run8.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661949543605297a154a197819081657164806120619460528671)) = box17503_2_gram579_run16 := by decide +kernel

private def box17503_2_gram579_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram579_run16.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661949543605297a154a1))).map Grid.toRows)
private def box17503_2_gram579_run24 : Option (Grid 11) := box17503_2_gram579_run24Rows.map Grid.ofRows
private theorem box17503_2_gram579_run24_eq : (box17503_2_gram579_run16.bind (run row17503Orientation.signs 8 0x605260816571869061205098907661949543605297a154a1)) = box17503_2_gram579_run24 := by decide +kernel

private def box17503_2_gram579_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram579_run24.bind (run row17503Orientation.signs 4 0x6052608165718690))).map Grid.toRows)
private def box17503_2_gram579_run32 : Option (Grid 11) := box17503_2_gram579_run32Rows.map Grid.ofRows
private theorem box17503_2_gram579_run32_eq : (box17503_2_gram579_run24.bind (run row17503Orientation.signs 4 0x6052608165718690)) = box17503_2_gram579_run32 := by decide +kernel

private theorem box17503_2_gram579_run : box17503_2_gram578_left.bind (run row17503Orientation.signs 36 0x605260816571869061205098907661949543605297a154a197819081657164806120619460528671657164a7619475a174a190317031519864a791a47183954387a174a154a1a941) = box17503_2_gram579_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x605260816571869061205098907661949543605297a154a197819081657164806120619460528671657164a7619475a174a190317031519864a791a47183954387a174a154a1a941 box17503_2_gram579_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x605260816571869061205098907661949543605297a154a197819081657164806120619460528671657164a7619475a174a1903170315198 box17503_2_gram579_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x605260816571869061205098907661949543605297a154a197819081657164806120619460528671 box17503_2_gram579_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x605260816571869061205098907661949543605297a154a1 box17503_2_gram579_run24_eq (box17503_2_gram579_run32_eq))))

def box17503_2_gram579 : Tree 11 := .close 36 0x605260816571869061205098907661949543605297a154a197819081657164806120619460528671657164a7619475a174a190317031519864a791a47183954387a174a154a1a941
private theorem box17503_2_gram579_checked : box17503_2_gram579.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram578_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram579_run (by decide +kernel)

private def box17503_2_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram578_right.bind (run row17503Orientation.signs 8 0x321032a9219772969276938192717261a25172512130612051987296329591a4619495a392a3605297a175a197819381a371a94164a953a891a850a8519891a495a3718387a1a981a081a371))).map Grid.toRows)
private def box17503_2_gram580_run0 : Option (Grid 11) := box17503_2_gram580_run0Rows.map Grid.ofRows
private theorem box17503_2_gram580_run0_eq : (box17503_2_gram578_right.bind (run row17503Orientation.signs 8 0x321032a9219772969276938192717261a25172512130612051987296329591a4619495a392a3605297a175a197819381a371a94164a953a891a850a8519891a495a3718387a1a981a081a371)) = box17503_2_gram580_run0 := by decide +kernel

private def box17503_2_gram580_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram580_run0.bind (run row17503Orientation.signs 8 0x321032a9219772969276938192717261a25172512130612051987296329591a4619495a392a3605297a175a197819381a371a94164a953a891a850a8))).map Grid.toRows)
private def box17503_2_gram580_run8 : Option (Grid 11) := box17503_2_gram580_run8Rows.map Grid.ofRows
private theorem box17503_2_gram580_run8_eq : (box17503_2_gram580_run0.bind (run row17503Orientation.signs 8 0x321032a9219772969276938192717261a25172512130612051987296329591a4619495a392a3605297a175a197819381a371a94164a953a891a850a8)) = box17503_2_gram580_run8 := by decide +kernel

private def box17503_2_gram580_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram580_run8.bind (run row17503Orientation.signs 8 0x321032a9219772969276938192717261a25172512130612051987296329591a4619495a392a3605297a175a1))).map Grid.toRows)
private def box17503_2_gram580_run16 : Option (Grid 11) := box17503_2_gram580_run16Rows.map Grid.ofRows
private theorem box17503_2_gram580_run16_eq : (box17503_2_gram580_run8.bind (run row17503Orientation.signs 8 0x321032a9219772969276938192717261a25172512130612051987296329591a4619495a392a3605297a175a1)) = box17503_2_gram580_run16 := by decide +kernel

private def box17503_2_gram580_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram580_run16.bind (run row17503Orientation.signs 8 0x321032a9219772969276938192717261a25172512130612051987296))).map Grid.toRows)
private def box17503_2_gram580_run24 : Option (Grid 11) := box17503_2_gram580_run24Rows.map Grid.ofRows
private theorem box17503_2_gram580_run24_eq : (box17503_2_gram580_run16.bind (run row17503Orientation.signs 8 0x321032a9219772969276938192717261a25172512130612051987296)) = box17503_2_gram580_run24 := by decide +kernel

private def box17503_2_gram580_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram580_run24.bind (run row17503Orientation.signs 6 0x321032a92197729692769381))).map Grid.toRows)
private def box17503_2_gram580_run32 : Option (Grid 11) := box17503_2_gram580_run32Rows.map Grid.ofRows
private theorem box17503_2_gram580_run32_eq : (box17503_2_gram580_run24.bind (run row17503Orientation.signs 6 0x321032a92197729692769381)) = box17503_2_gram580_run32 := by decide +kernel

private theorem box17503_2_gram580_run : box17503_2_gram578_right.bind (run row17503Orientation.signs 38 0x321032a9219772969276938192717261a25172512130612051987296329591a4619495a392a3605297a175a197819381a371a94164a953a891a850a8519891a495a3718387a1a981a081a371) = box17503_2_gram580_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x321032a9219772969276938192717261a25172512130612051987296329591a4619495a392a3605297a175a197819381a371a94164a953a891a850a8519891a495a3718387a1a981a081a371 box17503_2_gram580_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x321032a9219772969276938192717261a25172512130612051987296329591a4619495a392a3605297a175a197819381a371a94164a953a891a850a8 box17503_2_gram580_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x321032a9219772969276938192717261a25172512130612051987296329591a4619495a392a3605297a175a1 box17503_2_gram580_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x321032a9219772969276938192717261a25172512130612051987296 box17503_2_gram580_run24_eq (box17503_2_gram580_run32_eq))))

def box17503_2_gram580 : Tree 11 := .close 38 0x321032a9219772969276938192717261a25172512130612051987296329591a4619495a392a3605297a175a197819381a371a94164a953a891a850a8519891a495a3718387a1a981a081a371
private theorem box17503_2_gram580_checked : box17503_2_gram580.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram578_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram580_run (by decide +kernel)

def box17503_2_gram578 : Tree 11 := .split 30 0x6120519895a360527451a94150a8519895a3504354a1938153a8519891a451a495a393814381a371a94175a853a891a8718387a184a140a1a0818031 1 10 (156772880508141) box17503_2_gram579 box17503_2_gram580
private theorem box17503_2_gram578_checked : box17503_2_gram578.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram570_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram578_run box17503_2_gram578_left_eq box17503_2_gram578_right_eq box17503_2_gram579_checked box17503_2_gram580_checked

def box17503_2_gram570 : Tree 11 := .split 4 0x91a882a5a28591a4 1 8 (120579426961502) box17503_2_gram571 box17503_2_gram578
private theorem box17503_2_gram570_checked : box17503_2_gram570.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram569_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram570_run box17503_2_gram570_left_eq box17503_2_gram570_right_eq box17503_2_gram571_checked box17503_2_gram578_checked

private theorem box17503_2_gram581_run : box17503_2_gram569_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram569_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram569_right

private def box17503_2_gram581_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram569_right 0 0 1 8 (120579426961502) false).map Grid.toRows)
private def box17503_2_gram581_left : Option (Grid 11) := box17503_2_gram581_leftRows.map Grid.ofRows
private theorem box17503_2_gram581_left_eq : splitChild? row17503Orientation.signs box17503_2_gram569_right 0 0 1 8 (120579426961502) false = box17503_2_gram581_left := by decide +kernel

private def box17503_2_gram581_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram569_right 0 0 1 8 (120579426961502) true).map Grid.toRows)
private def box17503_2_gram581_right : Option (Grid 11) := box17503_2_gram581_rightRows.map Grid.ofRows
private theorem box17503_2_gram581_right_eq : splitChild? row17503Orientation.signs box17503_2_gram569_right 0 0 1 8 (120579426961502) true = box17503_2_gram581_right := by decide +kernel

private def box17503_2_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram581_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_2_gram582_run0 : Option (Grid 11) := box17503_2_gram582_run0Rows.map Grid.ofRows
private theorem box17503_2_gram582_run0_eq : (box17503_2_gram581_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_2_gram582_run0 := by decide +kernel

private theorem box17503_2_gram582_run : box17503_2_gram581_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_2_gram582_run0 :=
  box17503_2_gram582_run0_eq

private def box17503_2_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram582_run0 0 0 1 10 (156772880508141) false).map Grid.toRows)
private def box17503_2_gram582_left : Option (Grid 11) := box17503_2_gram582_leftRows.map Grid.ofRows
private theorem box17503_2_gram582_left_eq : splitChild? row17503Orientation.signs box17503_2_gram582_run0 0 0 1 10 (156772880508141) false = box17503_2_gram582_left := by decide +kernel

private def box17503_2_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram582_run0 0 0 1 10 (156772880508141) true).map Grid.toRows)
private def box17503_2_gram582_right : Option (Grid 11) := box17503_2_gram582_rightRows.map Grid.ofRows
private theorem box17503_2_gram582_right_eq : splitChild? row17503Orientation.signs box17503_2_gram582_run0 0 0 1 10 (156772880508141) true = box17503_2_gram582_right := by decide +kernel

private def box17503_2_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram582_left.bind (run row17503Orientation.signs 3 0x938191a451a4))).map Grid.toRows)
private def box17503_2_gram583_run0 : Option (Grid 11) := box17503_2_gram583_run0Rows.map Grid.ofRows
private theorem box17503_2_gram583_run0_eq : (box17503_2_gram582_left.bind (run row17503Orientation.signs 3 0x938191a451a4)) = box17503_2_gram583_run0 := by decide +kernel

private theorem box17503_2_gram583_run : box17503_2_gram582_left.bind (run row17503Orientation.signs 3 0x938191a451a4) = box17503_2_gram583_run0 :=
  box17503_2_gram583_run0_eq

private def box17503_2_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram583_run0 0 0 8 10 (-105126949014550) false).map Grid.toRows)
private def box17503_2_gram583_left : Option (Grid 11) := box17503_2_gram583_leftRows.map Grid.ofRows
private theorem box17503_2_gram583_left_eq : splitChild? row17503Orientation.signs box17503_2_gram583_run0 0 0 8 10 (-105126949014550) false = box17503_2_gram583_left := by decide +kernel

private def box17503_2_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram583_run0 0 0 8 10 (-105126949014550) true).map Grid.toRows)
private def box17503_2_gram583_right : Option (Grid 11) := box17503_2_gram583_rightRows.map Grid.ofRows
private theorem box17503_2_gram583_right_eq : splitChild? row17503Orientation.signs box17503_2_gram583_run0 0 0 8 10 (-105126949014550) true = box17503_2_gram583_right := by decide +kernel

private def box17503_2_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram583_left.bind (run row17503Orientation.signs 8 0x605254a19031215053a851a850a882a591a484a1a981a081))).map Grid.toRows)
private def box17503_2_gram584_run0 : Option (Grid 11) := box17503_2_gram584_run0Rows.map Grid.ofRows
private theorem box17503_2_gram584_run0_eq : (box17503_2_gram583_left.bind (run row17503Orientation.signs 8 0x605254a19031215053a851a850a882a591a484a1a981a081)) = box17503_2_gram584_run0 := by decide +kernel

private def box17503_2_gram584_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram584_run0.bind (run row17503Orientation.signs 4 0x605254a190312150))).map Grid.toRows)
private def box17503_2_gram584_run8 : Option (Grid 11) := box17503_2_gram584_run8Rows.map Grid.ofRows
private theorem box17503_2_gram584_run8_eq : (box17503_2_gram584_run0.bind (run row17503Orientation.signs 4 0x605254a190312150)) = box17503_2_gram584_run8 := by decide +kernel

private theorem box17503_2_gram584_run : box17503_2_gram583_left.bind (run row17503Orientation.signs 12 0x605254a19031215053a851a850a882a591a484a1a981a081) = box17503_2_gram584_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x605254a19031215053a851a850a882a591a484a1a981a081 box17503_2_gram584_run0_eq (box17503_2_gram584_run8_eq)

private def box17503_2_gram584_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram584_run8 0 0 1 8 (108091443267029) false).map Grid.toRows)
private def box17503_2_gram584_left : Option (Grid 11) := box17503_2_gram584_leftRows.map Grid.ofRows
private theorem box17503_2_gram584_left_eq : splitChild? row17503Orientation.signs box17503_2_gram584_run8 0 0 1 8 (108091443267029) false = box17503_2_gram584_left := by decide +kernel

private def box17503_2_gram584_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram584_run8 0 0 1 8 (108091443267029) true).map Grid.toRows)
private def box17503_2_gram584_right : Option (Grid 11) := box17503_2_gram584_rightRows.map Grid.ofRows
private theorem box17503_2_gram584_right_eq : splitChild? row17503Orientation.signs box17503_2_gram584_run8 0 0 1 8 (108091443267029) true = box17503_2_gram584_right := by decide +kernel

private def box17503_2_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram584_left.bind (run row17503Orientation.signs 8 0x8064869260929052928190814081923182a0918021803210918490849543906284a193814381a0814081a25180312180))).map Grid.toRows)
private def box17503_2_gram585_run0 : Option (Grid 11) := box17503_2_gram585_run0Rows.map Grid.ofRows
private theorem box17503_2_gram585_run0_eq : (box17503_2_gram584_left.bind (run row17503Orientation.signs 8 0x8064869260929052928190814081923182a0918021803210918490849543906284a193814381a0814081a25180312180)) = box17503_2_gram585_run0 := by decide +kernel

private def box17503_2_gram585_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram585_run0.bind (run row17503Orientation.signs 8 0x8064869260929052928190814081923182a09180218032109184908495439062))).map Grid.toRows)
private def box17503_2_gram585_run8 : Option (Grid 11) := box17503_2_gram585_run8Rows.map Grid.ofRows
private theorem box17503_2_gram585_run8_eq : (box17503_2_gram585_run0.bind (run row17503Orientation.signs 8 0x8064869260929052928190814081923182a09180218032109184908495439062)) = box17503_2_gram585_run8 := by decide +kernel

private def box17503_2_gram585_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram585_run8.bind (run row17503Orientation.signs 8 0x80648692609290529281908140819231))).map Grid.toRows)
private def box17503_2_gram585_run16 : Option (Grid 11) := box17503_2_gram585_run16Rows.map Grid.ofRows
private theorem box17503_2_gram585_run16_eq : (box17503_2_gram585_run8.bind (run row17503Orientation.signs 8 0x80648692609290529281908140819231)) = box17503_2_gram585_run16 := by decide +kernel

private theorem box17503_2_gram585_run : box17503_2_gram584_left.bind (run row17503Orientation.signs 24 0x8064869260929052928190814081923182a0918021803210918490849543906284a193814381a0814081a25180312180) = box17503_2_gram585_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x8064869260929052928190814081923182a0918021803210918490849543906284a193814381a0814081a25180312180 box17503_2_gram585_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x8064869260929052928190814081923182a09180218032109184908495439062 box17503_2_gram585_run8_eq (box17503_2_gram585_run16_eq))

def box17503_2_gram585 : Tree 11 := .close 24 0x8064869260929052928190814081923182a0918021803210918490849543906284a193814381a0814081a25180312180
private theorem box17503_2_gram585_checked : box17503_2_gram585.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram584_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram585_run (by decide +kernel)

private def box17503_2_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram584_right.bind (run row17503Orientation.signs 8 0x321032a92198a285928591a4a943954354a19381438182a02180a250215053a891a851a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_2_gram586_run0 : Option (Grid 11) := box17503_2_gram586_run0Rows.map Grid.ofRows
private theorem box17503_2_gram586_run0_eq : (box17503_2_gram584_right.bind (run row17503Orientation.signs 8 0x321032a92198a285928591a4a943954354a19381438182a02180a250215053a891a851a850a884a1a381a0818031)) = box17503_2_gram586_run0 := by decide +kernel

private def box17503_2_gram586_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram586_run0.bind (run row17503Orientation.signs 8 0x321032a92198a285928591a4a943954354a19381438182a02180a2502150))).map Grid.toRows)
private def box17503_2_gram586_run8 : Option (Grid 11) := box17503_2_gram586_run8Rows.map Grid.ofRows
private theorem box17503_2_gram586_run8_eq : (box17503_2_gram586_run0.bind (run row17503Orientation.signs 8 0x321032a92198a285928591a4a943954354a19381438182a02180a2502150)) = box17503_2_gram586_run8 := by decide +kernel

private def box17503_2_gram586_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram586_run8.bind (run row17503Orientation.signs 7 0x321032a92198a285928591a4a943))).map Grid.toRows)
private def box17503_2_gram586_run16 : Option (Grid 11) := box17503_2_gram586_run16Rows.map Grid.ofRows
private theorem box17503_2_gram586_run16_eq : (box17503_2_gram586_run8.bind (run row17503Orientation.signs 7 0x321032a92198a285928591a4a943)) = box17503_2_gram586_run16 := by decide +kernel

private theorem box17503_2_gram586_run : box17503_2_gram584_right.bind (run row17503Orientation.signs 23 0x321032a92198a285928591a4a943954354a19381438182a02180a250215053a891a851a850a884a1a381a0818031) = box17503_2_gram586_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321032a92198a285928591a4a943954354a19381438182a02180a250215053a891a851a850a884a1a381a0818031 box17503_2_gram586_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a92198a285928591a4a943954354a19381438182a02180a2502150 box17503_2_gram586_run8_eq (box17503_2_gram586_run16_eq))

def box17503_2_gram586 : Tree 11 := .close 23 0x321032a92198a285928591a4a943954354a19381438182a02180a250215053a891a851a850a884a1a381a0818031
private theorem box17503_2_gram586_checked : box17503_2_gram586.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram584_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram586_run (by decide +kernel)

def box17503_2_gram584 : Tree 11 := .split 12 0x605254a19031215053a851a850a882a591a484a1a981a081 1 8 (108091443267029) box17503_2_gram585 box17503_2_gram586
private theorem box17503_2_gram584_checked : box17503_2_gram584.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram583_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram584_run box17503_2_gram584_left_eq box17503_2_gram584_right_eq box17503_2_gram585_checked box17503_2_gram586_checked

private def box17503_2_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram583_right.bind (run row17503Orientation.signs 8 0xa940a9204098a285905292a19081408182a021a0a980a985a2859184954393814381908184a082a0918490849062605254a14081a251903184a0215053a851a850a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_2_gram587_run0 : Option (Grid 11) := box17503_2_gram587_run0Rows.map Grid.ofRows
private theorem box17503_2_gram587_run0_eq : (box17503_2_gram583_right.bind (run row17503Orientation.signs 8 0xa940a9204098a285905292a19081408182a021a0a980a985a2859184954393814381908184a082a0918490849062605254a14081a251903184a0215053a851a850a8918484a140a1a381a081)) = box17503_2_gram587_run0 := by decide +kernel

private def box17503_2_gram587_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram587_run0.bind (run row17503Orientation.signs 8 0xa940a9204098a285905292a19081408182a021a0a980a985a2859184954393814381908184a082a0918490849062605254a14081a251903184a02150))).map Grid.toRows)
private def box17503_2_gram587_run8 : Option (Grid 11) := box17503_2_gram587_run8Rows.map Grid.ofRows
private theorem box17503_2_gram587_run8_eq : (box17503_2_gram587_run0.bind (run row17503Orientation.signs 8 0xa940a9204098a285905292a19081408182a021a0a980a985a2859184954393814381908184a082a0918490849062605254a14081a251903184a02150)) = box17503_2_gram587_run8 := by decide +kernel

private def box17503_2_gram587_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram587_run8.bind (run row17503Orientation.signs 8 0xa940a9204098a285905292a19081408182a021a0a980a985a2859184954393814381908184a082a091849084))).map Grid.toRows)
private def box17503_2_gram587_run16 : Option (Grid 11) := box17503_2_gram587_run16Rows.map Grid.ofRows
private theorem box17503_2_gram587_run16_eq : (box17503_2_gram587_run8.bind (run row17503Orientation.signs 8 0xa940a9204098a285905292a19081408182a021a0a980a985a2859184954393814381908184a082a091849084)) = box17503_2_gram587_run16 := by decide +kernel

private def box17503_2_gram587_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram587_run16.bind (run row17503Orientation.signs 8 0xa940a9204098a285905292a19081408182a021a0a980a985a2859184))).map Grid.toRows)
private def box17503_2_gram587_run24 : Option (Grid 11) := box17503_2_gram587_run24Rows.map Grid.ofRows
private theorem box17503_2_gram587_run24_eq : (box17503_2_gram587_run16.bind (run row17503Orientation.signs 8 0xa940a9204098a285905292a19081408182a021a0a980a985a2859184)) = box17503_2_gram587_run24 := by decide +kernel

private def box17503_2_gram587_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram587_run24.bind (run row17503Orientation.signs 6 0xa940a9204098a285905292a1))).map Grid.toRows)
private def box17503_2_gram587_run32 : Option (Grid 11) := box17503_2_gram587_run32Rows.map Grid.ofRows
private theorem box17503_2_gram587_run32_eq : (box17503_2_gram587_run24.bind (run row17503Orientation.signs 6 0xa940a9204098a285905292a1)) = box17503_2_gram587_run32 := by decide +kernel

private theorem box17503_2_gram587_run : box17503_2_gram583_right.bind (run row17503Orientation.signs 38 0xa940a9204098a285905292a19081408182a021a0a980a985a2859184954393814381908184a082a0918490849062605254a14081a251903184a0215053a851a850a8918484a140a1a381a081) = box17503_2_gram587_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa940a9204098a285905292a19081408182a021a0a980a985a2859184954393814381908184a082a0918490849062605254a14081a251903184a0215053a851a850a8918484a140a1a381a081 box17503_2_gram587_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa940a9204098a285905292a19081408182a021a0a980a985a2859184954393814381908184a082a0918490849062605254a14081a251903184a02150 box17503_2_gram587_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa940a9204098a285905292a19081408182a021a0a980a985a2859184954393814381908184a082a091849084 box17503_2_gram587_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa940a9204098a285905292a19081408182a021a0a980a985a2859184 box17503_2_gram587_run24_eq (box17503_2_gram587_run32_eq))))

def box17503_2_gram587 : Tree 11 := .close 38 0xa940a9204098a285905292a19081408182a021a0a980a985a2859184954393814381908184a082a0918490849062605254a14081a251903184a0215053a851a850a8918484a140a1a381a081
private theorem box17503_2_gram587_checked : box17503_2_gram587.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram583_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram587_run (by decide +kernel)

def box17503_2_gram583 : Tree 11 := .split 3 0x938191a451a4 8 10 (-105126949014550) box17503_2_gram584 box17503_2_gram587
private theorem box17503_2_gram583_checked : box17503_2_gram583.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram582_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram583_run box17503_2_gram583_left_eq box17503_2_gram583_right_eq box17503_2_gram584_checked box17503_2_gram587_checked

private def box17503_2_gram588_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram582_right.bind (run row17503Orientation.signs 8 0x5043a981903191a4a981938191a451a454a1a9814381408153a851a891a451a484a1a371a041))).map Grid.toRows)
private def box17503_2_gram588_run0 : Option (Grid 11) := box17503_2_gram588_run0Rows.map Grid.ofRows
private theorem box17503_2_gram588_run0_eq : (box17503_2_gram582_right.bind (run row17503Orientation.signs 8 0x5043a981903191a4a981938191a451a454a1a9814381408153a851a891a451a484a1a371a041)) = box17503_2_gram588_run0 := by decide +kernel

private def box17503_2_gram588_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram588_run0.bind (run row17503Orientation.signs 8 0x5043a981903191a4a981938191a451a454a1a9814381))).map Grid.toRows)
private def box17503_2_gram588_run8 : Option (Grid 11) := box17503_2_gram588_run8Rows.map Grid.ofRows
private theorem box17503_2_gram588_run8_eq : (box17503_2_gram588_run0.bind (run row17503Orientation.signs 8 0x5043a981903191a4a981938191a451a454a1a9814381)) = box17503_2_gram588_run8 := by decide +kernel

private def box17503_2_gram588_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram588_run8.bind (run row17503Orientation.signs 3 0x5043a9819031))).map Grid.toRows)
private def box17503_2_gram588_run16 : Option (Grid 11) := box17503_2_gram588_run16Rows.map Grid.ofRows
private theorem box17503_2_gram588_run16_eq : (box17503_2_gram588_run8.bind (run row17503Orientation.signs 3 0x5043a9819031)) = box17503_2_gram588_run16 := by decide +kernel

private theorem box17503_2_gram588_run : box17503_2_gram582_right.bind (run row17503Orientation.signs 19 0x5043a981903191a4a981938191a451a454a1a9814381408153a851a891a451a484a1a371a041) = box17503_2_gram588_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x5043a981903191a4a981938191a451a454a1a9814381408153a851a891a451a484a1a371a041 box17503_2_gram588_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x5043a981903191a4a981938191a451a454a1a9814381 box17503_2_gram588_run8_eq (box17503_2_gram588_run16_eq))

private def box17503_2_gram588_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram588_run16 0 0 8 10 (-105126949014550) false).map Grid.toRows)
private def box17503_2_gram588_left : Option (Grid 11) := box17503_2_gram588_leftRows.map Grid.ofRows
private theorem box17503_2_gram588_left_eq : splitChild? row17503Orientation.signs box17503_2_gram588_run16 0 0 8 10 (-105126949014550) false = box17503_2_gram588_left := by decide +kernel

private def box17503_2_gram588_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram588_run16 0 0 8 10 (-105126949014550) true).map Grid.toRows)
private def box17503_2_gram588_right : Option (Grid 11) := box17503_2_gram588_rightRows.map Grid.ofRows
private theorem box17503_2_gram588_right_eq : splitChild? row17503Orientation.signs box17503_2_gram588_run16 0 0 8 10 (-105126949014550) true = box17503_2_gram588_right := by decide +kernel

private def box17503_2_gram589_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram588_left.bind (run row17503Orientation.signs 8 0x321032a882a521a5a293a3919381a9419180519891a4905292a1a981903195a891a8a98591a4a98195a8a98591a49543a981938191a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543938191a850a8a98591a4954354a1a981938151a891a451a454a1a981438153a891a851a8a28591a484a1a981a381))).map Grid.toRows)
private def box17503_2_gram589_run0 : Option (Grid 11) := box17503_2_gram589_run0Rows.map Grid.ofRows
private theorem box17503_2_gram589_run0_eq : (box17503_2_gram588_left.bind (run row17503Orientation.signs 8 0x321032a882a521a5a293a3919381a9419180519891a4905292a1a981903195a891a8a98591a4a98195a8a98591a49543a981938191a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543938191a850a8a98591a4954354a1a981938151a891a451a454a1a981438153a891a851a8a28591a484a1a981a381)) = box17503_2_gram589_run0 := by decide +kernel

private def box17503_2_gram589_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram589_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a5a293a3919381a9419180519891a4905292a1a981903195a891a8a98591a4a98195a8a98591a49543a981938191a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543938191a850a8a98591a4954354a1a981938151a891a451a454a1a9814381))).map Grid.toRows)
private def box17503_2_gram589_run8 : Option (Grid 11) := box17503_2_gram589_run8Rows.map Grid.ofRows
private theorem box17503_2_gram589_run8_eq : (box17503_2_gram589_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a5a293a3919381a9419180519891a4905292a1a981903195a891a8a98591a4a98195a8a98591a49543a981938191a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543938191a850a8a98591a4954354a1a981938151a891a451a454a1a9814381)) = box17503_2_gram589_run8 := by decide +kernel

private def box17503_2_gram589_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram589_run8.bind (run row17503Orientation.signs 8 0x321032a882a521a5a293a3919381a9419180519891a4905292a1a981903195a891a8a98591a4a98195a8a98591a49543a981938191a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543938191a850a8a98591a4954354a1))).map Grid.toRows)
private def box17503_2_gram589_run16 : Option (Grid 11) := box17503_2_gram589_run16Rows.map Grid.ofRows
private theorem box17503_2_gram589_run16_eq : (box17503_2_gram589_run8.bind (run row17503Orientation.signs 8 0x321032a882a521a5a293a3919381a9419180519891a4905292a1a981903195a891a8a98591a4a98195a8a98591a49543a981938191a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543938191a850a8a98591a4954354a1)) = box17503_2_gram589_run16 := by decide +kernel

private def box17503_2_gram589_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram589_run16.bind (run row17503Orientation.signs 8 0x321032a882a521a5a293a3919381a9419180519891a4905292a1a981903195a891a8a98591a4a98195a8a98591a49543a981938191a8a98591a49543a981938191a8a98591a49543a9819381a98591a4))).map Grid.toRows)
private def box17503_2_gram589_run24 : Option (Grid 11) := box17503_2_gram589_run24Rows.map Grid.ofRows
private theorem box17503_2_gram589_run24_eq : (box17503_2_gram589_run16.bind (run row17503Orientation.signs 8 0x321032a882a521a5a293a3919381a9419180519891a4905292a1a981903195a891a8a98591a4a98195a8a98591a49543a981938191a8a98591a49543a981938191a8a98591a49543a9819381a98591a4)) = box17503_2_gram589_run24 := by decide +kernel

private def box17503_2_gram589_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram589_run24.bind (run row17503Orientation.signs 8 0x321032a882a521a5a293a3919381a9419180519891a4905292a1a981903195a891a8a98591a4a98195a8a98591a49543a981938191a8a98591a49543a9819381))).map Grid.toRows)
private def box17503_2_gram589_run32 : Option (Grid 11) := box17503_2_gram589_run32Rows.map Grid.ofRows
private theorem box17503_2_gram589_run32_eq : (box17503_2_gram589_run24.bind (run row17503Orientation.signs 8 0x321032a882a521a5a293a3919381a9419180519891a4905292a1a981903195a891a8a98591a4a98195a8a98591a49543a981938191a8a98591a49543a9819381)) = box17503_2_gram589_run32 := by decide +kernel

private def box17503_2_gram589_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram589_run32.bind (run row17503Orientation.signs 8 0x321032a882a521a5a293a3919381a9419180519891a4905292a1a981903195a891a8a98591a4a98195a8a98591a49543))).map Grid.toRows)
private def box17503_2_gram589_run40 : Option (Grid 11) := box17503_2_gram589_run40Rows.map Grid.ofRows
private theorem box17503_2_gram589_run40_eq : (box17503_2_gram589_run32.bind (run row17503Orientation.signs 8 0x321032a882a521a5a293a3919381a9419180519891a4905292a1a981903195a891a8a98591a4a98195a8a98591a49543)) = box17503_2_gram589_run40 := by decide +kernel

private def box17503_2_gram589_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram589_run40.bind (run row17503Orientation.signs 8 0x321032a882a521a5a293a3919381a9419180519891a4905292a1a981903195a8))).map Grid.toRows)
private def box17503_2_gram589_run48 : Option (Grid 11) := box17503_2_gram589_run48Rows.map Grid.ofRows
private theorem box17503_2_gram589_run48_eq : (box17503_2_gram589_run40.bind (run row17503Orientation.signs 8 0x321032a882a521a5a293a3919381a9419180519891a4905292a1a981903195a8)) = box17503_2_gram589_run48 := by decide +kernel

private def box17503_2_gram589_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram589_run48.bind (run row17503Orientation.signs 8 0x321032a882a521a5a293a3919381a941))).map Grid.toRows)
private def box17503_2_gram589_run56 : Option (Grid 11) := box17503_2_gram589_run56Rows.map Grid.ofRows
private theorem box17503_2_gram589_run56_eq : (box17503_2_gram589_run48.bind (run row17503Orientation.signs 8 0x321032a882a521a5a293a3919381a941)) = box17503_2_gram589_run56 := by decide +kernel

private theorem box17503_2_gram589_run : box17503_2_gram588_left.bind (run row17503Orientation.signs 64 0x321032a882a521a5a293a3919381a9419180519891a4905292a1a981903195a891a8a98591a4a98195a8a98591a49543a981938191a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543938191a850a8a98591a4954354a1a981938151a891a451a454a1a981438153a891a851a8a28591a484a1a981a381) = box17503_2_gram589_run56 :=
  run_from_eq row17503Orientation.signs 8 56 0x321032a882a521a5a293a3919381a9419180519891a4905292a1a981903195a891a8a98591a4a98195a8a98591a49543a981938191a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543938191a850a8a98591a4954354a1a981938151a891a451a454a1a981438153a891a851a8a28591a484a1a981a381 box17503_2_gram589_run0_eq (run_from_eq row17503Orientation.signs 8 48 0x321032a882a521a5a293a3919381a9419180519891a4905292a1a981903195a891a8a98591a4a98195a8a98591a49543a981938191a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543938191a850a8a98591a4954354a1a981938151a891a451a454a1a9814381 box17503_2_gram589_run8_eq (run_from_eq row17503Orientation.signs 8 40 0x321032a882a521a5a293a3919381a9419180519891a4905292a1a981903195a891a8a98591a4a98195a8a98591a49543a981938191a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543938191a850a8a98591a4954354a1 box17503_2_gram589_run16_eq (run_from_eq row17503Orientation.signs 8 32 0x321032a882a521a5a293a3919381a9419180519891a4905292a1a981903195a891a8a98591a4a98195a8a98591a49543a981938191a8a98591a49543a981938191a8a98591a49543a9819381a98591a4 box17503_2_gram589_run24_eq (run_from_eq row17503Orientation.signs 8 24 0x321032a882a521a5a293a3919381a9419180519891a4905292a1a981903195a891a8a98591a4a98195a8a98591a49543a981938191a8a98591a49543a9819381 box17503_2_gram589_run32_eq (run_from_eq row17503Orientation.signs 8 16 0x321032a882a521a5a293a3919381a9419180519891a4905292a1a981903195a891a8a98591a4a98195a8a98591a49543 box17503_2_gram589_run40_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a882a521a5a293a3919381a9419180519891a4905292a1a981903195a8 box17503_2_gram589_run48_eq (box17503_2_gram589_run56_eq)))))))

def box17503_2_gram589 : Tree 11 := .close 64 0x321032a882a521a5a293a3919381a9419180519891a4905292a1a981903195a891a8a98591a4a98195a8a98591a49543a981938191a8a98591a49543a981938191a8a98591a49543a9819381a98591a49543938191a850a8a98591a4954354a1a981938151a891a451a454a1a981438153a891a851a8a28591a484a1a981a381
private theorem box17503_2_gram589_checked : box17503_2_gram589.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram588_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram589_run (by decide +kernel)

private def box17503_2_gram590_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram588_right.bind (run row17503Orientation.signs 8 0xa941a921918021808240a920429691a49084a94343814081a321849064203210905292a142a1218021a0a28582a0a285425182a09543605254a14081a251215051a850a884a1a081))).map Grid.toRows)
private def box17503_2_gram590_run0 : Option (Grid 11) := box17503_2_gram590_run0Rows.map Grid.ofRows
private theorem box17503_2_gram590_run0_eq : (box17503_2_gram588_right.bind (run row17503Orientation.signs 8 0xa941a921918021808240a920429691a49084a94343814081a321849064203210905292a142a1218021a0a28582a0a285425182a09543605254a14081a251215051a850a884a1a081)) = box17503_2_gram590_run0 := by decide +kernel

private def box17503_2_gram590_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram590_run0.bind (run row17503Orientation.signs 8 0xa941a921918021808240a920429691a49084a94343814081a321849064203210905292a142a1218021a0a28582a0a285425182a095436052))).map Grid.toRows)
private def box17503_2_gram590_run8 : Option (Grid 11) := box17503_2_gram590_run8Rows.map Grid.ofRows
private theorem box17503_2_gram590_run8_eq : (box17503_2_gram590_run0.bind (run row17503Orientation.signs 8 0xa941a921918021808240a920429691a49084a94343814081a321849064203210905292a142a1218021a0a28582a0a285425182a095436052)) = box17503_2_gram590_run8 := by decide +kernel

private def box17503_2_gram590_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram590_run8.bind (run row17503Orientation.signs 8 0xa941a921918021808240a920429691a49084a94343814081a321849064203210905292a142a12180))).map Grid.toRows)
private def box17503_2_gram590_run16 : Option (Grid 11) := box17503_2_gram590_run16Rows.map Grid.ofRows
private theorem box17503_2_gram590_run16_eq : (box17503_2_gram590_run8.bind (run row17503Orientation.signs 8 0xa941a921918021808240a920429691a49084a94343814081a321849064203210905292a142a12180)) = box17503_2_gram590_run16 := by decide +kernel

private def box17503_2_gram590_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram590_run16.bind (run row17503Orientation.signs 8 0xa941a921918021808240a920429691a49084a94343814081))).map Grid.toRows)
private def box17503_2_gram590_run24 : Option (Grid 11) := box17503_2_gram590_run24Rows.map Grid.ofRows
private theorem box17503_2_gram590_run24_eq : (box17503_2_gram590_run16.bind (run row17503Orientation.signs 8 0xa941a921918021808240a920429691a49084a94343814081)) = box17503_2_gram590_run24 := by decide +kernel

private def box17503_2_gram590_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram590_run24.bind (run row17503Orientation.signs 4 0xa941a92191802180))).map Grid.toRows)
private def box17503_2_gram590_run32 : Option (Grid 11) := box17503_2_gram590_run32Rows.map Grid.ofRows
private theorem box17503_2_gram590_run32_eq : (box17503_2_gram590_run24.bind (run row17503Orientation.signs 4 0xa941a92191802180)) = box17503_2_gram590_run32 := by decide +kernel

private theorem box17503_2_gram590_run : box17503_2_gram588_right.bind (run row17503Orientation.signs 36 0xa941a921918021808240a920429691a49084a94343814081a321849064203210905292a142a1218021a0a28582a0a285425182a09543605254a14081a251215051a850a884a1a081) = box17503_2_gram590_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa941a921918021808240a920429691a49084a94343814081a321849064203210905292a142a1218021a0a28582a0a285425182a09543605254a14081a251215051a850a884a1a081 box17503_2_gram590_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa941a921918021808240a920429691a49084a94343814081a321849064203210905292a142a1218021a0a28582a0a285425182a095436052 box17503_2_gram590_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa941a921918021808240a920429691a49084a94343814081a321849064203210905292a142a12180 box17503_2_gram590_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa941a921918021808240a920429691a49084a94343814081 box17503_2_gram590_run24_eq (box17503_2_gram590_run32_eq))))

def box17503_2_gram590 : Tree 11 := .close 36 0xa941a921918021808240a920429691a49084a94343814081a321849064203210905292a142a1218021a0a28582a0a285425182a09543605254a14081a251215051a850a884a1a081
private theorem box17503_2_gram590_checked : box17503_2_gram590.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram588_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram590_run (by decide +kernel)

def box17503_2_gram588 : Tree 11 := .split 19 0x5043a981903191a4a981938191a451a454a1a9814381408153a851a891a451a484a1a371a041 8 10 (-105126949014550) box17503_2_gram589 box17503_2_gram590
private theorem box17503_2_gram588_checked : box17503_2_gram588.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram582_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram588_run box17503_2_gram588_left_eq box17503_2_gram588_right_eq box17503_2_gram589_checked box17503_2_gram590_checked

def box17503_2_gram582 : Tree 11 := .split 1 0x8031 1 10 (156772880508141) box17503_2_gram583 box17503_2_gram588
private theorem box17503_2_gram582_checked : box17503_2_gram582.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram581_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram582_run box17503_2_gram582_left_eq box17503_2_gram582_right_eq box17503_2_gram583_checked box17503_2_gram588_checked

private def box17503_2_gram591_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram581_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_2_gram591_run0 : Option (Grid 11) := box17503_2_gram591_run0Rows.map Grid.ofRows
private theorem box17503_2_gram591_run0_eq : (box17503_2_gram581_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_2_gram591_run0 := by decide +kernel

private theorem box17503_2_gram591_run : box17503_2_gram581_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_2_gram591_run0 :=
  box17503_2_gram591_run0_eq

private def box17503_2_gram591_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram591_run0 0 0 1 10 (156772880508141) false).map Grid.toRows)
private def box17503_2_gram591_left : Option (Grid 11) := box17503_2_gram591_leftRows.map Grid.ofRows
private theorem box17503_2_gram591_left_eq : splitChild? row17503Orientation.signs box17503_2_gram591_run0 0 0 1 10 (156772880508141) false = box17503_2_gram591_left := by decide +kernel

private def box17503_2_gram591_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram591_run0 0 0 1 10 (156772880508141) true).map Grid.toRows)
private def box17503_2_gram591_right : Option (Grid 11) := box17503_2_gram591_rightRows.map Grid.ofRows
private theorem box17503_2_gram591_right_eq : splitChild? row17503Orientation.signs box17503_2_gram591_run0 0 0 1 10 (156772880508141) true = box17503_2_gram591_right := by decide +kernel

private def box17503_2_gram592_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram591_left.bind (run row17503Orientation.signs 8 0x504354a191a451a454a1a981438153a851a891a451a484a140a1a371))).map Grid.toRows)
private def box17503_2_gram592_run0 : Option (Grid 11) := box17503_2_gram592_run0Rows.map Grid.ofRows
private theorem box17503_2_gram592_run0_eq : (box17503_2_gram591_left.bind (run row17503Orientation.signs 8 0x504354a191a451a454a1a981438153a851a891a451a484a140a1a371)) = box17503_2_gram592_run0 := by decide +kernel

private def box17503_2_gram592_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram592_run0.bind (run row17503Orientation.signs 6 0x504354a191a451a454a1a981))).map Grid.toRows)
private def box17503_2_gram592_run8 : Option (Grid 11) := box17503_2_gram592_run8Rows.map Grid.ofRows
private theorem box17503_2_gram592_run8_eq : (box17503_2_gram592_run0.bind (run row17503Orientation.signs 6 0x504354a191a451a454a1a981)) = box17503_2_gram592_run8 := by decide +kernel

private theorem box17503_2_gram592_run : box17503_2_gram591_left.bind (run row17503Orientation.signs 14 0x504354a191a451a454a1a981438153a851a891a451a484a140a1a371) = box17503_2_gram592_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x504354a191a451a454a1a981438153a851a891a451a484a140a1a371 box17503_2_gram592_run0_eq (box17503_2_gram592_run8_eq)

private def box17503_2_gram592_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram592_run8 0 0 8 10 (-105126949014550) false).map Grid.toRows)
private def box17503_2_gram592_left : Option (Grid 11) := box17503_2_gram592_leftRows.map Grid.ofRows
private theorem box17503_2_gram592_left_eq : splitChild? row17503Orientation.signs box17503_2_gram592_run8 0 0 8 10 (-105126949014550) false = box17503_2_gram592_left := by decide +kernel

private def box17503_2_gram592_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram592_run8 0 0 8 10 (-105126949014550) true).map Grid.toRows)
private def box17503_2_gram592_right : Option (Grid 11) := box17503_2_gram592_rightRows.map Grid.ofRows
private theorem box17503_2_gram592_right_eq : splitChild? row17503Orientation.signs box17503_2_gram592_run8 0 0 8 10 (-105126949014550) true = box17503_2_gram592_right := by decide +kernel

private def box17503_2_gram593_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram592_left.bind (run row17503Orientation.signs 7 0x53a891a4a371a94191a8718387a1))).map Grid.toRows)
private def box17503_2_gram593_run0 : Option (Grid 11) := box17503_2_gram593_run0Rows.map Grid.ofRows
private theorem box17503_2_gram593_run0_eq : (box17503_2_gram592_left.bind (run row17503Orientation.signs 7 0x53a891a4a371a94191a8718387a1)) = box17503_2_gram593_run0 := by decide +kernel

private theorem box17503_2_gram593_run : box17503_2_gram592_left.bind (run row17503Orientation.signs 7 0x53a891a4a371a94191a8718387a1) = box17503_2_gram593_run0 :=
  box17503_2_gram593_run0_eq

private def box17503_2_gram593_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram593_run0 0 0 1 8 (133067410655974) false).map Grid.toRows)
private def box17503_2_gram593_left : Option (Grid 11) := box17503_2_gram593_leftRows.map Grid.ofRows
private theorem box17503_2_gram593_left_eq : splitChild? row17503Orientation.signs box17503_2_gram593_run0 0 0 1 8 (133067410655974) false = box17503_2_gram593_left := by decide +kernel

private def box17503_2_gram593_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram593_run0 0 0 1 8 (133067410655974) true).map Grid.toRows)
private def box17503_2_gram593_right : Option (Grid 11) := box17503_2_gram593_rightRows.map Grid.ofRows
private theorem box17503_2_gram593_right_eq : splitChild? row17503Orientation.signs box17503_2_gram593_run0 0 0 1 8 (133067410655974) true = box17503_2_gram593_right := by decide +kernel

private def box17503_2_gram594_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram593_left.bind (run row17503Orientation.signs 8 0x321032a921a9a985a2859285a943954354a19381438182a0a250215051a850a884a1a381a0818031))).map Grid.toRows)
private def box17503_2_gram594_run0 : Option (Grid 11) := box17503_2_gram594_run0Rows.map Grid.ofRows
private theorem box17503_2_gram594_run0_eq : (box17503_2_gram593_left.bind (run row17503Orientation.signs 8 0x321032a921a9a985a2859285a943954354a19381438182a0a250215051a850a884a1a381a0818031)) = box17503_2_gram594_run0 := by decide +kernel

private def box17503_2_gram594_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram594_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a985a2859285a943954354a19381438182a0))).map Grid.toRows)
private def box17503_2_gram594_run8 : Option (Grid 11) := box17503_2_gram594_run8Rows.map Grid.ofRows
private theorem box17503_2_gram594_run8_eq : (box17503_2_gram594_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a985a2859285a943954354a19381438182a0)) = box17503_2_gram594_run8 := by decide +kernel

private def box17503_2_gram594_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram594_run8.bind (run row17503Orientation.signs 4 0x321032a921a9a985))).map Grid.toRows)
private def box17503_2_gram594_run16 : Option (Grid 11) := box17503_2_gram594_run16Rows.map Grid.ofRows
private theorem box17503_2_gram594_run16_eq : (box17503_2_gram594_run8.bind (run row17503Orientation.signs 4 0x321032a921a9a985)) = box17503_2_gram594_run16 := by decide +kernel

private theorem box17503_2_gram594_run : box17503_2_gram593_left.bind (run row17503Orientation.signs 20 0x321032a921a9a985a2859285a943954354a19381438182a0a250215051a850a884a1a381a0818031) = box17503_2_gram594_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321032a921a9a985a2859285a943954354a19381438182a0a250215051a850a884a1a381a0818031 box17503_2_gram594_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a9a985a2859285a943954354a19381438182a0 box17503_2_gram594_run8_eq (box17503_2_gram594_run16_eq))

def box17503_2_gram594 : Tree 11 := .close 20 0x321032a921a9a985a2859285a943954354a19381438182a0a250215051a850a884a1a381a0818031
private theorem box17503_2_gram594_checked : box17503_2_gram594.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram593_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram594_run (by decide +kernel)

private def box17503_2_gram595_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram593_right.bind (run row17503Orientation.signs 8 0x953292a1a2919381a2717261a251a94121506120321061a991a861985198a697219772969276a98597a491a4605274a192a197817451a2517251a941215095a875a853a891a851a850a85198a98591a495a3718387a1a981a3819381a0818031))).map Grid.toRows)
private def box17503_2_gram595_run0 : Option (Grid 11) := box17503_2_gram595_run0Rows.map Grid.ofRows
private theorem box17503_2_gram595_run0_eq : (box17503_2_gram593_right.bind (run row17503Orientation.signs 8 0x953292a1a2919381a2717261a251a94121506120321061a991a861985198a697219772969276a98597a491a4605274a192a197817451a2517251a941215095a875a853a891a851a850a85198a98591a495a3718387a1a981a3819381a0818031)) = box17503_2_gram595_run0 := by decide +kernel

private def box17503_2_gram595_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram595_run0.bind (run row17503Orientation.signs 8 0x953292a1a2919381a2717261a251a94121506120321061a991a861985198a697219772969276a98597a491a4605274a192a197817451a2517251a941215095a875a853a891a851a850a85198a98591a4))).map Grid.toRows)
private def box17503_2_gram595_run8 : Option (Grid 11) := box17503_2_gram595_run8Rows.map Grid.ofRows
private theorem box17503_2_gram595_run8_eq : (box17503_2_gram595_run0.bind (run row17503Orientation.signs 8 0x953292a1a2919381a2717261a251a94121506120321061a991a861985198a697219772969276a98597a491a4605274a192a197817451a2517251a941215095a875a853a891a851a850a85198a98591a4)) = box17503_2_gram595_run8 := by decide +kernel

private def box17503_2_gram595_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram595_run8.bind (run row17503Orientation.signs 8 0x953292a1a2919381a2717261a251a94121506120321061a991a861985198a697219772969276a98597a491a4605274a192a197817451a2517251a941215095a8))).map Grid.toRows)
private def box17503_2_gram595_run16 : Option (Grid 11) := box17503_2_gram595_run16Rows.map Grid.ofRows
private theorem box17503_2_gram595_run16_eq : (box17503_2_gram595_run8.bind (run row17503Orientation.signs 8 0x953292a1a2919381a2717261a251a94121506120321061a991a861985198a697219772969276a98597a491a4605274a192a197817451a2517251a941215095a8)) = box17503_2_gram595_run16 := by decide +kernel

private def box17503_2_gram595_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram595_run16.bind (run row17503Orientation.signs 8 0x953292a1a2919381a2717261a251a94121506120321061a991a861985198a697219772969276a98597a491a4605274a1))).map Grid.toRows)
private def box17503_2_gram595_run24 : Option (Grid 11) := box17503_2_gram595_run24Rows.map Grid.ofRows
private theorem box17503_2_gram595_run24_eq : (box17503_2_gram595_run16.bind (run row17503Orientation.signs 8 0x953292a1a2919381a2717261a251a94121506120321061a991a861985198a697219772969276a98597a491a4605274a1)) = box17503_2_gram595_run24 := by decide +kernel

private def box17503_2_gram595_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram595_run24.bind (run row17503Orientation.signs 8 0x953292a1a2919381a2717261a251a94121506120321061a991a861985198a697))).map Grid.toRows)
private def box17503_2_gram595_run32 : Option (Grid 11) := box17503_2_gram595_run32Rows.map Grid.ofRows
private theorem box17503_2_gram595_run32_eq : (box17503_2_gram595_run24.bind (run row17503Orientation.signs 8 0x953292a1a2919381a2717261a251a94121506120321061a991a861985198a697)) = box17503_2_gram595_run32 := by decide +kernel

private def box17503_2_gram595_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram595_run32.bind (run row17503Orientation.signs 8 0x953292a1a2919381a2717261a251a941))).map Grid.toRows)
private def box17503_2_gram595_run40 : Option (Grid 11) := box17503_2_gram595_run40Rows.map Grid.ofRows
private theorem box17503_2_gram595_run40_eq : (box17503_2_gram595_run32.bind (run row17503Orientation.signs 8 0x953292a1a2919381a2717261a251a941)) = box17503_2_gram595_run40 := by decide +kernel

private theorem box17503_2_gram595_run : box17503_2_gram593_right.bind (run row17503Orientation.signs 48 0x953292a1a2919381a2717261a251a94121506120321061a991a861985198a697219772969276a98597a491a4605274a192a197817451a2517251a941215095a875a853a891a851a850a85198a98591a495a3718387a1a981a3819381a0818031) = box17503_2_gram595_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x953292a1a2919381a2717261a251a94121506120321061a991a861985198a697219772969276a98597a491a4605274a192a197817451a2517251a941215095a875a853a891a851a850a85198a98591a495a3718387a1a981a3819381a0818031 box17503_2_gram595_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x953292a1a2919381a2717261a251a94121506120321061a991a861985198a697219772969276a98597a491a4605274a192a197817451a2517251a941215095a875a853a891a851a850a85198a98591a4 box17503_2_gram595_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x953292a1a2919381a2717261a251a94121506120321061a991a861985198a697219772969276a98597a491a4605274a192a197817451a2517251a941215095a8 box17503_2_gram595_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x953292a1a2919381a2717261a251a94121506120321061a991a861985198a697219772969276a98597a491a4605274a1 box17503_2_gram595_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x953292a1a2919381a2717261a251a94121506120321061a991a861985198a697 box17503_2_gram595_run32_eq (box17503_2_gram595_run40_eq)))))

def box17503_2_gram595 : Tree 11 := .close 48 0x953292a1a2919381a2717261a251a94121506120321061a991a861985198a697219772969276a98597a491a4605274a192a197817451a2517251a941215095a875a853a891a851a850a85198a98591a495a3718387a1a981a3819381a0818031
private theorem box17503_2_gram595_checked : box17503_2_gram595.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram593_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram595_run (by decide +kernel)

def box17503_2_gram593 : Tree 11 := .split 7 0x53a891a4a371a94191a8718387a1 1 8 (133067410655974) box17503_2_gram594 box17503_2_gram595
private theorem box17503_2_gram593_checked : box17503_2_gram593.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram592_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram593_run box17503_2_gram593_left_eq box17503_2_gram593_right_eq box17503_2_gram594_checked box17503_2_gram595_checked

private def box17503_2_gram596_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram592_right.bind (run row17503Orientation.signs 8 0x3091938181909180931091a4905292a1a981903195a891a8a98591a49543a9819381a98591a495439381a94191a8a985954354a193814381a25153a891a851a850a884a1a381))).map Grid.toRows)
private def box17503_2_gram596_run0 : Option (Grid 11) := box17503_2_gram596_run0Rows.map Grid.ofRows
private theorem box17503_2_gram596_run0_eq : (box17503_2_gram592_right.bind (run row17503Orientation.signs 8 0x3091938181909180931091a4905292a1a981903195a891a8a98591a49543a9819381a98591a495439381a94191a8a985954354a193814381a25153a891a851a850a884a1a381)) = box17503_2_gram596_run0 := by decide +kernel

private def box17503_2_gram596_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram596_run0.bind (run row17503Orientation.signs 8 0x3091938181909180931091a4905292a1a981903195a891a8a98591a49543a9819381a98591a495439381a94191a8a985954354a19381))).map Grid.toRows)
private def box17503_2_gram596_run8 : Option (Grid 11) := box17503_2_gram596_run8Rows.map Grid.ofRows
private theorem box17503_2_gram596_run8_eq : (box17503_2_gram596_run0.bind (run row17503Orientation.signs 8 0x3091938181909180931091a4905292a1a981903195a891a8a98591a49543a9819381a98591a495439381a94191a8a985954354a19381)) = box17503_2_gram596_run8 := by decide +kernel

private def box17503_2_gram596_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram596_run8.bind (run row17503Orientation.signs 8 0x3091938181909180931091a4905292a1a981903195a891a8a98591a49543a9819381a98591a4))).map Grid.toRows)
private def box17503_2_gram596_run16 : Option (Grid 11) := box17503_2_gram596_run16Rows.map Grid.ofRows
private theorem box17503_2_gram596_run16_eq : (box17503_2_gram596_run8.bind (run row17503Orientation.signs 8 0x3091938181909180931091a4905292a1a981903195a891a8a98591a49543a9819381a98591a4)) = box17503_2_gram596_run16 := by decide +kernel

private def box17503_2_gram596_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram596_run16.bind (run row17503Orientation.signs 8 0x3091938181909180931091a4905292a1a981903195a8))).map Grid.toRows)
private def box17503_2_gram596_run24 : Option (Grid 11) := box17503_2_gram596_run24Rows.map Grid.ofRows
private theorem box17503_2_gram596_run24_eq : (box17503_2_gram596_run16.bind (run row17503Orientation.signs 8 0x3091938181909180931091a4905292a1a981903195a8)) = box17503_2_gram596_run24 := by decide +kernel

private def box17503_2_gram596_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram596_run24.bind (run row17503Orientation.signs 3 0x309193818190))).map Grid.toRows)
private def box17503_2_gram596_run32 : Option (Grid 11) := box17503_2_gram596_run32Rows.map Grid.ofRows
private theorem box17503_2_gram596_run32_eq : (box17503_2_gram596_run24.bind (run row17503Orientation.signs 3 0x309193818190)) = box17503_2_gram596_run32 := by decide +kernel

private theorem box17503_2_gram596_run : box17503_2_gram592_right.bind (run row17503Orientation.signs 35 0x3091938181909180931091a4905292a1a981903195a891a8a98591a49543a9819381a98591a495439381a94191a8a985954354a193814381a25153a891a851a850a884a1a381) = box17503_2_gram596_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x3091938181909180931091a4905292a1a981903195a891a8a98591a49543a9819381a98591a495439381a94191a8a985954354a193814381a25153a891a851a850a884a1a381 box17503_2_gram596_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x3091938181909180931091a4905292a1a981903195a891a8a98591a49543a9819381a98591a495439381a94191a8a985954354a19381 box17503_2_gram596_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x3091938181909180931091a4905292a1a981903195a891a8a98591a49543a9819381a98591a4 box17503_2_gram596_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x3091938181909180931091a4905292a1a981903195a8 box17503_2_gram596_run24_eq (box17503_2_gram596_run32_eq))))

def box17503_2_gram596 : Tree 11 := .close 35 0x3091938181909180931091a4905292a1a981903195a891a8a98591a49543a9819381a98591a495439381a94191a8a985954354a193814381a25153a891a851a850a884a1a381
private theorem box17503_2_gram596_checked : box17503_2_gram596.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram592_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram596_run (by decide +kernel)

def box17503_2_gram592 : Tree 11 := .split 14 0x504354a191a451a454a1a981438153a851a891a451a484a140a1a371 8 10 (-105126949014550) box17503_2_gram593 box17503_2_gram596
private theorem box17503_2_gram592_checked : box17503_2_gram592.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram591_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram592_run box17503_2_gram592_left_eq box17503_2_gram592_right_eq box17503_2_gram593_checked box17503_2_gram596_checked

private def box17503_2_gram597_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram591_right.bind (run row17503Orientation.signs 8 0x51a454a191a451a4504354a14381a371a94153a891a851a891a451a4718387a184a140a1a381))).map Grid.toRows)
private def box17503_2_gram597_run0 : Option (Grid 11) := box17503_2_gram597_run0Rows.map Grid.ofRows
private theorem box17503_2_gram597_run0_eq : (box17503_2_gram591_right.bind (run row17503Orientation.signs 8 0x51a454a191a451a4504354a14381a371a94153a891a851a891a451a4718387a184a140a1a381)) = box17503_2_gram597_run0 := by decide +kernel

private def box17503_2_gram597_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram597_run0.bind (run row17503Orientation.signs 8 0x51a454a191a451a4504354a14381a371a94153a891a8))).map Grid.toRows)
private def box17503_2_gram597_run8 : Option (Grid 11) := box17503_2_gram597_run8Rows.map Grid.ofRows
private theorem box17503_2_gram597_run8_eq : (box17503_2_gram597_run0.bind (run row17503Orientation.signs 8 0x51a454a191a451a4504354a14381a371a94153a891a8)) = box17503_2_gram597_run8 := by decide +kernel

private def box17503_2_gram597_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram597_run8.bind (run row17503Orientation.signs 3 0x51a454a191a4))).map Grid.toRows)
private def box17503_2_gram597_run16 : Option (Grid 11) := box17503_2_gram597_run16Rows.map Grid.ofRows
private theorem box17503_2_gram597_run16_eq : (box17503_2_gram597_run8.bind (run row17503Orientation.signs 3 0x51a454a191a4)) = box17503_2_gram597_run16 := by decide +kernel

private theorem box17503_2_gram597_run : box17503_2_gram591_right.bind (run row17503Orientation.signs 19 0x51a454a191a451a4504354a14381a371a94153a891a851a891a451a4718387a184a140a1a381) = box17503_2_gram597_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x51a454a191a451a4504354a14381a371a94153a891a851a891a451a4718387a184a140a1a381 box17503_2_gram597_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x51a454a191a451a4504354a14381a371a94153a891a8 box17503_2_gram597_run8_eq (box17503_2_gram597_run16_eq))

private def box17503_2_gram597_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram597_run16 0 0 8 10 (-105126949014550) false).map Grid.toRows)
private def box17503_2_gram597_left : Option (Grid 11) := box17503_2_gram597_leftRows.map Grid.ofRows
private theorem box17503_2_gram597_left_eq : splitChild? row17503Orientation.signs box17503_2_gram597_run16 0 0 8 10 (-105126949014550) false = box17503_2_gram597_left := by decide +kernel

private def box17503_2_gram597_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram597_run16 0 0 8 10 (-105126949014550) true).map Grid.toRows)
private def box17503_2_gram597_right : Option (Grid 11) := box17503_2_gram597_rightRows.map Grid.ofRows
private theorem box17503_2_gram597_right_eq : splitChild? row17503Orientation.signs box17503_2_gram597_run16 0 0 8 10 (-105126949014550) true = box17503_2_gram597_right := by decide +kernel

private def box17503_2_gram598_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram597_left.bind (run row17503Orientation.signs 8 0x3120219772969276329597a491a492a197819381a2517251215095a853a891a85198a98591a495a374a19381a3717451a94175a853a891a851a850a8718387a1a081))).map Grid.toRows)
private def box17503_2_gram598_run0 : Option (Grid 11) := box17503_2_gram598_run0Rows.map Grid.ofRows
private theorem box17503_2_gram598_run0_eq : (box17503_2_gram597_left.bind (run row17503Orientation.signs 8 0x3120219772969276329597a491a492a197819381a2517251215095a853a891a85198a98591a495a374a19381a3717451a94175a853a891a851a850a8718387a1a081)) = box17503_2_gram598_run0 := by decide +kernel

private def box17503_2_gram598_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram598_run0.bind (run row17503Orientation.signs 8 0x3120219772969276329597a491a492a197819381a2517251215095a853a891a85198a98591a495a374a19381a3717451a941))).map Grid.toRows)
private def box17503_2_gram598_run8 : Option (Grid 11) := box17503_2_gram598_run8Rows.map Grid.ofRows
private theorem box17503_2_gram598_run8_eq : (box17503_2_gram598_run0.bind (run row17503Orientation.signs 8 0x3120219772969276329597a491a492a197819381a2517251215095a853a891a85198a98591a495a374a19381a3717451a941)) = box17503_2_gram598_run8 := by decide +kernel

private def box17503_2_gram598_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram598_run8.bind (run row17503Orientation.signs 8 0x3120219772969276329597a491a492a197819381a2517251215095a853a891a85198))).map Grid.toRows)
private def box17503_2_gram598_run16 : Option (Grid 11) := box17503_2_gram598_run16Rows.map Grid.ofRows
private theorem box17503_2_gram598_run16_eq : (box17503_2_gram598_run8.bind (run row17503Orientation.signs 8 0x3120219772969276329597a491a492a197819381a2517251215095a853a891a85198)) = box17503_2_gram598_run16 := by decide +kernel

private def box17503_2_gram598_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram598_run16.bind (run row17503Orientation.signs 8 0x3120219772969276329597a491a492a19781))).map Grid.toRows)
private def box17503_2_gram598_run24 : Option (Grid 11) := box17503_2_gram598_run24Rows.map Grid.ofRows
private theorem box17503_2_gram598_run24_eq : (box17503_2_gram598_run16.bind (run row17503Orientation.signs 8 0x3120219772969276329597a491a492a19781)) = box17503_2_gram598_run24 := by decide +kernel

private def box17503_2_gram598_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram598_run24.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_2_gram598_run32 : Option (Grid 11) := box17503_2_gram598_run32Rows.map Grid.ofRows
private theorem box17503_2_gram598_run32_eq : (box17503_2_gram598_run24.bind (run row17503Orientation.signs 1 0x3120)) = box17503_2_gram598_run32 := by decide +kernel

private theorem box17503_2_gram598_run : box17503_2_gram597_left.bind (run row17503Orientation.signs 33 0x3120219772969276329597a491a492a197819381a2517251215095a853a891a85198a98591a495a374a19381a3717451a94175a853a891a851a850a8718387a1a081) = box17503_2_gram598_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x3120219772969276329597a491a492a197819381a2517251215095a853a891a85198a98591a495a374a19381a3717451a94175a853a891a851a850a8718387a1a081 box17503_2_gram598_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x3120219772969276329597a491a492a197819381a2517251215095a853a891a85198a98591a495a374a19381a3717451a941 box17503_2_gram598_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x3120219772969276329597a491a492a197819381a2517251215095a853a891a85198 box17503_2_gram598_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x3120219772969276329597a491a492a19781 box17503_2_gram598_run24_eq (box17503_2_gram598_run32_eq))))

def box17503_2_gram598 : Tree 11 := .close 33 0x3120219772969276329597a491a492a197819381a2517251215095a853a891a85198a98591a495a374a19381a3717451a94175a853a891a851a850a8718387a1a081
private theorem box17503_2_gram598_checked : box17503_2_gram598.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram597_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram598_run (by decide +kernel)

private def box17503_2_gram599_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram597_right.bind (run row17503Orientation.signs 8 0x3190918091a490529381a9419231903195a891a8a98591a49381a94195a891a8a98591a4954354a19381a94191a8a98591a451a4954354a19381a94153a891a851a850a8))).map Grid.toRows)
private def box17503_2_gram599_run0 : Option (Grid 11) := box17503_2_gram599_run0Rows.map Grid.ofRows
private theorem box17503_2_gram599_run0_eq : (box17503_2_gram597_right.bind (run row17503Orientation.signs 8 0x3190918091a490529381a9419231903195a891a8a98591a49381a94195a891a8a98591a4954354a19381a94191a8a98591a451a4954354a19381a94153a891a851a850a8)) = box17503_2_gram599_run0 := by decide +kernel

private def box17503_2_gram599_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram599_run0.bind (run row17503Orientation.signs 8 0x3190918091a490529381a9419231903195a891a8a98591a49381a94195a891a8a98591a4954354a19381a94191a8a98591a451a4))).map Grid.toRows)
private def box17503_2_gram599_run8 : Option (Grid 11) := box17503_2_gram599_run8Rows.map Grid.ofRows
private theorem box17503_2_gram599_run8_eq : (box17503_2_gram599_run0.bind (run row17503Orientation.signs 8 0x3190918091a490529381a9419231903195a891a8a98591a49381a94195a891a8a98591a4954354a19381a94191a8a98591a451a4)) = box17503_2_gram599_run8 := by decide +kernel

private def box17503_2_gram599_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram599_run8.bind (run row17503Orientation.signs 8 0x3190918091a490529381a9419231903195a891a8a98591a49381a94195a891a8a98591a4))).map Grid.toRows)
private def box17503_2_gram599_run16 : Option (Grid 11) := box17503_2_gram599_run16Rows.map Grid.ofRows
private theorem box17503_2_gram599_run16_eq : (box17503_2_gram599_run8.bind (run row17503Orientation.signs 8 0x3190918091a490529381a9419231903195a891a8a98591a49381a94195a891a8a98591a4)) = box17503_2_gram599_run16 := by decide +kernel

private def box17503_2_gram599_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram599_run16.bind (run row17503Orientation.signs 8 0x3190918091a490529381a9419231903195a891a8))).map Grid.toRows)
private def box17503_2_gram599_run24 : Option (Grid 11) := box17503_2_gram599_run24Rows.map Grid.ofRows
private theorem box17503_2_gram599_run24_eq : (box17503_2_gram599_run16.bind (run row17503Orientation.signs 8 0x3190918091a490529381a9419231903195a891a8)) = box17503_2_gram599_run24 := by decide +kernel

private def box17503_2_gram599_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram599_run24.bind (run row17503Orientation.signs 2 0x31909180))).map Grid.toRows)
private def box17503_2_gram599_run32 : Option (Grid 11) := box17503_2_gram599_run32Rows.map Grid.ofRows
private theorem box17503_2_gram599_run32_eq : (box17503_2_gram599_run24.bind (run row17503Orientation.signs 2 0x31909180)) = box17503_2_gram599_run32 := by decide +kernel

private theorem box17503_2_gram599_run : box17503_2_gram597_right.bind (run row17503Orientation.signs 34 0x3190918091a490529381a9419231903195a891a8a98591a49381a94195a891a8a98591a4954354a19381a94191a8a98591a451a4954354a19381a94153a891a851a850a8) = box17503_2_gram599_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x3190918091a490529381a9419231903195a891a8a98591a49381a94195a891a8a98591a4954354a19381a94191a8a98591a451a4954354a19381a94153a891a851a850a8 box17503_2_gram599_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x3190918091a490529381a9419231903195a891a8a98591a49381a94195a891a8a98591a4954354a19381a94191a8a98591a451a4 box17503_2_gram599_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x3190918091a490529381a9419231903195a891a8a98591a49381a94195a891a8a98591a4 box17503_2_gram599_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x3190918091a490529381a9419231903195a891a8 box17503_2_gram599_run24_eq (box17503_2_gram599_run32_eq))))

def box17503_2_gram599 : Tree 11 := .close 34 0x3190918091a490529381a9419231903195a891a8a98591a49381a94195a891a8a98591a4954354a19381a94191a8a98591a451a4954354a19381a94153a891a851a850a8
private theorem box17503_2_gram599_checked : box17503_2_gram599.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram597_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram599_run (by decide +kernel)

def box17503_2_gram597 : Tree 11 := .split 19 0x51a454a191a451a4504354a14381a371a94153a891a851a891a451a4718387a184a140a1a381 8 10 (-105126949014550) box17503_2_gram598 box17503_2_gram599
private theorem box17503_2_gram597_checked : box17503_2_gram597.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram591_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram597_run box17503_2_gram597_left_eq box17503_2_gram597_right_eq box17503_2_gram598_checked box17503_2_gram599_checked

def box17503_2_gram591 : Tree 11 := .split 1 0x8031 1 10 (156772880508141) box17503_2_gram592 box17503_2_gram597
private theorem box17503_2_gram591_checked : box17503_2_gram591.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram581_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram591_run box17503_2_gram591_left_eq box17503_2_gram591_right_eq box17503_2_gram592_checked box17503_2_gram597_checked

def box17503_2_gram581 : Tree 11 := .split 0 0x0 1 8 (120579426961502) box17503_2_gram582 box17503_2_gram591
private theorem box17503_2_gram581_checked : box17503_2_gram581.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram569_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram581_run box17503_2_gram581_left_eq box17503_2_gram581_right_eq box17503_2_gram582_checked box17503_2_gram591_checked

def box17503_2_gram569 : Tree 11 := .split 0 0x0 8 10 (-118038431887948) box17503_2_gram570 box17503_2_gram581
theorem box17503_2_gram569_checked : box17503_2_gram569.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram568_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram569_run box17503_2_gram569_left_eq box17503_2_gram569_right_eq box17503_2_gram570_checked box17503_2_gram581_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
