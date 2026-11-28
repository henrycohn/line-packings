module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram1345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1344_left.bind (run row27686Orientation.signs 5 0x507375a1437175317031))).map Grid.toRows)
private def box27686_18_gram1345_run0 : Option (Grid 12) := box27686_18_gram1345_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1345_run0_eq : (box27686_18_gram1344_left.bind (run row27686Orientation.signs 5 0x507375a1437175317031)) = box27686_18_gram1345_run0 := by decide +kernel

private theorem box27686_18_gram1345_run : box27686_18_gram1344_left.bind (run row27686Orientation.signs 5 0x507375a1437175317031) = box27686_18_gram1345_run0 :=
  box27686_18_gram1345_run0_eq

private def box27686_18_gram1345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1345_run0 0 0 1 10 (138304980232201) false).map Grid.toRows)
private def box27686_18_gram1345_left : Option (Grid 12) := box27686_18_gram1345_leftRows.map Grid.ofRows
private theorem box27686_18_gram1345_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1345_run0 0 0 1 10 (138304980232201) false = box27686_18_gram1345_left := by decide +kernel

private def box27686_18_gram1345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1345_run0 0 0 1 10 (138304980232201) true).map Grid.toRows)
private def box27686_18_gram1345_right : Option (Grid 12) := box27686_18_gram1345_rightRows.map Grid.ofRows
private theorem box27686_18_gram1345_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1345_run0 0 0 1 10 (138304980232201) true = box27686_18_gram1345_right := by decide +kernel

private def box27686_18_gram1346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1345_left.bind (run row27686Orientation.signs 9 0x87a3a3414351a3755471537175a1a471a051))).map Grid.toRows)
private def box27686_18_gram1346_run0 : Option (Grid 12) := box27686_18_gram1346_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1346_run0_eq : (box27686_18_gram1345_left.bind (run row27686Orientation.signs 9 0x87a3a3414351a3755471537175a1a471a051)) = box27686_18_gram1346_run0 := by decide +kernel

private theorem box27686_18_gram1346_run : box27686_18_gram1345_left.bind (run row27686Orientation.signs 9 0x87a3a3414351a3755471537175a1a471a051) = box27686_18_gram1346_run0 :=
  box27686_18_gram1346_run0_eq

private def box27686_18_gram1346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1346_run0 0 0 3 7 (76300079227523) false).map Grid.toRows)
private def box27686_18_gram1346_left : Option (Grid 12) := box27686_18_gram1346_leftRows.map Grid.ofRows
private theorem box27686_18_gram1346_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1346_run0 0 0 3 7 (76300079227523) false = box27686_18_gram1346_left := by decide +kernel

private def box27686_18_gram1346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1346_run0 0 0 3 7 (76300079227523) true).map Grid.toRows)
private def box27686_18_gram1346_right : Option (Grid 12) := box27686_18_gram1346_rightRows.map Grid.ofRows
private theorem box27686_18_gram1346_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1346_run0 0 0 3 7 (76300079227523) true = box27686_18_gram1346_right := by decide +kernel

private def box27686_18_gram1347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1346_left.bind (run row27686Orientation.signs 24 0x91749783917387a181939783917387a091749783807387a09840807387a084a08493807387a084a787a3a07380737031))).map Grid.toRows)
private def box27686_18_gram1347_run0 : Option (Grid 12) := box27686_18_gram1347_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1347_run0_eq : (box27686_18_gram1346_left.bind (run row27686Orientation.signs 24 0x91749783917387a181939783917387a091749783807387a09840807387a084a08493807387a084a787a3a07380737031)) = box27686_18_gram1347_run0 := by decide +kernel

private theorem box27686_18_gram1347_run : box27686_18_gram1346_left.bind (run row27686Orientation.signs 24 0x91749783917387a181939783917387a091749783807387a09840807387a084a08493807387a084a787a3a07380737031) = box27686_18_gram1347_run0 :=
  box27686_18_gram1347_run0_eq

def box27686_18_gram1347 : Tree 12 := .close 24 0x91749783917387a181939783917387a091749783807387a09840807387a084a08493807387a084a787a3a07380737031
private theorem box27686_18_gram1347_checked : box27686_18_gram1347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1346_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1347_run (by decide +kernel)

private def box27686_18_gram1348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1346_right.bind (run row27686Orientation.signs 3 0x753171a57531))).map Grid.toRows)
private def box27686_18_gram1348_run0 : Option (Grid 12) := box27686_18_gram1348_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1348_run0_eq : (box27686_18_gram1346_right.bind (run row27686Orientation.signs 3 0x753171a57531)) = box27686_18_gram1348_run0 := by decide +kernel

private theorem box27686_18_gram1348_run : box27686_18_gram1346_right.bind (run row27686Orientation.signs 3 0x753171a57531) = box27686_18_gram1348_run0 :=
  box27686_18_gram1348_run0_eq

def box27686_18_gram1348 : Tree 12 := .close 3 0x753171a57531
private theorem box27686_18_gram1348_checked : box27686_18_gram1348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1346_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1348_run (by decide +kernel)

def box27686_18_gram1346 : Tree 12 := .split 9 0x87a3a3414351a3755471537175a1a471a051 3 7 (76300079227523) box27686_18_gram1347 box27686_18_gram1348
private theorem box27686_18_gram1346_checked : box27686_18_gram1346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1345_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1346_run box27686_18_gram1346_left_eq box27686_18_gram1346_right_eq box27686_18_gram1347_checked box27686_18_gram1348_checked

private def box27686_18_gram1349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1345_right.bind (run row27686Orientation.signs 3 0x753171a575a1))).map Grid.toRows)
private def box27686_18_gram1349_run0 : Option (Grid 12) := box27686_18_gram1349_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1349_run0_eq : (box27686_18_gram1345_right.bind (run row27686Orientation.signs 3 0x753171a575a1)) = box27686_18_gram1349_run0 := by decide +kernel

private theorem box27686_18_gram1349_run : box27686_18_gram1345_right.bind (run row27686Orientation.signs 3 0x753171a575a1) = box27686_18_gram1349_run0 :=
  box27686_18_gram1349_run0_eq

def box27686_18_gram1349 : Tree 12 := .close 3 0x753171a575a1
private theorem box27686_18_gram1349_checked : box27686_18_gram1349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1345_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1349_run (by decide +kernel)

def box27686_18_gram1345 : Tree 12 := .split 5 0x507375a1437175317031 1 10 (138304980232201) box27686_18_gram1346 box27686_18_gram1349
theorem box27686_18_gram1345_checked : box27686_18_gram1345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1344_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1345_run box27686_18_gram1345_left_eq box27686_18_gram1345_right_eq box27686_18_gram1346_checked box27686_18_gram1349_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
