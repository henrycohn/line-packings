module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram1283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1282_left.bind (run row27686Orientation.signs 8 0xa974507375a1a4714371873175317031))).map Grid.toRows)
private def box27686_17_gram1283_run0 : Option (Grid 12) := box27686_17_gram1283_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1283_run0_eq : (box27686_17_gram1282_left.bind (run row27686Orientation.signs 8 0xa974507375a1a4714371873175317031)) = box27686_17_gram1283_run0 := by decide +kernel

private theorem box27686_17_gram1283_run : box27686_17_gram1282_left.bind (run row27686Orientation.signs 8 0xa974507375a1a4714371873175317031) = box27686_17_gram1283_run0 :=
  box27686_17_gram1283_run0_eq

private def box27686_17_gram1283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1283_run0 0 0 1 10 (137985745758451) false).map Grid.toRows)
private def box27686_17_gram1283_left : Option (Grid 12) := box27686_17_gram1283_leftRows.map Grid.ofRows
private theorem box27686_17_gram1283_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1283_run0 0 0 1 10 (137985745758451) false = box27686_17_gram1283_left := by decide +kernel

private def box27686_17_gram1283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1283_run0 0 0 1 10 (137985745758451) true).map Grid.toRows)
private def box27686_17_gram1283_right : Option (Grid 12) := box27686_17_gram1283_rightRows.map Grid.ofRows
private theorem box27686_17_gram1283_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1283_run0 0 0 1 10 (137985745758451) true = box27686_17_gram1283_right := by decide +kernel

private def box27686_17_gram1284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1283_left.bind (run row27686Orientation.signs 7 0xa34140314351547175a1a471a051))).map Grid.toRows)
private def box27686_17_gram1284_run0 : Option (Grid 12) := box27686_17_gram1284_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1284_run0_eq : (box27686_17_gram1283_left.bind (run row27686Orientation.signs 7 0xa34140314351547175a1a471a051)) = box27686_17_gram1284_run0 := by decide +kernel

private theorem box27686_17_gram1284_run : box27686_17_gram1283_left.bind (run row27686Orientation.signs 7 0xa34140314351547175a1a471a051) = box27686_17_gram1284_run0 :=
  box27686_17_gram1284_run0_eq

private def box27686_17_gram1284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1284_run0 0 0 3 7 (75957669076354) false).map Grid.toRows)
private def box27686_17_gram1284_left : Option (Grid 12) := box27686_17_gram1284_leftRows.map Grid.ofRows
private theorem box27686_17_gram1284_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1284_run0 0 0 3 7 (75957669076354) false = box27686_17_gram1284_left := by decide +kernel

private def box27686_17_gram1284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1284_run0 0 0 3 7 (75957669076354) true).map Grid.toRows)
private def box27686_17_gram1284_right : Option (Grid 12) := box27686_17_gram1284_rightRows.map Grid.ofRows
private theorem box27686_17_gram1284_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1284_run0 0 0 3 7 (75957669076354) true = box27686_17_gram1284_right := by decide +kernel

private def box27686_17_gram1285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1284_left.bind (run row27686Orientation.signs 32 0x87a1874184a08490984080a971a890a8a084a174819391738073874187a084a0a4908490a980a940984090a8a08491749783807387a084a0a4908490a9809840807387a084a08493807387a0a940984084a787a38493a073807387a0a375a073807353717031))).map Grid.toRows)
private def box27686_17_gram1285_run0 : Option (Grid 12) := box27686_17_gram1285_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1285_run0_eq : (box27686_17_gram1284_left.bind (run row27686Orientation.signs 32 0x87a1874184a08490984080a971a890a8a084a174819391738073874187a084a0a4908490a980a940984090a8a08491749783807387a084a0a4908490a9809840807387a084a08493807387a0a940984084a787a38493a073807387a0a375a073807353717031)) = box27686_17_gram1285_run0 := by decide +kernel

private def box27686_17_gram1285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1285_run0.bind (run row27686Orientation.signs 19 0x87a1874184a08490984080a971a890a8a084a174819391738073874187a084a0a4908490a980))).map Grid.toRows)
private def box27686_17_gram1285_run32 : Option (Grid 12) := box27686_17_gram1285_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1285_run32_eq : (box27686_17_gram1285_run0.bind (run row27686Orientation.signs 19 0x87a1874184a08490984080a971a890a8a084a174819391738073874187a084a0a4908490a980)) = box27686_17_gram1285_run32 := by decide +kernel

private theorem box27686_17_gram1285_run : box27686_17_gram1284_left.bind (run row27686Orientation.signs 51 0x87a1874184a08490984080a971a890a8a084a174819391738073874187a084a0a4908490a980a940984090a8a08491749783807387a084a0a4908490a9809840807387a084a08493807387a0a940984084a787a38493a073807387a0a375a073807353717031) = box27686_17_gram1285_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x87a1874184a08490984080a971a890a8a084a174819391738073874187a084a0a4908490a980a940984090a8a08491749783807387a084a0a4908490a9809840807387a084a08493807387a0a940984084a787a38493a073807387a0a375a073807353717031 box27686_17_gram1285_run0_eq (box27686_17_gram1285_run32_eq)

def box27686_17_gram1285 : Tree 12 := .close 51 0x87a1874184a08490984080a971a890a8a084a174819391738073874187a084a0a4908490a980a940984090a8a08491749783807387a084a0a4908490a9809840807387a084a08493807387a0a940984084a787a38493a073807387a0a375a073807353717031
private theorem box27686_17_gram1285_checked : box27686_17_gram1285.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1284_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1285_run (by decide +kernel)

private def box27686_17_gram1286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1284_right.bind (run row27686Orientation.signs 3 0x753171a57531))).map Grid.toRows)
private def box27686_17_gram1286_run0 : Option (Grid 12) := box27686_17_gram1286_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1286_run0_eq : (box27686_17_gram1284_right.bind (run row27686Orientation.signs 3 0x753171a57531)) = box27686_17_gram1286_run0 := by decide +kernel

private theorem box27686_17_gram1286_run : box27686_17_gram1284_right.bind (run row27686Orientation.signs 3 0x753171a57531) = box27686_17_gram1286_run0 :=
  box27686_17_gram1286_run0_eq

def box27686_17_gram1286 : Tree 12 := .close 3 0x753171a57531
private theorem box27686_17_gram1286_checked : box27686_17_gram1286.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1284_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1286_run (by decide +kernel)

def box27686_17_gram1284 : Tree 12 := .split 7 0xa34140314351547175a1a471a051 3 7 (75957669076354) box27686_17_gram1285 box27686_17_gram1286
private theorem box27686_17_gram1284_checked : box27686_17_gram1284.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1283_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1284_run box27686_17_gram1284_left_eq box27686_17_gram1284_right_eq box27686_17_gram1285_checked box27686_17_gram1286_checked

private def box27686_17_gram1287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1283_right.bind (run row27686Orientation.signs 3 0x753171a575a1))).map Grid.toRows)
private def box27686_17_gram1287_run0 : Option (Grid 12) := box27686_17_gram1287_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1287_run0_eq : (box27686_17_gram1283_right.bind (run row27686Orientation.signs 3 0x753171a575a1)) = box27686_17_gram1287_run0 := by decide +kernel

private theorem box27686_17_gram1287_run : box27686_17_gram1283_right.bind (run row27686Orientation.signs 3 0x753171a575a1) = box27686_17_gram1287_run0 :=
  box27686_17_gram1287_run0_eq

def box27686_17_gram1287 : Tree 12 := .close 3 0x753171a575a1
private theorem box27686_17_gram1287_checked : box27686_17_gram1287.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1283_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1287_run (by decide +kernel)

def box27686_17_gram1283 : Tree 12 := .split 8 0xa974507375a1a4714371873175317031 1 10 (137985745758451) box27686_17_gram1284 box27686_17_gram1287
theorem box27686_17_gram1283_checked : box27686_17_gram1283.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1282_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1283_run box27686_17_gram1283_left_eq box27686_17_gram1283_right_eq box27686_17_gram1284_checked box27686_17_gram1287_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
