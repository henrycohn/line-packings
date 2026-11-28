module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram1221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1220_left.bind (run row27686Orientation.signs 8 0xa974507375a143719731873175317031))).map Grid.toRows)
private def box27686_16_gram1221_run0 : Option (Grid 12) := box27686_16_gram1221_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1221_run0_eq : (box27686_16_gram1220_left.bind (run row27686Orientation.signs 8 0xa974507375a143719731873175317031)) = box27686_16_gram1221_run0 := by decide +kernel

private theorem box27686_16_gram1221_run : box27686_16_gram1220_left.bind (run row27686Orientation.signs 8 0xa974507375a143719731873175317031) = box27686_16_gram1221_run0 :=
  box27686_16_gram1221_run0_eq

private def box27686_16_gram1221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1221_run0 0 0 1 10 (137666693116435) false).map Grid.toRows)
private def box27686_16_gram1221_left : Option (Grid 12) := box27686_16_gram1221_leftRows.map Grid.ofRows
private theorem box27686_16_gram1221_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1221_run0 0 0 1 10 (137666693116435) false = box27686_16_gram1221_left := by decide +kernel

private def box27686_16_gram1221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1221_run0 0 0 1 10 (137666693116435) true).map Grid.toRows)
private def box27686_16_gram1221_right : Option (Grid 12) := box27686_16_gram1221_rightRows.map Grid.ofRows
private theorem box27686_16_gram1221_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1221_run0 0 0 1 10 (137666693116435) true = box27686_16_gram1221_right := by decide +kernel

private def box27686_16_gram1222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1221_left.bind (run row27686Orientation.signs 7 0xa34140314351547175a1a471a051))).map Grid.toRows)
private def box27686_16_gram1222_run0 : Option (Grid 12) := box27686_16_gram1222_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1222_run0_eq : (box27686_16_gram1221_left.bind (run row27686Orientation.signs 7 0xa34140314351547175a1a471a051)) = box27686_16_gram1222_run0 := by decide +kernel

private theorem box27686_16_gram1222_run : box27686_16_gram1221_left.bind (run row27686Orientation.signs 7 0xa34140314351547175a1a471a051) = box27686_16_gram1222_run0 :=
  box27686_16_gram1222_run0_eq

private def box27686_16_gram1222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1222_run0 0 0 3 7 (75615993679327) false).map Grid.toRows)
private def box27686_16_gram1222_left : Option (Grid 12) := box27686_16_gram1222_leftRows.map Grid.ofRows
private theorem box27686_16_gram1222_left_eq : splitChild? row27686Orientation.signs box27686_16_gram1222_run0 0 0 3 7 (75615993679327) false = box27686_16_gram1222_left := by decide +kernel

private def box27686_16_gram1222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram1222_run0 0 0 3 7 (75615993679327) true).map Grid.toRows)
private def box27686_16_gram1222_right : Option (Grid 12) := box27686_16_gram1222_rightRows.map Grid.ofRows
private theorem box27686_16_gram1222_right_eq : splitChild? row27686Orientation.signs box27686_16_gram1222_run0 0 0 3 7 (75615993679327) true = box27686_16_gram1222_right := by decide +kernel

private def box27686_16_gram1223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1222_left.bind (run row27686Orientation.signs 32 0xa741a490a98080a971a890a8a084a174819391738073874198a087a084a0a4908490a980a940984090a8a08491749783807387a084a0a4908490a9809840807387a084a08493807387a0a940984084a78493a073807387a0a375a07380737031))).map Grid.toRows)
private def box27686_16_gram1223_run0 : Option (Grid 12) := box27686_16_gram1223_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1223_run0_eq : (box27686_16_gram1222_left.bind (run row27686Orientation.signs 32 0xa741a490a98080a971a890a8a084a174819391738073874198a087a084a0a4908490a980a940984090a8a08491749783807387a084a0a4908490a9809840807387a084a08493807387a0a940984084a78493a073807387a0a375a07380737031)) = box27686_16_gram1223_run0 := by decide +kernel

private def box27686_16_gram1223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1223_run0.bind (run row27686Orientation.signs 16 0xa741a490a98080a971a890a8a084a174819391738073874198a087a084a0a490))).map Grid.toRows)
private def box27686_16_gram1223_run32 : Option (Grid 12) := box27686_16_gram1223_run32Rows.map Grid.ofRows
private theorem box27686_16_gram1223_run32_eq : (box27686_16_gram1223_run0.bind (run row27686Orientation.signs 16 0xa741a490a98080a971a890a8a084a174819391738073874198a087a084a0a490)) = box27686_16_gram1223_run32 := by decide +kernel

private theorem box27686_16_gram1223_run : box27686_16_gram1222_left.bind (run row27686Orientation.signs 48 0xa741a490a98080a971a890a8a084a174819391738073874198a087a084a0a4908490a980a940984090a8a08491749783807387a084a0a4908490a9809840807387a084a08493807387a0a940984084a78493a073807387a0a375a07380737031) = box27686_16_gram1223_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xa741a490a98080a971a890a8a084a174819391738073874198a087a084a0a4908490a980a940984090a8a08491749783807387a084a0a4908490a9809840807387a084a08493807387a0a940984084a78493a073807387a0a375a07380737031 box27686_16_gram1223_run0_eq (box27686_16_gram1223_run32_eq)

def box27686_16_gram1223 : Tree 12 := .close 48 0xa741a490a98080a971a890a8a084a174819391738073874198a087a084a0a4908490a980a940984090a8a08491749783807387a084a0a4908490a9809840807387a084a08493807387a0a940984084a78493a073807387a0a375a07380737031
private theorem box27686_16_gram1223_checked : box27686_16_gram1223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1222_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1223_run (by decide +kernel)

private def box27686_16_gram1224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1222_right.bind (run row27686Orientation.signs 3 0x753171a57531))).map Grid.toRows)
private def box27686_16_gram1224_run0 : Option (Grid 12) := box27686_16_gram1224_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1224_run0_eq : (box27686_16_gram1222_right.bind (run row27686Orientation.signs 3 0x753171a57531)) = box27686_16_gram1224_run0 := by decide +kernel

private theorem box27686_16_gram1224_run : box27686_16_gram1222_right.bind (run row27686Orientation.signs 3 0x753171a57531) = box27686_16_gram1224_run0 :=
  box27686_16_gram1224_run0_eq

def box27686_16_gram1224 : Tree 12 := .close 3 0x753171a57531
private theorem box27686_16_gram1224_checked : box27686_16_gram1224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1222_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1224_run (by decide +kernel)

def box27686_16_gram1222 : Tree 12 := .split 7 0xa34140314351547175a1a471a051 3 7 (75615993679327) box27686_16_gram1223 box27686_16_gram1224
private theorem box27686_16_gram1222_checked : box27686_16_gram1222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1221_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1222_run box27686_16_gram1222_left_eq box27686_16_gram1222_right_eq box27686_16_gram1223_checked box27686_16_gram1224_checked

private def box27686_16_gram1225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram1221_right.bind (run row27686Orientation.signs 3 0x753171a575a1))).map Grid.toRows)
private def box27686_16_gram1225_run0 : Option (Grid 12) := box27686_16_gram1225_run0Rows.map Grid.ofRows
private theorem box27686_16_gram1225_run0_eq : (box27686_16_gram1221_right.bind (run row27686Orientation.signs 3 0x753171a575a1)) = box27686_16_gram1225_run0 := by decide +kernel

private theorem box27686_16_gram1225_run : box27686_16_gram1221_right.bind (run row27686Orientation.signs 3 0x753171a575a1) = box27686_16_gram1225_run0 :=
  box27686_16_gram1225_run0_eq

def box27686_16_gram1225 : Tree 12 := .close 3 0x753171a575a1
private theorem box27686_16_gram1225_checked : box27686_16_gram1225.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1221_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram1225_run (by decide +kernel)

def box27686_16_gram1221 : Tree 12 := .split 8 0xa974507375a143719731873175317031 1 10 (137666693116435) box27686_16_gram1222 box27686_16_gram1225
theorem box27686_16_gram1221_checked : box27686_16_gram1221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram1220_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram1221_run box27686_16_gram1221_left_eq box27686_16_gram1221_right_eq box27686_16_gram1222_checked box27686_16_gram1225_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
