module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box15.Bounds

/-! # Gram checks for row 30654 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30654_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram0_right.bind (run row30654Orientation.signs 32 0x64b7b27676a4b46264b7b27676a4b47364b7738576a4b47364b775a6738576a4b47364b775a6738576a4b47364b775a6738576a4b47364b775a6738576a464b775a676a4b47364b7738576a464b775a676a4b47364b7738576a486b764b764a775b6))).map Grid.toRows)
private def box30654_15_gram28_run0 : Option (Grid 12) := box30654_15_gram28_run0Rows.map Grid.ofRows
private theorem box30654_15_gram28_run0_eq : (box30654_15_gram0_right.bind (run row30654Orientation.signs 32 0x64b7b27676a4b46264b7b27676a4b47364b7738576a4b47364b775a6738576a4b47364b775a6738576a4b47364b775a6738576a4b47364b775a6738576a464b775a676a4b47364b7738576a464b775a676a4b47364b7738576a486b764b764a775b6)) = box30654_15_gram28_run0 := by decide +kernel

private def box30654_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram28_run0.bind (run row30654Orientation.signs 17 0x64b7b27676a4b46264b7b27676a4b47364b7738576a4b47364b775a6738576a4b473))).map Grid.toRows)
private def box30654_15_gram28_run32 : Option (Grid 12) := box30654_15_gram28_run32Rows.map Grid.ofRows
private theorem box30654_15_gram28_run32_eq : (box30654_15_gram28_run0.bind (run row30654Orientation.signs 17 0x64b7b27676a4b46264b7b27676a4b47364b7738576a4b47364b775a6738576a4b473)) = box30654_15_gram28_run32 := by decide +kernel

private theorem box30654_15_gram28_run : box30654_15_gram0_right.bind (run row30654Orientation.signs 49 0x64b7b27676a4b46264b7b27676a4b47364b7738576a4b47364b775a6738576a4b47364b775a6738576a4b47364b775a6738576a4b47364b775a6738576a464b775a676a4b47364b7738576a464b775a676a4b47364b7738576a486b764b764a775b6) = box30654_15_gram28_run32 :=
  run_from_eq row30654Orientation.signs 32 17 0x64b7b27676a4b46264b7b27676a4b47364b7738576a4b47364b775a6738576a4b47364b775a6738576a4b47364b775a6738576a4b47364b775a6738576a464b775a676a4b47364b7738576a464b775a676a4b47364b7738576a486b764b764a775b6 box30654_15_gram28_run0_eq (box30654_15_gram28_run32_eq)

private def box30654_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_15_gram28_run32 0 0 6 8 (-83700501587022) false).map Grid.toRows)
private def box30654_15_gram28_left : Option (Grid 12) := box30654_15_gram28_leftRows.map Grid.ofRows
private theorem box30654_15_gram28_left_eq : splitChild? row30654Orientation.signs box30654_15_gram28_run32 0 0 6 8 (-83700501587022) false = box30654_15_gram28_left := by decide +kernel

private def box30654_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_15_gram28_run32 0 0 6 8 (-83700501587022) true).map Grid.toRows)
private def box30654_15_gram28_right : Option (Grid 12) := box30654_15_gram28_rightRows.map Grid.ofRows
private theorem box30654_15_gram28_right_eq : splitChild? row30654Orientation.signs box30654_15_gram28_run32 0 0 6 8 (-83700501587022) true = box30654_15_gram28_right := by decide +kernel

private def box30654_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram28_left.bind (run row30654Orientation.signs 27 0xb364b3a963a843a864b784a764a7ba76b476a476847676a4a384ba748674a764b46263b864b784a764a7a4768476b27676a4a764b462))).map Grid.toRows)
private def box30654_15_gram29_run0 : Option (Grid 12) := box30654_15_gram29_run0Rows.map Grid.ofRows
private theorem box30654_15_gram29_run0_eq : (box30654_15_gram28_left.bind (run row30654Orientation.signs 27 0xb364b3a963a843a864b784a764a7ba76b476a476847676a4a384ba748674a764b46263b864b784a764a7a4768476b27676a4a764b462)) = box30654_15_gram29_run0 := by decide +kernel

private theorem box30654_15_gram29_run : box30654_15_gram28_left.bind (run row30654Orientation.signs 27 0xb364b3a963a843a864b784a764a7ba76b476a476847676a4a384ba748674a764b46263b864b784a764a7a4768476b27676a4a764b462) = box30654_15_gram29_run0 :=
  box30654_15_gram29_run0_eq

def box30654_15_gram29 : Tree 12 := .close 27 0xb364b3a963a843a864b784a764a7ba76b476a476847676a4a384ba748674a764b46263b864b784a764a7a4768476b27676a4a764b462
private theorem box30654_15_gram29_checked : box30654_15_gram29.checkToFrom row30654Orientation.signs (fun _ => false) box30654_15_gram28_left = true :=
  Tree.checkToFrom_close_eq box30654_15_gram29_run (by decide +kernel)

private def box30654_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_15_gram28_right.bind (run row30654Orientation.signs 9 0xb764b46264b742b7b476b27676a464b776a4))).map Grid.toRows)
private def box30654_15_gram30_run0 : Option (Grid 12) := box30654_15_gram30_run0Rows.map Grid.ofRows
private theorem box30654_15_gram30_run0_eq : (box30654_15_gram28_right.bind (run row30654Orientation.signs 9 0xb764b46264b742b7b476b27676a464b776a4)) = box30654_15_gram30_run0 := by decide +kernel

private theorem box30654_15_gram30_run : box30654_15_gram28_right.bind (run row30654Orientation.signs 9 0xb764b46264b742b7b476b27676a464b776a4) = box30654_15_gram30_run0 :=
  box30654_15_gram30_run0_eq

def box30654_15_gram30 : Tree 12 := .close 9 0xb764b46264b742b7b476b27676a464b776a4
private theorem box30654_15_gram30_checked : box30654_15_gram30.checkToFrom row30654Orientation.signs (fun _ => false) box30654_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box30654_15_gram30_run (by decide +kernel)

def box30654_15_gram28 : Tree 12 := .split 49 0x64b7b27676a4b46264b7b27676a4b47364b7738576a4b47364b775a6738576a4b47364b775a6738576a4b47364b775a6738576a4b47364b775a6738576a464b775a676a4b47364b7738576a464b775a676a4b47364b7738576a486b764b764a775b6 6 8 (-83700501587022) box30654_15_gram29 box30654_15_gram30
theorem box30654_15_gram28_checked : box30654_15_gram28.checkToFrom row30654Orientation.signs (fun _ => false) box30654_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box30654_15_gram28_run box30654_15_gram28_left_eq box30654_15_gram28_right_eq box30654_15_gram29_checked box30654_15_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
