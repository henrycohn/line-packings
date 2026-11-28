module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box08.Bounds

/-! # Gram checks for row 30654 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30654_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram0_right.bind (run row30654Orientation.signs 4 0x86b796a764a7a576))).map Grid.toRows)
private def box30654_8_gram48_run0 : Option (Grid 12) := box30654_8_gram48_run0Rows.map Grid.ofRows
private theorem box30654_8_gram48_run0_eq : (box30654_8_gram0_right.bind (run row30654Orientation.signs 4 0x86b796a764a7a576)) = box30654_8_gram48_run0 := by decide +kernel

private theorem box30654_8_gram48_run : box30654_8_gram0_right.bind (run row30654Orientation.signs 4 0x86b796a764a7a576) = box30654_8_gram48_run0 :=
  box30654_8_gram48_run0_eq

private def box30654_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram48_run0 0 0 6 8 (-81307731283696) false).map Grid.toRows)
private def box30654_8_gram48_left : Option (Grid 12) := box30654_8_gram48_leftRows.map Grid.ofRows
private theorem box30654_8_gram48_left_eq : splitChild? row30654Orientation.signs box30654_8_gram48_run0 0 0 6 8 (-81307731283696) false = box30654_8_gram48_left := by decide +kernel

private def box30654_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram48_run0 0 0 6 8 (-81307731283696) true).map Grid.toRows)
private def box30654_8_gram48_right : Option (Grid 12) := box30654_8_gram48_rightRows.map Grid.ofRows
private theorem box30654_8_gram48_right_eq : splitChild? row30654Orientation.signs box30654_8_gram48_run0 0 0 6 8 (-81307731283696) true = box30654_8_gram48_right := by decide +kernel

private def box30654_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram48_left.bind (run row30654Orientation.signs 32 0x76b996b796a797b676a49764a49296b764b792b742b796a764a742a797b6a476b27676a4a7649764a26496b764b796a764a797b6b476a47676a4a764976496b764b796a764a776a4a764976464b796a776a49764b46364b7438797b67386847676a4b46264b7b46264b7b47363a87386a36563a8a576a36576b863b863a8b286))).map Grid.toRows)
private def box30654_8_gram49_run0 : Option (Grid 12) := box30654_8_gram49_run0Rows.map Grid.ofRows
private theorem box30654_8_gram49_run0_eq : (box30654_8_gram48_left.bind (run row30654Orientation.signs 32 0x76b996b796a797b676a49764a49296b764b792b742b796a764a742a797b6a476b27676a4a7649764a26496b764b796a764a797b6b476a47676a4a764976496b764b796a764a776a4a764976464b796a776a49764b46364b7438797b67386847676a4b46264b7b46264b7b47363a87386a36563a8a576a36576b863b863a8b286)) = box30654_8_gram49_run0 := by decide +kernel

private def box30654_8_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram49_run0.bind (run row30654Orientation.signs 32 0x76b996b796a797b676a49764a49296b764b792b742b796a764a742a797b6a476b27676a4a7649764a26496b764b796a764a797b6b476a47676a4a764976496b7))).map Grid.toRows)
private def box30654_8_gram49_run32 : Option (Grid 12) := box30654_8_gram49_run32Rows.map Grid.ofRows
private theorem box30654_8_gram49_run32_eq : (box30654_8_gram49_run0.bind (run row30654Orientation.signs 32 0x76b996b796a797b676a49764a49296b764b792b742b796a764a742a797b6a476b27676a4a7649764a26496b764b796a764a797b6b476a47676a4a764976496b7)) = box30654_8_gram49_run32 := by decide +kernel

private theorem box30654_8_gram49_run : box30654_8_gram48_left.bind (run row30654Orientation.signs 64 0x76b996b796a797b676a49764a49296b764b792b742b796a764a742a797b6a476b27676a4a7649764a26496b764b796a764a797b6b476a47676a4a764976496b764b796a764a776a4a764976464b796a776a49764b46364b7438797b67386847676a4b46264b7b46264b7b47363a87386a36563a8a576a36576b863b863a8b286) = box30654_8_gram49_run32 :=
  run_from_eq row30654Orientation.signs 32 32 0x76b996b796a797b676a49764a49296b764b792b742b796a764a742a797b6a476b27676a4a7649764a26496b764b796a764a797b6b476a47676a4a764976496b764b796a764a776a4a764976464b796a776a49764b46364b7438797b67386847676a4b46264b7b46264b7b47363a87386a36563a8a576a36576b863b863a8b286 box30654_8_gram49_run0_eq (box30654_8_gram49_run32_eq)

def box30654_8_gram49 : Tree 12 := .close 64 0x76b996b796a797b676a49764a49296b764b792b742b796a764a742a797b6a476b27676a4a7649764a26496b764b796a764a797b6b476a47676a4a764976496b764b796a764a776a4a764976464b796a776a49764b46364b7438797b67386847676a4b46264b7b46264b7b47363a87386a36563a8a576a36576b863b863a8b286
private theorem box30654_8_gram49_checked : box30654_8_gram49.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram48_left = true :=
  Tree.checkToFrom_close_eq box30654_8_gram49_run (by decide +kernel)

private theorem box30654_8_gram50_run : box30654_8_gram48_right.bind (run row30654Orientation.signs 0 0x0) = box30654_8_gram48_right :=
  run_from_zero row30654Orientation.signs 0 box30654_8_gram48_right

private def box30654_8_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram48_right 0 0 6 7 (160892363325204) false).map Grid.toRows)
private def box30654_8_gram50_left : Option (Grid 12) := box30654_8_gram50_leftRows.map Grid.ofRows
private theorem box30654_8_gram50_left_eq : splitChild? row30654Orientation.signs box30654_8_gram48_right 0 0 6 7 (160892363325204) false = box30654_8_gram50_left := by decide +kernel

private def box30654_8_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_8_gram48_right 0 0 6 7 (160892363325204) true).map Grid.toRows)
private def box30654_8_gram50_right : Option (Grid 12) := box30654_8_gram50_rightRows.map Grid.ofRows
private theorem box30654_8_gram50_right_eq : splitChild? row30654Orientation.signs box30654_8_gram48_right 0 0 6 7 (160892363325204) true = box30654_8_gram50_right := by decide +kernel

private def box30654_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram50_left.bind (run row30654Orientation.signs 32 0xa764a49264b996b792b796a742a7b29797b6a476b27676a4a764976496b764b792b796a764a792a797b6a47676a4a764976496b764b796a797b6a47676a4976464b796a776a4976464b7b46264b7b49797b6b276))).map Grid.toRows)
private def box30654_8_gram51_run0 : Option (Grid 12) := box30654_8_gram51_run0Rows.map Grid.ofRows
private theorem box30654_8_gram51_run0_eq : (box30654_8_gram50_left.bind (run row30654Orientation.signs 32 0xa764a49264b996b792b796a742a7b29797b6a476b27676a4a764976496b764b792b796a764a792a797b6a47676a4a764976496b764b796a797b6a47676a4976464b796a776a4976464b7b46264b7b49797b6b276)) = box30654_8_gram51_run0 := by decide +kernel

private def box30654_8_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram51_run0.bind (run row30654Orientation.signs 10 0xa764a49264b996b792b796a742a7b29797b6a476))).map Grid.toRows)
private def box30654_8_gram51_run32 : Option (Grid 12) := box30654_8_gram51_run32Rows.map Grid.ofRows
private theorem box30654_8_gram51_run32_eq : (box30654_8_gram51_run0.bind (run row30654Orientation.signs 10 0xa764a49264b996b792b796a742a7b29797b6a476)) = box30654_8_gram51_run32 := by decide +kernel

private theorem box30654_8_gram51_run : box30654_8_gram50_left.bind (run row30654Orientation.signs 42 0xa764a49264b996b792b796a742a7b29797b6a476b27676a4a764976496b764b792b796a764a792a797b6a47676a4a764976496b764b796a797b6a47676a4976464b796a776a4976464b7b46264b7b49797b6b276) = box30654_8_gram51_run32 :=
  run_from_eq row30654Orientation.signs 32 10 0xa764a49264b996b792b796a742a7b29797b6a476b27676a4a764976496b764b792b796a764a792a797b6a47676a4a764976496b764b796a797b6a47676a4976464b796a776a4976464b7b46264b7b49797b6b276 box30654_8_gram51_run0_eq (box30654_8_gram51_run32_eq)

def box30654_8_gram51 : Tree 12 := .close 42 0xa764a49264b996b792b796a742a7b29797b6a476b27676a4a764976496b764b792b796a764a792a797b6a47676a4a764976496b764b796a797b6a47676a4976464b796a776a4976464b7b46264b7b49797b6b276
private theorem box30654_8_gram51_checked : box30654_8_gram51.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram50_left = true :=
  Tree.checkToFrom_close_eq box30654_8_gram51_run (by decide +kernel)

private def box30654_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_8_gram50_right.bind (run row30654Orientation.signs 1 0xa576))).map Grid.toRows)
private def box30654_8_gram52_run0 : Option (Grid 12) := box30654_8_gram52_run0Rows.map Grid.ofRows
private theorem box30654_8_gram52_run0_eq : (box30654_8_gram50_right.bind (run row30654Orientation.signs 1 0xa576)) = box30654_8_gram52_run0 := by decide +kernel

private theorem box30654_8_gram52_run : box30654_8_gram50_right.bind (run row30654Orientation.signs 1 0xa576) = box30654_8_gram52_run0 :=
  box30654_8_gram52_run0_eq

def box30654_8_gram52 : Tree 12 := .close 1 0xa576
private theorem box30654_8_gram52_checked : box30654_8_gram52.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram50_right = true :=
  Tree.checkToFrom_close_eq box30654_8_gram52_run (by decide +kernel)

def box30654_8_gram50 : Tree 12 := .split 0 0x0 6 7 (160892363325204) box30654_8_gram51 box30654_8_gram52
private theorem box30654_8_gram50_checked : box30654_8_gram50.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram48_right = true :=
  Tree.checkToFrom_split_eq box30654_8_gram50_run box30654_8_gram50_left_eq box30654_8_gram50_right_eq box30654_8_gram51_checked box30654_8_gram52_checked

def box30654_8_gram48 : Tree 12 := .split 4 0x86b796a764a7a576 6 8 (-81307731283696) box30654_8_gram49 box30654_8_gram50
theorem box30654_8_gram48_checked : box30654_8_gram48.checkToFrom row30654Orientation.signs (fun _ => false) box30654_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box30654_8_gram48_run box30654_8_gram48_left_eq box30654_8_gram48_right_eq box30654_8_gram49_checked box30654_8_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
