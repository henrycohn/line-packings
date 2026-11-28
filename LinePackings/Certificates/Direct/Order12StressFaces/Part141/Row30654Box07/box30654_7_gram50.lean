module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box07.Bounds

/-! # Gram checks for row 30654 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30654_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram0_right.bind (run row30654Orientation.signs 3 0x86b764a7a576))).map Grid.toRows)
private def box30654_7_gram50_run0 : Option (Grid 12) := box30654_7_gram50_run0Rows.map Grid.ofRows
private theorem box30654_7_gram50_run0_eq : (box30654_7_gram0_right.bind (run row30654Orientation.signs 3 0x86b764a7a576)) = box30654_7_gram50_run0 := by decide +kernel

private theorem box30654_7_gram50_run : box30654_7_gram0_right.bind (run row30654Orientation.signs 3 0x86b764a7a576) = box30654_7_gram50_run0 :=
  box30654_7_gram50_run0_eq

private def box30654_7_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram50_run0 0 0 6 8 (-81430220119843) false).map Grid.toRows)
private def box30654_7_gram50_left : Option (Grid 12) := box30654_7_gram50_leftRows.map Grid.ofRows
private theorem box30654_7_gram50_left_eq : splitChild? row30654Orientation.signs box30654_7_gram50_run0 0 0 6 8 (-81430220119843) false = box30654_7_gram50_left := by decide +kernel

private def box30654_7_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram50_run0 0 0 6 8 (-81430220119843) true).map Grid.toRows)
private def box30654_7_gram50_right : Option (Grid 12) := box30654_7_gram50_rightRows.map Grid.ofRows
private theorem box30654_7_gram50_right_eq : splitChild? row30654Orientation.signs box30654_7_gram50_run0 0 0 6 8 (-81430220119843) true = box30654_7_gram50_right := by decide +kernel

private def box30654_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram50_left.bind (run row30654Orientation.signs 32 0x96b764b796a764a742a797b676a4a764976464b796a776a4976464b7b27676a4b46363a864b796a743878476a36576a4b46364b743877386a576847676a4b46264b776a4b46264b7b46264b7b473738663a8a36563a8a576a36576b863b863a8b286))).map Grid.toRows)
private def box30654_7_gram51_run0 : Option (Grid 12) := box30654_7_gram51_run0Rows.map Grid.ofRows
private theorem box30654_7_gram51_run0_eq : (box30654_7_gram50_left.bind (run row30654Orientation.signs 32 0x96b764b796a764a742a797b676a4a764976464b796a776a4976464b7b27676a4b46363a864b796a743878476a36576a4b46364b743877386a576847676a4b46264b776a4b46264b7b46264b7b473738663a8a36563a8a576a36576b863b863a8b286)) = box30654_7_gram51_run0 := by decide +kernel

private def box30654_7_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram51_run0.bind (run row30654Orientation.signs 17 0x96b764b796a764a742a797b676a4a764976464b796a776a4976464b7b27676a4b463))).map Grid.toRows)
private def box30654_7_gram51_run32 : Option (Grid 12) := box30654_7_gram51_run32Rows.map Grid.ofRows
private theorem box30654_7_gram51_run32_eq : (box30654_7_gram51_run0.bind (run row30654Orientation.signs 17 0x96b764b796a764a742a797b676a4a764976464b796a776a4976464b7b27676a4b463)) = box30654_7_gram51_run32 := by decide +kernel

private theorem box30654_7_gram51_run : box30654_7_gram50_left.bind (run row30654Orientation.signs 49 0x96b764b796a764a742a797b676a4a764976464b796a776a4976464b7b27676a4b46363a864b796a743878476a36576a4b46364b743877386a576847676a4b46264b776a4b46264b7b46264b7b473738663a8a36563a8a576a36576b863b863a8b286) = box30654_7_gram51_run32 :=
  run_from_eq row30654Orientation.signs 32 17 0x96b764b796a764a742a797b676a4a764976464b796a776a4976464b7b27676a4b46363a864b796a743878476a36576a4b46364b743877386a576847676a4b46264b776a4b46264b7b46264b7b473738663a8a36563a8a576a36576b863b863a8b286 box30654_7_gram51_run0_eq (box30654_7_gram51_run32_eq)

private def box30654_7_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram51_run32 0 0 6 8 (-102891710757018) false).map Grid.toRows)
private def box30654_7_gram51_left : Option (Grid 12) := box30654_7_gram51_leftRows.map Grid.ofRows
private theorem box30654_7_gram51_left_eq : splitChild? row30654Orientation.signs box30654_7_gram51_run32 0 0 6 8 (-102891710757018) false = box30654_7_gram51_left := by decide +kernel

private def box30654_7_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram51_run32 0 0 6 8 (-102891710757018) true).map Grid.toRows)
private def box30654_7_gram51_right : Option (Grid 12) := box30654_7_gram51_rightRows.map Grid.ofRows
private theorem box30654_7_gram51_right_eq : splitChild? row30654Orientation.signs box30654_7_gram51_run32 0 0 6 8 (-102891710757018) true = box30654_7_gram51_right := by decide +kernel

private def box30654_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram51_left.bind (run row30654Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30654_7_gram52_run0 : Option (Grid 12) := box30654_7_gram52_run0Rows.map Grid.ofRows
private theorem box30654_7_gram52_run0_eq : (box30654_7_gram51_left.bind (run row30654Orientation.signs 1 0x8076)) = box30654_7_gram52_run0 := by decide +kernel

private theorem box30654_7_gram52_run : box30654_7_gram51_left.bind (run row30654Orientation.signs 1 0x8076) = box30654_7_gram52_run0 :=
  box30654_7_gram52_run0_eq

def box30654_7_gram52 : Tree 12 := .close 1 0x8076
private theorem box30654_7_gram52_checked : box30654_7_gram52.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram51_left = true :=
  Tree.checkToFrom_close_eq box30654_7_gram52_run (by decide +kernel)

private def box30654_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram51_right.bind (run row30654Orientation.signs 32 0x321031b521a4b194a2643264b3a964b742b791a7438797b6b5a6b4a67386a4768476b276a17576a4a1749174a7647154ba72ba4263a853a896b764b742b796a797b6b4a654a6a5867586a476b27676a49764a364a264ba42))).map Grid.toRows)
private def box30654_7_gram53_run0 : Option (Grid 12) := box30654_7_gram53_run0Rows.map Grid.ofRows
private theorem box30654_7_gram53_run0_eq : (box30654_7_gram51_right.bind (run row30654Orientation.signs 32 0x321031b521a4b194a2643264b3a964b742b791a7438797b6b5a6b4a67386a4768476b276a17576a4a1749174a7647154ba72ba4263a853a896b764b742b796a797b6b4a654a6a5867586a476b27676a49764a364a264ba42)) = box30654_7_gram53_run0 := by decide +kernel

private def box30654_7_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram53_run0.bind (run row30654Orientation.signs 12 0x321031b521a4b194a2643264b3a964b742b791a7438797b6))).map Grid.toRows)
private def box30654_7_gram53_run32 : Option (Grid 12) := box30654_7_gram53_run32Rows.map Grid.ofRows
private theorem box30654_7_gram53_run32_eq : (box30654_7_gram53_run0.bind (run row30654Orientation.signs 12 0x321031b521a4b194a2643264b3a964b742b791a7438797b6)) = box30654_7_gram53_run32 := by decide +kernel

private theorem box30654_7_gram53_run : box30654_7_gram51_right.bind (run row30654Orientation.signs 44 0x321031b521a4b194a2643264b3a964b742b791a7438797b6b5a6b4a67386a4768476b276a17576a4a1749174a7647154ba72ba4263a853a896b764b742b796a797b6b4a654a6a5867586a476b27676a49764a364a264ba42) = box30654_7_gram53_run32 :=
  run_from_eq row30654Orientation.signs 32 12 0x321031b521a4b194a2643264b3a964b742b791a7438797b6b5a6b4a67386a4768476b276a17576a4a1749174a7647154ba72ba4263a853a896b764b742b796a797b6b4a654a6a5867586a476b27676a49764a364a264ba42 box30654_7_gram53_run0_eq (box30654_7_gram53_run32_eq)

def box30654_7_gram53 : Tree 12 := .close 44 0x321031b521a4b194a2643264b3a964b742b791a7438797b6b5a6b4a67386a4768476b276a17576a4a1749174a7647154ba72ba4263a853a896b764b742b796a797b6b4a654a6a5867586a476b27676a49764a364a264ba42
private theorem box30654_7_gram53_checked : box30654_7_gram53.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram51_right = true :=
  Tree.checkToFrom_close_eq box30654_7_gram53_run (by decide +kernel)

def box30654_7_gram51 : Tree 12 := .split 49 0x96b764b796a764a742a797b676a4a764976464b796a776a4976464b7b27676a4b46363a864b796a743878476a36576a4b46364b743877386a576847676a4b46264b776a4b46264b7b46264b7b473738663a8a36563a8a576a36576b863b863a8b286 6 8 (-102891710757018) box30654_7_gram52 box30654_7_gram53
private theorem box30654_7_gram51_checked : box30654_7_gram51.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram50_left = true :=
  Tree.checkToFrom_split_eq box30654_7_gram51_run box30654_7_gram51_left_eq box30654_7_gram51_right_eq box30654_7_gram52_checked box30654_7_gram53_checked

private def box30654_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram50_right.bind (run row30654Orientation.signs 3 0xb4a7ba85a586))).map Grid.toRows)
private def box30654_7_gram54_run0 : Option (Grid 12) := box30654_7_gram54_run0Rows.map Grid.ofRows
private theorem box30654_7_gram54_run0_eq : (box30654_7_gram50_right.bind (run row30654Orientation.signs 3 0xb4a7ba85a586)) = box30654_7_gram54_run0 := by decide +kernel

private theorem box30654_7_gram54_run : box30654_7_gram50_right.bind (run row30654Orientation.signs 3 0xb4a7ba85a586) = box30654_7_gram54_run0 :=
  box30654_7_gram54_run0_eq

private def box30654_7_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram54_run0 0 0 6 7 (160344178163677) false).map Grid.toRows)
private def box30654_7_gram54_left : Option (Grid 12) := box30654_7_gram54_leftRows.map Grid.ofRows
private theorem box30654_7_gram54_left_eq : splitChild? row30654Orientation.signs box30654_7_gram54_run0 0 0 6 7 (160344178163677) false = box30654_7_gram54_left := by decide +kernel

private def box30654_7_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_7_gram54_run0 0 0 6 7 (160344178163677) true).map Grid.toRows)
private def box30654_7_gram54_right : Option (Grid 12) := box30654_7_gram54_rightRows.map Grid.ofRows
private theorem box30654_7_gram54_right_eq : splitChild? row30654Orientation.signs box30654_7_gram54_run0 0 0 6 7 (160344178163677) true = box30654_7_gram54_right := by decide +kernel

private def box30654_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram54_left.bind (run row30654Orientation.signs 32 0x96b796a797b6976476b964b996b796a797b676a4976496b764b796a764a797b676a4a764976496b764b796a797b6a47676a4976464b796a7a47676a4976464b796a776a464b7b4a664b7))).map Grid.toRows)
private def box30654_7_gram55_run0 : Option (Grid 12) := box30654_7_gram55_run0Rows.map Grid.ofRows
private theorem box30654_7_gram55_run0_eq : (box30654_7_gram54_left.bind (run row30654Orientation.signs 32 0x96b796a797b6976476b964b996b796a797b676a4976496b764b796a764a797b676a4a764976496b764b796a797b6a47676a4976464b796a7a47676a4976464b796a776a464b7b4a664b7)) = box30654_7_gram55_run0 := by decide +kernel

private def box30654_7_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram55_run0.bind (run row30654Orientation.signs 5 0x96b796a797b6976476b9))).map Grid.toRows)
private def box30654_7_gram55_run32 : Option (Grid 12) := box30654_7_gram55_run32Rows.map Grid.ofRows
private theorem box30654_7_gram55_run32_eq : (box30654_7_gram55_run0.bind (run row30654Orientation.signs 5 0x96b796a797b6976476b9)) = box30654_7_gram55_run32 := by decide +kernel

private theorem box30654_7_gram55_run : box30654_7_gram54_left.bind (run row30654Orientation.signs 37 0x96b796a797b6976476b964b996b796a797b676a4976496b764b796a764a797b676a4a764976496b764b796a797b6a47676a4976464b796a7a47676a4976464b796a776a464b7b4a664b7) = box30654_7_gram55_run32 :=
  run_from_eq row30654Orientation.signs 32 5 0x96b796a797b6976476b964b996b796a797b676a4976496b764b796a764a797b676a4a764976496b764b796a797b6a47676a4976464b796a7a47676a4976464b796a776a464b7b4a664b7 box30654_7_gram55_run0_eq (box30654_7_gram55_run32_eq)

def box30654_7_gram55 : Tree 12 := .close 37 0x96b796a797b6976476b964b996b796a797b676a4976496b764b796a764a797b676a4a764976496b764b796a797b6a47676a4976464b796a7a47676a4976464b796a776a464b7b4a664b7
private theorem box30654_7_gram55_checked : box30654_7_gram55.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram54_left = true :=
  Tree.checkToFrom_close_eq box30654_7_gram55_run (by decide +kernel)

private def box30654_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_7_gram54_right.bind (run row30654Orientation.signs 1 0xa576))).map Grid.toRows)
private def box30654_7_gram56_run0 : Option (Grid 12) := box30654_7_gram56_run0Rows.map Grid.ofRows
private theorem box30654_7_gram56_run0_eq : (box30654_7_gram54_right.bind (run row30654Orientation.signs 1 0xa576)) = box30654_7_gram56_run0 := by decide +kernel

private theorem box30654_7_gram56_run : box30654_7_gram54_right.bind (run row30654Orientation.signs 1 0xa576) = box30654_7_gram56_run0 :=
  box30654_7_gram56_run0_eq

def box30654_7_gram56 : Tree 12 := .close 1 0xa576
private theorem box30654_7_gram56_checked : box30654_7_gram56.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram54_right = true :=
  Tree.checkToFrom_close_eq box30654_7_gram56_run (by decide +kernel)

def box30654_7_gram54 : Tree 12 := .split 3 0xb4a7ba85a586 6 7 (160344178163677) box30654_7_gram55 box30654_7_gram56
private theorem box30654_7_gram54_checked : box30654_7_gram54.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram50_right = true :=
  Tree.checkToFrom_split_eq box30654_7_gram54_run box30654_7_gram54_left_eq box30654_7_gram54_right_eq box30654_7_gram55_checked box30654_7_gram56_checked

def box30654_7_gram50 : Tree 12 := .split 3 0x86b764a7a576 6 8 (-81430220119843) box30654_7_gram51 box30654_7_gram54
theorem box30654_7_gram50_checked : box30654_7_gram50.checkToFrom row30654Orientation.signs (fun _ => false) box30654_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box30654_7_gram50_run box30654_7_gram50_left_eq box30654_7_gram50_right_eq box30654_7_gram51_checked box30654_7_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
