module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box04.Bounds

/-! # Gram checks for row 30654 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30654_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram0_right.bind (run row30654Orientation.signs 1 0x64a7))).map Grid.toRows)
private def box30654_4_gram50_run0 : Option (Grid 12) := box30654_4_gram50_run0Rows.map Grid.ofRows
private theorem box30654_4_gram50_run0_eq : (box30654_4_gram0_right.bind (run row30654Orientation.signs 1 0x64a7)) = box30654_4_gram50_run0 := by decide +kernel

private theorem box30654_4_gram50_run : box30654_4_gram0_right.bind (run row30654Orientation.signs 1 0x64a7) = box30654_4_gram50_run0 :=
  box30654_4_gram50_run0_eq

private def box30654_4_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram50_run0 0 0 6 8 (-81782999132097) false).map Grid.toRows)
private def box30654_4_gram50_left : Option (Grid 12) := box30654_4_gram50_leftRows.map Grid.ofRows
private theorem box30654_4_gram50_left_eq : splitChild? row30654Orientation.signs box30654_4_gram50_run0 0 0 6 8 (-81782999132097) false = box30654_4_gram50_left := by decide +kernel

private def box30654_4_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram50_run0 0 0 6 8 (-81782999132097) true).map Grid.toRows)
private def box30654_4_gram50_right : Option (Grid 12) := box30654_4_gram50_rightRows.map Grid.ofRows
private theorem box30654_4_gram50_right_eq : splitChild? row30654Orientation.signs box30654_4_gram50_run0 0 0 6 8 (-81782999132097) true = box30654_4_gram50_right := by decide +kernel

private def box30654_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram50_left.bind (run row30654Orientation.signs 1 0x63b8))).map Grid.toRows)
private def box30654_4_gram51_run0 : Option (Grid 12) := box30654_4_gram51_run0Rows.map Grid.ofRows
private theorem box30654_4_gram51_run0_eq : (box30654_4_gram50_left.bind (run row30654Orientation.signs 1 0x63b8)) = box30654_4_gram51_run0 := by decide +kernel

private theorem box30654_4_gram51_run : box30654_4_gram50_left.bind (run row30654Orientation.signs 1 0x63b8) = box30654_4_gram51_run0 :=
  box30654_4_gram51_run0_eq

private def box30654_4_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram51_run0 0 0 6 7 (147517375200023) false).map Grid.toRows)
private def box30654_4_gram51_left : Option (Grid 12) := box30654_4_gram51_leftRows.map Grid.ofRows
private theorem box30654_4_gram51_left_eq : splitChild? row30654Orientation.signs box30654_4_gram51_run0 0 0 6 7 (147517375200023) false = box30654_4_gram51_left := by decide +kernel

private def box30654_4_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram51_run0 0 0 6 7 (147517375200023) true).map Grid.toRows)
private def box30654_4_gram51_right : Option (Grid 12) := box30654_4_gram51_rightRows.map Grid.ofRows
private theorem box30654_4_gram51_right_eq : splitChild? row30654Orientation.signs box30654_4_gram51_run0 0 0 6 7 (147517375200023) true = box30654_4_gram51_right := by decide +kernel

private def box30654_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram51_left.bind (run row30654Orientation.signs 12 0x43868476867463a864b7a3b6b4a6ba4263a886b764b7b276))).map Grid.toRows)
private def box30654_4_gram52_run0 : Option (Grid 12) := box30654_4_gram52_run0Rows.map Grid.ofRows
private theorem box30654_4_gram52_run0_eq : (box30654_4_gram51_left.bind (run row30654Orientation.signs 12 0x43868476867463a864b7a3b6b4a6ba4263a886b764b7b276)) = box30654_4_gram52_run0 := by decide +kernel

private theorem box30654_4_gram52_run : box30654_4_gram51_left.bind (run row30654Orientation.signs 12 0x43868476867463a864b7a3b6b4a6ba4263a886b764b7b276) = box30654_4_gram52_run0 :=
  box30654_4_gram52_run0_eq

private def box30654_4_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram52_run0 0 0 6 8 (-108686601697240) false).map Grid.toRows)
private def box30654_4_gram52_left : Option (Grid 12) := box30654_4_gram52_leftRows.map Grid.ofRows
private theorem box30654_4_gram52_left_eq : splitChild? row30654Orientation.signs box30654_4_gram52_run0 0 0 6 8 (-108686601697240) false = box30654_4_gram52_left := by decide +kernel

private def box30654_4_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram52_run0 0 0 6 8 (-108686601697240) true).map Grid.toRows)
private def box30654_4_gram52_right : Option (Grid 12) := box30654_4_gram52_rightRows.map Grid.ofRows
private theorem box30654_4_gram52_right_eq : splitChild? row30654Orientation.signs box30654_4_gram52_run0 0 0 6 8 (-108686601697240) true = box30654_4_gram52_right := by decide +kernel

private def box30654_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram52_left.bind (run row30654Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30654_4_gram53_run0 : Option (Grid 12) := box30654_4_gram53_run0Rows.map Grid.ofRows
private theorem box30654_4_gram53_run0_eq : (box30654_4_gram52_left.bind (run row30654Orientation.signs 1 0x8076)) = box30654_4_gram53_run0 := by decide +kernel

private theorem box30654_4_gram53_run : box30654_4_gram52_left.bind (run row30654Orientation.signs 1 0x8076) = box30654_4_gram53_run0 :=
  box30654_4_gram53_run0_eq

def box30654_4_gram53 : Tree 12 := .close 1 0x8076
private theorem box30654_4_gram53_checked : box30654_4_gram53.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram52_left = true :=
  Tree.checkToFrom_close_eq box30654_4_gram53_run (by decide +kernel)

private def box30654_4_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram52_right.bind (run row30654Orientation.signs 14 0xb3a954a6a364ba72ba4263a864a742a7b4a6a586a764a364a264ba42))).map Grid.toRows)
private def box30654_4_gram54_run0 : Option (Grid 12) := box30654_4_gram54_run0Rows.map Grid.ofRows
private theorem box30654_4_gram54_run0_eq : (box30654_4_gram52_right.bind (run row30654Orientation.signs 14 0xb3a954a6a364ba72ba4263a864a742a7b4a6a586a764a364a264ba42)) = box30654_4_gram54_run0 := by decide +kernel

private theorem box30654_4_gram54_run : box30654_4_gram52_right.bind (run row30654Orientation.signs 14 0xb3a954a6a364ba72ba4263a864a742a7b4a6a586a764a364a264ba42) = box30654_4_gram54_run0 :=
  box30654_4_gram54_run0_eq

private def box30654_4_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram54_run0 0 0 6 7 (129643688250283) false).map Grid.toRows)
private def box30654_4_gram54_left : Option (Grid 12) := box30654_4_gram54_leftRows.map Grid.ofRows
private theorem box30654_4_gram54_left_eq : splitChild? row30654Orientation.signs box30654_4_gram54_run0 0 0 6 7 (129643688250283) false = box30654_4_gram54_left := by decide +kernel

private def box30654_4_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram54_run0 0 0 6 7 (129643688250283) true).map Grid.toRows)
private def box30654_4_gram54_right : Option (Grid 12) := box30654_4_gram54_rightRows.map Grid.ofRows
private theorem box30654_4_gram54_right_eq : splitChild? row30654Orientation.signs box30654_4_gram54_run0 0 0 6 7 (129643688250283) true = box30654_4_gram54_right := by decide +kernel

private def box30654_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram54_left.bind (run row30654Orientation.signs 32 0x321031b532a421a4a364b1433120b3a94387a2b6b5a6a4768476a175a165b174326471546143b462ba42a74221303120a4b964b742b74387a2b632b675867386ba76b4768476b276))).map Grid.toRows)
private def box30654_4_gram55_run0 : Option (Grid 12) := box30654_4_gram55_run0Rows.map Grid.ofRows
private theorem box30654_4_gram55_run0_eq : (box30654_4_gram54_left.bind (run row30654Orientation.signs 32 0x321031b532a421a4a364b1433120b3a94387a2b6b5a6a4768476a175a165b174326471546143b462ba42a74221303120a4b964b742b74387a2b632b675867386ba76b4768476b276)) = box30654_4_gram55_run0 := by decide +kernel

private def box30654_4_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram55_run0.bind (run row30654Orientation.signs 4 0x321031b532a421a4))).map Grid.toRows)
private def box30654_4_gram55_run32 : Option (Grid 12) := box30654_4_gram55_run32Rows.map Grid.ofRows
private theorem box30654_4_gram55_run32_eq : (box30654_4_gram55_run0.bind (run row30654Orientation.signs 4 0x321031b532a421a4)) = box30654_4_gram55_run32 := by decide +kernel

private theorem box30654_4_gram55_run : box30654_4_gram54_left.bind (run row30654Orientation.signs 36 0x321031b532a421a4a364b1433120b3a94387a2b6b5a6a4768476a175a165b174326471546143b462ba42a74221303120a4b964b742b74387a2b632b675867386ba76b4768476b276) = box30654_4_gram55_run32 :=
  run_from_eq row30654Orientation.signs 32 4 0x321031b532a421a4a364b1433120b3a94387a2b6b5a6a4768476a175a165b174326471546143b462ba42a74221303120a4b964b742b74387a2b632b675867386ba76b4768476b276 box30654_4_gram55_run0_eq (box30654_4_gram55_run32_eq)

def box30654_4_gram55 : Tree 12 := .close 36 0x321031b532a421a4a364b1433120b3a94387a2b6b5a6a4768476a175a165b174326471546143b462ba42a74221303120a4b964b742b74387a2b632b675867386ba76b4768476b276
private theorem box30654_4_gram55_checked : box30654_4_gram55.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram54_left = true :=
  Tree.checkToFrom_close_eq box30654_4_gram55_run (by decide +kernel)

private def box30654_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram54_right.bind (run row30654Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30654_4_gram56_run0 : Option (Grid 12) := box30654_4_gram56_run0Rows.map Grid.ofRows
private theorem box30654_4_gram56_run0_eq : (box30654_4_gram54_right.bind (run row30654Orientation.signs 1 0x8076)) = box30654_4_gram56_run0 := by decide +kernel

private theorem box30654_4_gram56_run : box30654_4_gram54_right.bind (run row30654Orientation.signs 1 0x8076) = box30654_4_gram56_run0 :=
  box30654_4_gram56_run0_eq

def box30654_4_gram56 : Tree 12 := .close 1 0x8076
private theorem box30654_4_gram56_checked : box30654_4_gram56.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram54_right = true :=
  Tree.checkToFrom_close_eq box30654_4_gram56_run (by decide +kernel)

def box30654_4_gram54 : Tree 12 := .split 14 0xb3a954a6a364ba72ba4263a864a742a7b4a6a586a764a364a264ba42 6 7 (129643688250283) box30654_4_gram55 box30654_4_gram56
private theorem box30654_4_gram54_checked : box30654_4_gram54.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram52_right = true :=
  Tree.checkToFrom_split_eq box30654_4_gram54_run box30654_4_gram54_left_eq box30654_4_gram54_right_eq box30654_4_gram55_checked box30654_4_gram56_checked

def box30654_4_gram52 : Tree 12 := .split 12 0x43868476867463a864b7a3b6b4a6ba4263a886b764b7b276 6 8 (-108686601697240) box30654_4_gram53 box30654_4_gram54
private theorem box30654_4_gram52_checked : box30654_4_gram52.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram51_left = true :=
  Tree.checkToFrom_split_eq box30654_4_gram52_run box30654_4_gram52_left_eq box30654_4_gram52_right_eq box30654_4_gram53_checked box30654_4_gram54_checked

private def box30654_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram51_right.bind (run row30654Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30654_4_gram57_run0 : Option (Grid 12) := box30654_4_gram57_run0Rows.map Grid.ofRows
private theorem box30654_4_gram57_run0_eq : (box30654_4_gram51_right.bind (run row30654Orientation.signs 1 0x8076)) = box30654_4_gram57_run0 := by decide +kernel

private theorem box30654_4_gram57_run : box30654_4_gram51_right.bind (run row30654Orientation.signs 1 0x8076) = box30654_4_gram57_run0 :=
  box30654_4_gram57_run0_eq

def box30654_4_gram57 : Tree 12 := .close 1 0x8076
private theorem box30654_4_gram57_checked : box30654_4_gram57.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram51_right = true :=
  Tree.checkToFrom_close_eq box30654_4_gram57_run (by decide +kernel)

def box30654_4_gram51 : Tree 12 := .split 1 0x63b8 6 7 (147517375200023) box30654_4_gram52 box30654_4_gram57
private theorem box30654_4_gram51_checked : box30654_4_gram51.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram50_left = true :=
  Tree.checkToFrom_split_eq box30654_4_gram51_run box30654_4_gram51_left_eq box30654_4_gram51_right_eq box30654_4_gram52_checked box30654_4_gram57_checked

private def box30654_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram50_right.bind (run row30654Orientation.signs 4 0xb4a7ba85a5866385))).map Grid.toRows)
private def box30654_4_gram58_run0 : Option (Grid 12) := box30654_4_gram58_run0Rows.map Grid.ofRows
private theorem box30654_4_gram58_run0_eq : (box30654_4_gram50_right.bind (run row30654Orientation.signs 4 0xb4a7ba85a5866385)) = box30654_4_gram58_run0 := by decide +kernel

private theorem box30654_4_gram58_run : box30654_4_gram50_right.bind (run row30654Orientation.signs 4 0xb4a7ba85a5866385) = box30654_4_gram58_run0 :=
  box30654_4_gram58_run0_eq

private def box30654_4_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram58_run0 0 0 6 7 (158702531986860) false).map Grid.toRows)
private def box30654_4_gram58_left : Option (Grid 12) := box30654_4_gram58_leftRows.map Grid.ofRows
private theorem box30654_4_gram58_left_eq : splitChild? row30654Orientation.signs box30654_4_gram58_run0 0 0 6 7 (158702531986860) false = box30654_4_gram58_left := by decide +kernel

private def box30654_4_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram58_run0 0 0 6 7 (158702531986860) true).map Grid.toRows)
private def box30654_4_gram58_right : Option (Grid 12) := box30654_4_gram58_rightRows.map Grid.ofRows
private theorem box30654_4_gram58_right_eq : splitChild? row30654Orientation.signs box30654_4_gram58_run0 0 0 6 7 (158702531986860) true = box30654_4_gram58_right := by decide +kernel

private def box30654_4_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram58_left.bind (run row30654Orientation.signs 28 0xa26464b742b764a7b4a6b27676a4ba4264b742b7b4a676a4a76464b7b27676a4ba4264b7b27676a464b764a776a4a764a26464b7b4a664b7))).map Grid.toRows)
private def box30654_4_gram59_run0 : Option (Grid 12) := box30654_4_gram59_run0Rows.map Grid.ofRows
private theorem box30654_4_gram59_run0_eq : (box30654_4_gram58_left.bind (run row30654Orientation.signs 28 0xa26464b742b764a7b4a6b27676a4ba4264b742b7b4a676a4a76464b7b27676a4ba4264b7b27676a464b764a776a4a764a26464b7b4a664b7)) = box30654_4_gram59_run0 := by decide +kernel

private theorem box30654_4_gram59_run : box30654_4_gram58_left.bind (run row30654Orientation.signs 28 0xa26464b742b764a7b4a6b27676a4ba4264b742b7b4a676a4a76464b7b27676a4ba4264b7b27676a464b764a776a4a764a26464b7b4a664b7) = box30654_4_gram59_run0 :=
  box30654_4_gram59_run0_eq

private def box30654_4_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram59_run0 0 0 6 8 (-49843969530004) false).map Grid.toRows)
private def box30654_4_gram59_left : Option (Grid 12) := box30654_4_gram59_leftRows.map Grid.ofRows
private theorem box30654_4_gram59_left_eq : splitChild? row30654Orientation.signs box30654_4_gram59_run0 0 0 6 8 (-49843969530004) false = box30654_4_gram59_left := by decide +kernel

private def box30654_4_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram59_run0 0 0 6 8 (-49843969530004) true).map Grid.toRows)
private def box30654_4_gram59_right : Option (Grid 12) := box30654_4_gram59_rightRows.map Grid.ofRows
private theorem box30654_4_gram59_right_eq : splitChild? row30654Orientation.signs box30654_4_gram59_run0 0 0 6 8 (-49843969530004) true = box30654_4_gram59_right := by decide +kernel

private def box30654_4_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram59_left.bind (run row30654Orientation.signs 32 0xa4b996b764b796a764a797b676a4a7649764ba72a4b996b764b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a797b6b27676a49764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a7b27676a4a7649764a264ba72a4b964b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a797b6b27676a4a7649764a264ba72a4b964b742b796a764a7b27676a4a7649764a264ba72a4b964b742b796a764a7b27676a4a7649764a264ba72a4b963b864b742b796a764a742a7b4a6ba86a586b27676a4a764ba72))).map Grid.toRows)
private def box30654_4_gram60_run0 : Option (Grid 12) := box30654_4_gram60_run0Rows.map Grid.ofRows
private theorem box30654_4_gram60_run0_eq : (box30654_4_gram59_left.bind (run row30654Orientation.signs 32 0xa4b996b764b796a764a797b676a4a7649764ba72a4b996b764b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a797b6b27676a49764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a7b27676a4a7649764a264ba72a4b964b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a797b6b27676a4a7649764a264ba72a4b964b742b796a764a7b27676a4a7649764a264ba72a4b964b742b796a764a7b27676a4a7649764a264ba72a4b963b864b742b796a764a742a7b4a6ba86a586b27676a4a764ba72)) = box30654_4_gram60_run0 := by decide +kernel

private def box30654_4_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram60_run0.bind (run row30654Orientation.signs 32 0xa4b996b764b796a764a797b676a4a7649764ba72a4b996b764b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a797b6b27676a49764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a7b27676a4a7649764a264ba72a4b964b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a797b6b27676a4a7649764a264ba72a4b964b742b796a7))).map Grid.toRows)
private def box30654_4_gram60_run32 : Option (Grid 12) := box30654_4_gram60_run32Rows.map Grid.ofRows
private theorem box30654_4_gram60_run32_eq : (box30654_4_gram60_run0.bind (run row30654Orientation.signs 32 0xa4b996b764b796a764a797b676a4a7649764ba72a4b996b764b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a797b6b27676a49764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a7b27676a4a7649764a264ba72a4b964b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a797b6b27676a4a7649764a264ba72a4b964b742b796a7)) = box30654_4_gram60_run32 := by decide +kernel

private def box30654_4_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram60_run32.bind (run row30654Orientation.signs 32 0xa4b996b764b796a764a797b676a4a7649764ba72a4b996b764b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a797b6b27676a49764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a7b27676a4a7649764a264ba72a4b964b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a797b6b27676a4a7649764a264))).map Grid.toRows)
private def box30654_4_gram60_run64 : Option (Grid 12) := box30654_4_gram60_run64Rows.map Grid.ofRows
private theorem box30654_4_gram60_run64_eq : (box30654_4_gram60_run32.bind (run row30654Orientation.signs 32 0xa4b996b764b796a764a797b676a4a7649764ba72a4b996b764b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a797b6b27676a49764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a7b27676a4a7649764a264ba72a4b964b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a797b6b27676a4a7649764a264)) = box30654_4_gram60_run64 := by decide +kernel

private def box30654_4_gram60_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram60_run64.bind (run row30654Orientation.signs 32 0xa4b996b764b796a764a797b676a4a7649764ba72a4b996b764b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a797b6b27676a49764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a7))).map Grid.toRows)
private def box30654_4_gram60_run96 : Option (Grid 12) := box30654_4_gram60_run96Rows.map Grid.ofRows
private theorem box30654_4_gram60_run96_eq : (box30654_4_gram60_run64.bind (run row30654Orientation.signs 32 0xa4b996b764b796a764a797b676a4a7649764ba72a4b996b764b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a797b6b27676a49764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a7)) = box30654_4_gram60_run96 := by decide +kernel

private def box30654_4_gram60_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram60_run96.bind (run row30654Orientation.signs 20 0xa4b996b764b796a764a797b676a4a7649764ba72a4b996b764b796a764a797b6b27676a4a7649764))).map Grid.toRows)
private def box30654_4_gram60_run128 : Option (Grid 12) := box30654_4_gram60_run128Rows.map Grid.ofRows
private theorem box30654_4_gram60_run128_eq : (box30654_4_gram60_run96.bind (run row30654Orientation.signs 20 0xa4b996b764b796a764a797b676a4a7649764ba72a4b996b764b796a764a797b6b27676a4a7649764)) = box30654_4_gram60_run128 := by decide +kernel

private theorem box30654_4_gram60_run : box30654_4_gram59_left.bind (run row30654Orientation.signs 148 0xa4b996b764b796a764a797b676a4a7649764ba72a4b996b764b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a797b6b27676a49764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a7b27676a4a7649764a264ba72a4b964b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a797b6b27676a4a7649764a264ba72a4b964b742b796a764a7b27676a4a7649764a264ba72a4b964b742b796a764a7b27676a4a7649764a264ba72a4b963b864b742b796a764a742a7b4a6ba86a586b27676a4a764ba72) = box30654_4_gram60_run128 :=
  run_from_eq row30654Orientation.signs 32 116 0xa4b996b764b796a764a797b676a4a7649764ba72a4b996b764b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a797b6b27676a49764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a7b27676a4a7649764a264ba72a4b964b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a797b6b27676a4a7649764a264ba72a4b964b742b796a764a7b27676a4a7649764a264ba72a4b964b742b796a764a7b27676a4a7649764a264ba72a4b963b864b742b796a764a742a7b4a6ba86a586b27676a4a764ba72 box30654_4_gram60_run0_eq (run_from_eq row30654Orientation.signs 32 84 0xa4b996b764b796a764a797b676a4a7649764ba72a4b996b764b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a797b6b27676a49764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a7b27676a4a7649764a264ba72a4b964b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a797b6b27676a4a7649764a264ba72a4b964b742b796a7 box30654_4_gram60_run32_eq (run_from_eq row30654Orientation.signs 32 52 0xa4b996b764b796a764a797b676a4a7649764ba72a4b996b764b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a797b6b27676a49764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a7b27676a4a7649764a264ba72a4b964b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a797b6b27676a4a7649764a264 box30654_4_gram60_run64_eq (run_from_eq row30654Orientation.signs 32 20 0xa4b996b764b796a764a797b676a4a7649764ba72a4b996b764b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a797b6b27676a49764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a7 box30654_4_gram60_run96_eq (box30654_4_gram60_run128_eq))))

private def box30654_4_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram60_run128 0 0 6 7 (130808747043919) false).map Grid.toRows)
private def box30654_4_gram60_left : Option (Grid 12) := box30654_4_gram60_leftRows.map Grid.ofRows
private theorem box30654_4_gram60_left_eq : splitChild? row30654Orientation.signs box30654_4_gram60_run128 0 0 6 7 (130808747043919) false = box30654_4_gram60_left := by decide +kernel

private def box30654_4_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_4_gram60_run128 0 0 6 7 (130808747043919) true).map Grid.toRows)
private def box30654_4_gram60_right : Option (Grid 12) := box30654_4_gram60_rightRows.map Grid.ofRows
private theorem box30654_4_gram60_right_eq : splitChild? row30654Orientation.signs box30654_4_gram60_run128 0 0 6 7 (130808747043919) true = box30654_4_gram60_right := by decide +kernel

private def box30654_4_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram60_left.bind (run row30654Orientation.signs 32 0xa42121303120a4b932a942b792a721a7b29797b6a2b692b6ba9631b5a175a165b1946194b2749174a7649764a3647154a492ba72b3a996b792b796a764a792a742a7b49797b6a2b6b5a675a654a64386a7649764a364a492ba72ba4263a996b792b796a764a742a797b6a2b6b4a64386a7649764a364ba72ba4296b796a764a742a797b6a2b6b4a64386a4768476a7649764ba42a4b996b764b742b796a764a742a797b6a2b6ba76b476b276a7649764))).map Grid.toRows)
private def box30654_4_gram61_run0 : Option (Grid 12) := box30654_4_gram61_run0Rows.map Grid.ofRows
private theorem box30654_4_gram61_run0_eq : (box30654_4_gram60_left.bind (run row30654Orientation.signs 32 0xa42121303120a4b932a942b792a721a7b29797b6a2b692b6ba9631b5a175a165b1946194b2749174a7649764a3647154a492ba72b3a996b792b796a764a792a742a7b49797b6a2b6b5a675a654a64386a7649764a364a492ba72ba4263a996b792b796a764a742a797b6a2b6b4a64386a7649764a364ba72ba4296b796a764a742a797b6a2b6b4a64386a4768476a7649764ba42a4b996b764b742b796a764a742a797b6a2b6ba76b476b276a7649764)) = box30654_4_gram61_run0 := by decide +kernel

private def box30654_4_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram61_run0.bind (run row30654Orientation.signs 32 0xa42121303120a4b932a942b792a721a7b29797b6a2b692b6ba9631b5a175a165b1946194b2749174a7649764a3647154a492ba72b3a996b792b796a764a792a742a7b49797b6a2b6b5a675a654a64386a7649764a364a492ba72ba4263a996b792b796a764a742a797b6a2b6b4a64386))).map Grid.toRows)
private def box30654_4_gram61_run32 : Option (Grid 12) := box30654_4_gram61_run32Rows.map Grid.ofRows
private theorem box30654_4_gram61_run32_eq : (box30654_4_gram61_run0.bind (run row30654Orientation.signs 32 0xa42121303120a4b932a942b792a721a7b29797b6a2b692b6ba9631b5a175a165b1946194b2749174a7649764a3647154a492ba72b3a996b792b796a764a792a742a7b49797b6a2b6b5a675a654a64386a7649764a364a492ba72ba4263a996b792b796a764a742a797b6a2b6b4a64386)) = box30654_4_gram61_run32 := by decide +kernel

private def box30654_4_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram61_run32.bind (run row30654Orientation.signs 24 0xa42121303120a4b932a942b792a721a7b29797b6a2b692b6ba9631b5a175a165b1946194b2749174a7649764a3647154))).map Grid.toRows)
private def box30654_4_gram61_run64 : Option (Grid 12) := box30654_4_gram61_run64Rows.map Grid.ofRows
private theorem box30654_4_gram61_run64_eq : (box30654_4_gram61_run32.bind (run row30654Orientation.signs 24 0xa42121303120a4b932a942b792a721a7b29797b6a2b692b6ba9631b5a175a165b1946194b2749174a7649764a3647154)) = box30654_4_gram61_run64 := by decide +kernel

private theorem box30654_4_gram61_run : box30654_4_gram60_left.bind (run row30654Orientation.signs 88 0xa42121303120a4b932a942b792a721a7b29797b6a2b692b6ba9631b5a175a165b1946194b2749174a7649764a3647154a492ba72b3a996b792b796a764a792a742a7b49797b6a2b6b5a675a654a64386a7649764a364a492ba72ba4263a996b792b796a764a742a797b6a2b6b4a64386a7649764a364ba72ba4296b796a764a742a797b6a2b6b4a64386a4768476a7649764ba42a4b996b764b742b796a764a742a797b6a2b6ba76b476b276a7649764) = box30654_4_gram61_run64 :=
  run_from_eq row30654Orientation.signs 32 56 0xa42121303120a4b932a942b792a721a7b29797b6a2b692b6ba9631b5a175a165b1946194b2749174a7649764a3647154a492ba72b3a996b792b796a764a792a742a7b49797b6a2b6b5a675a654a64386a7649764a364a492ba72ba4263a996b792b796a764a742a797b6a2b6b4a64386a7649764a364ba72ba4296b796a764a742a797b6a2b6b4a64386a4768476a7649764ba42a4b996b764b742b796a764a742a797b6a2b6ba76b476b276a7649764 box30654_4_gram61_run0_eq (run_from_eq row30654Orientation.signs 32 24 0xa42121303120a4b932a942b792a721a7b29797b6a2b692b6ba9631b5a175a165b1946194b2749174a7649764a3647154a492ba72b3a996b792b796a764a792a742a7b49797b6a2b6b5a675a654a64386a7649764a364a492ba72ba4263a996b792b796a764a742a797b6a2b6b4a64386 box30654_4_gram61_run32_eq (box30654_4_gram61_run64_eq))

def box30654_4_gram61 : Tree 12 := .close 88 0xa42121303120a4b932a942b792a721a7b29797b6a2b692b6ba9631b5a175a165b1946194b2749174a7649764a3647154a492ba72b3a996b792b796a764a792a742a7b49797b6a2b6b5a675a654a64386a7649764a364a492ba72ba4263a996b792b796a764a742a797b6a2b6b4a64386a7649764a364ba72ba4296b796a764a742a797b6a2b6b4a64386a4768476a7649764ba42a4b996b764b742b796a764a742a797b6a2b6ba76b476b276a7649764
private theorem box30654_4_gram61_checked : box30654_4_gram61.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram60_left = true :=
  Tree.checkToFrom_close_eq box30654_4_gram61_run (by decide +kernel)

private def box30654_4_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram60_right.bind (run row30654Orientation.signs 10 0xb764b46276b964b996b796a764a797b6a7649764))).map Grid.toRows)
private def box30654_4_gram62_run0 : Option (Grid 12) := box30654_4_gram62_run0Rows.map Grid.ofRows
private theorem box30654_4_gram62_run0_eq : (box30654_4_gram60_right.bind (run row30654Orientation.signs 10 0xb764b46276b964b996b796a764a797b6a7649764)) = box30654_4_gram62_run0 := by decide +kernel

private theorem box30654_4_gram62_run : box30654_4_gram60_right.bind (run row30654Orientation.signs 10 0xb764b46276b964b996b796a764a797b6a7649764) = box30654_4_gram62_run0 :=
  box30654_4_gram62_run0_eq

def box30654_4_gram62 : Tree 12 := .close 10 0xb764b46276b964b996b796a764a797b6a7649764
private theorem box30654_4_gram62_checked : box30654_4_gram62.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram60_right = true :=
  Tree.checkToFrom_close_eq box30654_4_gram62_run (by decide +kernel)

def box30654_4_gram60 : Tree 12 := .split 148 0xa4b996b764b796a764a797b676a4a7649764ba72a4b996b764b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a797b6b27676a49764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a7b27676a4a7649764a264ba72a4b964b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a742a797b6b27676a4a7649764a264ba72a4b996b764b742b796a764a797b6b27676a4a7649764a264ba72a4b964b742b796a764a7b27676a4a7649764a264ba72a4b964b742b796a764a7b27676a4a7649764a264ba72a4b963b864b742b796a764a742a7b4a6ba86a586b27676a4a764ba72 6 7 (130808747043919) box30654_4_gram61 box30654_4_gram62
private theorem box30654_4_gram60_checked : box30654_4_gram60.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram59_left = true :=
  Tree.checkToFrom_split_eq box30654_4_gram60_run box30654_4_gram60_left_eq box30654_4_gram60_right_eq box30654_4_gram61_checked box30654_4_gram62_checked

private def box30654_4_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram59_right.bind (run row30654Orientation.signs 1 0xa865))).map Grid.toRows)
private def box30654_4_gram63_run0 : Option (Grid 12) := box30654_4_gram63_run0Rows.map Grid.ofRows
private theorem box30654_4_gram63_run0_eq : (box30654_4_gram59_right.bind (run row30654Orientation.signs 1 0xa865)) = box30654_4_gram63_run0 := by decide +kernel

private theorem box30654_4_gram63_run : box30654_4_gram59_right.bind (run row30654Orientation.signs 1 0xa865) = box30654_4_gram63_run0 :=
  box30654_4_gram63_run0_eq

def box30654_4_gram63 : Tree 12 := .close 1 0xa865
private theorem box30654_4_gram63_checked : box30654_4_gram63.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram59_right = true :=
  Tree.checkToFrom_close_eq box30654_4_gram63_run (by decide +kernel)

def box30654_4_gram59 : Tree 12 := .split 28 0xa26464b742b764a7b4a6b27676a4ba4264b742b7b4a676a4a76464b7b27676a4ba4264b7b27676a464b764a776a4a764a26464b7b4a664b7 6 8 (-49843969530004) box30654_4_gram60 box30654_4_gram63
private theorem box30654_4_gram59_checked : box30654_4_gram59.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram58_left = true :=
  Tree.checkToFrom_split_eq box30654_4_gram59_run box30654_4_gram59_left_eq box30654_4_gram59_right_eq box30654_4_gram60_checked box30654_4_gram63_checked

private def box30654_4_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_4_gram58_right.bind (run row30654Orientation.signs 1 0xa576))).map Grid.toRows)
private def box30654_4_gram64_run0 : Option (Grid 12) := box30654_4_gram64_run0Rows.map Grid.ofRows
private theorem box30654_4_gram64_run0_eq : (box30654_4_gram58_right.bind (run row30654Orientation.signs 1 0xa576)) = box30654_4_gram64_run0 := by decide +kernel

private theorem box30654_4_gram64_run : box30654_4_gram58_right.bind (run row30654Orientation.signs 1 0xa576) = box30654_4_gram64_run0 :=
  box30654_4_gram64_run0_eq

def box30654_4_gram64 : Tree 12 := .close 1 0xa576
private theorem box30654_4_gram64_checked : box30654_4_gram64.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram58_right = true :=
  Tree.checkToFrom_close_eq box30654_4_gram64_run (by decide +kernel)

def box30654_4_gram58 : Tree 12 := .split 4 0xb4a7ba85a5866385 6 7 (158702531986860) box30654_4_gram59 box30654_4_gram64
private theorem box30654_4_gram58_checked : box30654_4_gram58.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram50_right = true :=
  Tree.checkToFrom_split_eq box30654_4_gram58_run box30654_4_gram58_left_eq box30654_4_gram58_right_eq box30654_4_gram59_checked box30654_4_gram64_checked

def box30654_4_gram50 : Tree 12 := .split 1 0x64a7 6 8 (-81782999132097) box30654_4_gram51 box30654_4_gram58
theorem box30654_4_gram50_checked : box30654_4_gram50.checkToFrom row30654Orientation.signs (fun _ => false) box30654_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box30654_4_gram50_run box30654_4_gram50_left_eq box30654_4_gram50_right_eq box30654_4_gram51_checked box30654_4_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
