module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box03.Bounds

/-! # Gram checks for row 30654 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30654_3_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram0_right.bind (run row30654Orientation.signs 1 0x64a7))).map Grid.toRows)
private def box30654_3_gram50_run0 : Option (Grid 12) := box30654_3_gram50_run0Rows.map Grid.ofRows
private theorem box30654_3_gram50_run0_eq : (box30654_3_gram0_right.bind (run row30654Orientation.signs 1 0x64a7)) = box30654_3_gram50_run0 := by decide +kernel

private theorem box30654_3_gram50_run : box30654_3_gram0_right.bind (run row30654Orientation.signs 1 0x64a7) = box30654_3_gram50_run0 :=
  box30654_3_gram50_run0_eq

private def box30654_3_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram50_run0 0 0 6 8 (-81895707081689) false).map Grid.toRows)
private def box30654_3_gram50_left : Option (Grid 12) := box30654_3_gram50_leftRows.map Grid.ofRows
private theorem box30654_3_gram50_left_eq : splitChild? row30654Orientation.signs box30654_3_gram50_run0 0 0 6 8 (-81895707081689) false = box30654_3_gram50_left := by decide +kernel

private def box30654_3_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram50_run0 0 0 6 8 (-81895707081689) true).map Grid.toRows)
private def box30654_3_gram50_right : Option (Grid 12) := box30654_3_gram50_rightRows.map Grid.ofRows
private theorem box30654_3_gram50_right_eq : splitChild? row30654Orientation.signs box30654_3_gram50_run0 0 0 6 8 (-81895707081689) true = box30654_3_gram50_right := by decide +kernel

private def box30654_3_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram50_left.bind (run row30654Orientation.signs 1 0x63b8))).map Grid.toRows)
private def box30654_3_gram51_run0 : Option (Grid 12) := box30654_3_gram51_run0Rows.map Grid.ofRows
private theorem box30654_3_gram51_run0_eq : (box30654_3_gram50_left.bind (run row30654Orientation.signs 1 0x63b8)) = box30654_3_gram51_run0 := by decide +kernel

private theorem box30654_3_gram51_run : box30654_3_gram50_left.bind (run row30654Orientation.signs 1 0x63b8) = box30654_3_gram51_run0 :=
  box30654_3_gram51_run0_eq

private def box30654_3_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram51_run0 0 0 6 7 (147178403399729) false).map Grid.toRows)
private def box30654_3_gram51_left : Option (Grid 12) := box30654_3_gram51_leftRows.map Grid.ofRows
private theorem box30654_3_gram51_left_eq : splitChild? row30654Orientation.signs box30654_3_gram51_run0 0 0 6 7 (147178403399729) false = box30654_3_gram51_left := by decide +kernel

private def box30654_3_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram51_run0 0 0 6 7 (147178403399729) true).map Grid.toRows)
private def box30654_3_gram51_right : Option (Grid 12) := box30654_3_gram51_rightRows.map Grid.ofRows
private theorem box30654_3_gram51_right_eq : splitChild? row30654Orientation.signs box30654_3_gram51_run0 0 0 6 7 (147178403399729) true = box30654_3_gram51_right := by decide +kernel

private def box30654_3_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram51_left.bind (run row30654Orientation.signs 12 0x43868476867463a864b7a3b6b4a6ba4263a886b764b7b276))).map Grid.toRows)
private def box30654_3_gram52_run0 : Option (Grid 12) := box30654_3_gram52_run0Rows.map Grid.ofRows
private theorem box30654_3_gram52_run0_eq : (box30654_3_gram51_left.bind (run row30654Orientation.signs 12 0x43868476867463a864b7a3b6b4a6ba4263a886b764b7b276)) = box30654_3_gram52_run0 := by decide +kernel

private theorem box30654_3_gram52_run : box30654_3_gram51_left.bind (run row30654Orientation.signs 12 0x43868476867463a864b7a3b6b4a6ba4263a886b764b7b276) = box30654_3_gram52_run0 :=
  box30654_3_gram52_run0_eq

private def box30654_3_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram52_run0 0 0 6 8 (-111883734773985) false).map Grid.toRows)
private def box30654_3_gram52_left : Option (Grid 12) := box30654_3_gram52_leftRows.map Grid.ofRows
private theorem box30654_3_gram52_left_eq : splitChild? row30654Orientation.signs box30654_3_gram52_run0 0 0 6 8 (-111883734773985) false = box30654_3_gram52_left := by decide +kernel

private def box30654_3_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram52_run0 0 0 6 8 (-111883734773985) true).map Grid.toRows)
private def box30654_3_gram52_right : Option (Grid 12) := box30654_3_gram52_rightRows.map Grid.ofRows
private theorem box30654_3_gram52_right_eq : splitChild? row30654Orientation.signs box30654_3_gram52_run0 0 0 6 8 (-111883734773985) true = box30654_3_gram52_right := by decide +kernel

private def box30654_3_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram52_left.bind (run row30654Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30654_3_gram53_run0 : Option (Grid 12) := box30654_3_gram53_run0Rows.map Grid.ofRows
private theorem box30654_3_gram53_run0_eq : (box30654_3_gram52_left.bind (run row30654Orientation.signs 1 0x8076)) = box30654_3_gram53_run0 := by decide +kernel

private theorem box30654_3_gram53_run : box30654_3_gram52_left.bind (run row30654Orientation.signs 1 0x8076) = box30654_3_gram53_run0 :=
  box30654_3_gram53_run0_eq

def box30654_3_gram53 : Tree 12 := .close 1 0x8076
private theorem box30654_3_gram53_checked : box30654_3_gram53.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram52_left = true :=
  Tree.checkToFrom_close_eq box30654_3_gram53_run (by decide +kernel)

private def box30654_3_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram52_right.bind (run row30654Orientation.signs 5 0xa36463a8a586a764a364))).map Grid.toRows)
private def box30654_3_gram54_run0 : Option (Grid 12) := box30654_3_gram54_run0Rows.map Grid.ofRows
private theorem box30654_3_gram54_run0_eq : (box30654_3_gram52_right.bind (run row30654Orientation.signs 5 0xa36463a8a586a764a364)) = box30654_3_gram54_run0 := by decide +kernel

private theorem box30654_3_gram54_run : box30654_3_gram52_right.bind (run row30654Orientation.signs 5 0xa36463a8a586a764a364) = box30654_3_gram54_run0 :=
  box30654_3_gram54_run0_eq

private def box30654_3_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram54_run0 0 0 6 7 (129112674680586) false).map Grid.toRows)
private def box30654_3_gram54_left : Option (Grid 12) := box30654_3_gram54_leftRows.map Grid.ofRows
private theorem box30654_3_gram54_left_eq : splitChild? row30654Orientation.signs box30654_3_gram54_run0 0 0 6 7 (129112674680586) false = box30654_3_gram54_left := by decide +kernel

private def box30654_3_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram54_run0 0 0 6 7 (129112674680586) true).map Grid.toRows)
private def box30654_3_gram54_right : Option (Grid 12) := box30654_3_gram54_rightRows.map Grid.ofRows
private theorem box30654_3_gram54_right_eq : splitChild? row30654Orientation.signs box30654_3_gram54_run0 0 0 6 7 (129112674680586) true = box30654_3_gram54_right := by decide +kernel

private def box30654_3_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram54_left.bind (run row30654Orientation.signs 32 0x321031b532a421a4b1433120a4b9b3a9a2b6b5a6b4a6a175a165b174a764a364326471546143ba72ba42312064a742a74387a2b632b654a6a4768476a764b462ba422130b3a964b742b7a2b632b675867386ba76b476b276))).map Grid.toRows)
private def box30654_3_gram55_run0 : Option (Grid 12) := box30654_3_gram55_run0Rows.map Grid.ofRows
private theorem box30654_3_gram55_run0_eq : (box30654_3_gram54_left.bind (run row30654Orientation.signs 32 0x321031b532a421a4b1433120a4b9b3a9a2b6b5a6b4a6a175a165b174a764a364326471546143ba72ba42312064a742a74387a2b632b654a6a4768476a764b462ba422130b3a964b742b7a2b632b675867386ba76b476b276)) = box30654_3_gram55_run0 := by decide +kernel

private def box30654_3_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram55_run0.bind (run row30654Orientation.signs 12 0x321031b532a421a4b1433120a4b9b3a9a2b6b5a6b4a6a175))).map Grid.toRows)
private def box30654_3_gram55_run32 : Option (Grid 12) := box30654_3_gram55_run32Rows.map Grid.ofRows
private theorem box30654_3_gram55_run32_eq : (box30654_3_gram55_run0.bind (run row30654Orientation.signs 12 0x321031b532a421a4b1433120a4b9b3a9a2b6b5a6b4a6a175)) = box30654_3_gram55_run32 := by decide +kernel

private theorem box30654_3_gram55_run : box30654_3_gram54_left.bind (run row30654Orientation.signs 44 0x321031b532a421a4b1433120a4b9b3a9a2b6b5a6b4a6a175a165b174a764a364326471546143ba72ba42312064a742a74387a2b632b654a6a4768476a764b462ba422130b3a964b742b7a2b632b675867386ba76b476b276) = box30654_3_gram55_run32 :=
  run_from_eq row30654Orientation.signs 32 12 0x321031b532a421a4b1433120a4b9b3a9a2b6b5a6b4a6a175a165b174a764a364326471546143ba72ba42312064a742a74387a2b632b654a6a4768476a764b462ba422130b3a964b742b7a2b632b675867386ba76b476b276 box30654_3_gram55_run0_eq (box30654_3_gram55_run32_eq)

def box30654_3_gram55 : Tree 12 := .close 44 0x321031b532a421a4b1433120a4b9b3a9a2b6b5a6b4a6a175a165b174a764a364326471546143ba72ba42312064a742a74387a2b632b654a6a4768476a764b462ba422130b3a964b742b7a2b632b675867386ba76b476b276
private theorem box30654_3_gram55_checked : box30654_3_gram55.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram54_left = true :=
  Tree.checkToFrom_close_eq box30654_3_gram55_run (by decide +kernel)

private def box30654_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram54_right.bind (run row30654Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30654_3_gram56_run0 : Option (Grid 12) := box30654_3_gram56_run0Rows.map Grid.ofRows
private theorem box30654_3_gram56_run0_eq : (box30654_3_gram54_right.bind (run row30654Orientation.signs 1 0x8076)) = box30654_3_gram56_run0 := by decide +kernel

private theorem box30654_3_gram56_run : box30654_3_gram54_right.bind (run row30654Orientation.signs 1 0x8076) = box30654_3_gram56_run0 :=
  box30654_3_gram56_run0_eq

def box30654_3_gram56 : Tree 12 := .close 1 0x8076
private theorem box30654_3_gram56_checked : box30654_3_gram56.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram54_right = true :=
  Tree.checkToFrom_close_eq box30654_3_gram56_run (by decide +kernel)

def box30654_3_gram54 : Tree 12 := .split 5 0xa36463a8a586a764a364 6 7 (129112674680586) box30654_3_gram55 box30654_3_gram56
private theorem box30654_3_gram54_checked : box30654_3_gram54.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram52_right = true :=
  Tree.checkToFrom_split_eq box30654_3_gram54_run box30654_3_gram54_left_eq box30654_3_gram54_right_eq box30654_3_gram55_checked box30654_3_gram56_checked

def box30654_3_gram52 : Tree 12 := .split 12 0x43868476867463a864b7a3b6b4a6ba4263a886b764b7b276 6 8 (-111883734773985) box30654_3_gram53 box30654_3_gram54
private theorem box30654_3_gram52_checked : box30654_3_gram52.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram51_left = true :=
  Tree.checkToFrom_split_eq box30654_3_gram52_run box30654_3_gram52_left_eq box30654_3_gram52_right_eq box30654_3_gram53_checked box30654_3_gram54_checked

private def box30654_3_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram51_right.bind (run row30654Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30654_3_gram57_run0 : Option (Grid 12) := box30654_3_gram57_run0Rows.map Grid.ofRows
private theorem box30654_3_gram57_run0_eq : (box30654_3_gram51_right.bind (run row30654Orientation.signs 1 0x8076)) = box30654_3_gram57_run0 := by decide +kernel

private theorem box30654_3_gram57_run : box30654_3_gram51_right.bind (run row30654Orientation.signs 1 0x8076) = box30654_3_gram57_run0 :=
  box30654_3_gram57_run0_eq

def box30654_3_gram57 : Tree 12 := .close 1 0x8076
private theorem box30654_3_gram57_checked : box30654_3_gram57.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram51_right = true :=
  Tree.checkToFrom_close_eq box30654_3_gram57_run (by decide +kernel)

def box30654_3_gram51 : Tree 12 := .split 1 0x63b8 6 7 (147178403399729) box30654_3_gram52 box30654_3_gram57
private theorem box30654_3_gram51_checked : box30654_3_gram51.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram50_left = true :=
  Tree.checkToFrom_split_eq box30654_3_gram51_run box30654_3_gram51_left_eq box30654_3_gram51_right_eq box30654_3_gram52_checked box30654_3_gram57_checked

private def box30654_3_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram50_right.bind (run row30654Orientation.signs 3 0xb4a7ba85a586))).map Grid.toRows)
private def box30654_3_gram58_run0 : Option (Grid 12) := box30654_3_gram58_run0Rows.map Grid.ofRows
private theorem box30654_3_gram58_run0_eq : (box30654_3_gram50_right.bind (run row30654Orientation.signs 3 0xb4a7ba85a586)) = box30654_3_gram58_run0 := by decide +kernel

private theorem box30654_3_gram58_run : box30654_3_gram50_right.bind (run row30654Orientation.signs 3 0xb4a7ba85a586) = box30654_3_gram58_run0 :=
  box30654_3_gram58_run0_eq

private def box30654_3_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram58_run0 0 0 6 7 (158156286363844) false).map Grid.toRows)
private def box30654_3_gram58_left : Option (Grid 12) := box30654_3_gram58_leftRows.map Grid.ofRows
private theorem box30654_3_gram58_left_eq : splitChild? row30654Orientation.signs box30654_3_gram58_run0 0 0 6 7 (158156286363844) false = box30654_3_gram58_left := by decide +kernel

private def box30654_3_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram58_run0 0 0 6 7 (158156286363844) true).map Grid.toRows)
private def box30654_3_gram58_right : Option (Grid 12) := box30654_3_gram58_rightRows.map Grid.ofRows
private theorem box30654_3_gram58_right_eq : splitChild? row30654Orientation.signs box30654_3_gram58_run0 0 0 6 7 (158156286363844) true = box30654_3_gram58_right := by decide +kernel

private theorem box30654_3_gram59_run : box30654_3_gram58_left.bind (run row30654Orientation.signs 0 0x0) = box30654_3_gram58_left :=
  run_from_zero row30654Orientation.signs 0 box30654_3_gram58_left

private def box30654_3_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram58_left 0 0 6 8 (-49361986119166) false).map Grid.toRows)
private def box30654_3_gram59_left : Option (Grid 12) := box30654_3_gram59_leftRows.map Grid.ofRows
private theorem box30654_3_gram59_left_eq : splitChild? row30654Orientation.signs box30654_3_gram58_left 0 0 6 8 (-49361986119166) false = box30654_3_gram59_left := by decide +kernel

private def box30654_3_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram58_left 0 0 6 8 (-49361986119166) true).map Grid.toRows)
private def box30654_3_gram59_right : Option (Grid 12) := box30654_3_gram59_rightRows.map Grid.ofRows
private theorem box30654_3_gram59_right_eq : splitChild? row30654Orientation.signs box30654_3_gram58_left 0 0 6 8 (-49361986119166) true = box30654_3_gram59_right := by decide +kernel

private def box30654_3_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram59_left.bind (run row30654Orientation.signs 10 0x64b776a464b776a464b776a464b7b4a663b864b7))).map Grid.toRows)
private def box30654_3_gram60_run0 : Option (Grid 12) := box30654_3_gram60_run0Rows.map Grid.ofRows
private theorem box30654_3_gram60_run0_eq : (box30654_3_gram59_left.bind (run row30654Orientation.signs 10 0x64b776a464b776a464b776a464b7b4a663b864b7)) = box30654_3_gram60_run0 := by decide +kernel

private theorem box30654_3_gram60_run : box30654_3_gram59_left.bind (run row30654Orientation.signs 10 0x64b776a464b776a464b776a464b7b4a663b864b7) = box30654_3_gram60_run0 :=
  box30654_3_gram60_run0_eq

private def box30654_3_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram60_run0 0 0 6 7 (132694931810658) false).map Grid.toRows)
private def box30654_3_gram60_left : Option (Grid 12) := box30654_3_gram60_leftRows.map Grid.ofRows
private theorem box30654_3_gram60_left_eq : splitChild? row30654Orientation.signs box30654_3_gram60_run0 0 0 6 7 (132694931810658) false = box30654_3_gram60_left := by decide +kernel

private def box30654_3_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram60_run0 0 0 6 7 (132694931810658) true).map Grid.toRows)
private def box30654_3_gram60_right : Option (Grid 12) := box30654_3_gram60_rightRows.map Grid.ofRows
private theorem box30654_3_gram60_right_eq : splitChild? row30654Orientation.signs box30654_3_gram60_run0 0 0 6 7 (132694931810658) true = box30654_3_gram60_right := by decide +kernel

private def box30654_3_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram60_left.bind (run row30654Orientation.signs 32 0xa4b996b796a764a742a797b6a2b692b6b4a64386a7649764a492ba72ba42a4b963a996b796a764a742a797b6a2b692b6b4a6a7649764a364a492ba72ba42a4b963a996b796a764a742a797b6a2b692b6b4a64386a7649764a364a492ba72ba42a4b963a996b796a797b6a2b692b6b4a6976496b796a797b69764ba72ba4296b796a742a797b69764a26496b796a764a797b6a4768476a764976464b742b796a7b476b276))).map Grid.toRows)
private def box30654_3_gram61_run0 : Option (Grid 12) := box30654_3_gram61_run0Rows.map Grid.ofRows
private theorem box30654_3_gram61_run0_eq : (box30654_3_gram60_left.bind (run row30654Orientation.signs 32 0xa4b996b796a764a742a797b6a2b692b6b4a64386a7649764a492ba72ba42a4b963a996b796a764a742a797b6a2b692b6b4a6a7649764a364a492ba72ba42a4b963a996b796a764a742a797b6a2b692b6b4a64386a7649764a364a492ba72ba42a4b963a996b796a797b6a2b692b6b4a6976496b796a797b69764ba72ba4296b796a742a797b69764a26496b796a764a797b6a4768476a764976464b742b796a7b476b276)) = box30654_3_gram61_run0 := by decide +kernel

private def box30654_3_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram61_run0.bind (run row30654Orientation.signs 32 0xa4b996b796a764a742a797b6a2b692b6b4a64386a7649764a492ba72ba42a4b963a996b796a764a742a797b6a2b692b6b4a6a7649764a364a492ba72ba42a4b963a996b796a764a742a797b6a2b692b6b4a64386a7649764a364a492ba72ba42a4b963a9))).map Grid.toRows)
private def box30654_3_gram61_run32 : Option (Grid 12) := box30654_3_gram61_run32Rows.map Grid.ofRows
private theorem box30654_3_gram61_run32_eq : (box30654_3_gram61_run0.bind (run row30654Orientation.signs 32 0xa4b996b796a764a742a797b6a2b692b6b4a64386a7649764a492ba72ba42a4b963a996b796a764a742a797b6a2b692b6b4a6a7649764a364a492ba72ba42a4b963a996b796a764a742a797b6a2b692b6b4a64386a7649764a364a492ba72ba42a4b963a9)) = box30654_3_gram61_run32 := by decide +kernel

private def box30654_3_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram61_run32.bind (run row30654Orientation.signs 18 0xa4b996b796a764a742a797b6a2b692b6b4a64386a7649764a492ba72ba42a4b963a996b7))).map Grid.toRows)
private def box30654_3_gram61_run64 : Option (Grid 12) := box30654_3_gram61_run64Rows.map Grid.ofRows
private theorem box30654_3_gram61_run64_eq : (box30654_3_gram61_run32.bind (run row30654Orientation.signs 18 0xa4b996b796a764a742a797b6a2b692b6b4a64386a7649764a492ba72ba42a4b963a996b7)) = box30654_3_gram61_run64 := by decide +kernel

private theorem box30654_3_gram61_run : box30654_3_gram60_left.bind (run row30654Orientation.signs 82 0xa4b996b796a764a742a797b6a2b692b6b4a64386a7649764a492ba72ba42a4b963a996b796a764a742a797b6a2b692b6b4a6a7649764a364a492ba72ba42a4b963a996b796a764a742a797b6a2b692b6b4a64386a7649764a364a492ba72ba42a4b963a996b796a797b6a2b692b6b4a6976496b796a797b69764ba72ba4296b796a742a797b69764a26496b796a764a797b6a4768476a764976464b742b796a7b476b276) = box30654_3_gram61_run64 :=
  run_from_eq row30654Orientation.signs 32 50 0xa4b996b796a764a742a797b6a2b692b6b4a64386a7649764a492ba72ba42a4b963a996b796a764a742a797b6a2b692b6b4a6a7649764a364a492ba72ba42a4b963a996b796a764a742a797b6a2b692b6b4a64386a7649764a364a492ba72ba42a4b963a996b796a797b6a2b692b6b4a6976496b796a797b69764ba72ba4296b796a742a797b69764a26496b796a764a797b6a4768476a764976464b742b796a7b476b276 box30654_3_gram61_run0_eq (run_from_eq row30654Orientation.signs 32 18 0xa4b996b796a764a742a797b6a2b692b6b4a64386a7649764a492ba72ba42a4b963a996b796a764a742a797b6a2b692b6b4a6a7649764a364a492ba72ba42a4b963a996b796a764a742a797b6a2b692b6b4a64386a7649764a364a492ba72ba42a4b963a9 box30654_3_gram61_run32_eq (box30654_3_gram61_run64_eq))

private def box30654_3_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram61_run64 0 0 6 8 (-65628846600428) false).map Grid.toRows)
private def box30654_3_gram61_left : Option (Grid 12) := box30654_3_gram61_leftRows.map Grid.ofRows
private theorem box30654_3_gram61_left_eq : splitChild? row30654Orientation.signs box30654_3_gram61_run64 0 0 6 8 (-65628846600428) false = box30654_3_gram61_left := by decide +kernel

private def box30654_3_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_3_gram61_run64 0 0 6 8 (-65628846600428) true).map Grid.toRows)
private def box30654_3_gram61_right : Option (Grid 12) := box30654_3_gram61_rightRows.map Grid.ofRows
private theorem box30654_3_gram61_right_eq : splitChild? row30654Orientation.signs box30654_3_gram61_run64 0 0 6 8 (-65628846600428) true = box30654_3_gram61_right := by decide +kernel

private def box30654_3_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram61_left.bind (run row30654Orientation.signs 21 0x216561a4a1425241213032b631b5a175b194a17491747154b3a963b863a8a39898a6b5a654a6a5867586))).map Grid.toRows)
private def box30654_3_gram62_run0 : Option (Grid 12) := box30654_3_gram62_run0Rows.map Grid.ofRows
private theorem box30654_3_gram62_run0_eq : (box30654_3_gram61_left.bind (run row30654Orientation.signs 21 0x216561a4a1425241213032b631b5a175b194a17491747154b3a963b863a8a39898a6b5a654a6a5867586)) = box30654_3_gram62_run0 := by decide +kernel

private theorem box30654_3_gram62_run : box30654_3_gram61_left.bind (run row30654Orientation.signs 21 0x216561a4a1425241213032b631b5a175b194a17491747154b3a963b863a8a39898a6b5a654a6a5867586) = box30654_3_gram62_run0 :=
  box30654_3_gram62_run0_eq

def box30654_3_gram62 : Tree 12 := .close 21 0x216561a4a1425241213032b631b5a175b194a17491747154b3a963b863a8a39898a6b5a654a6a5867586
private theorem box30654_3_gram62_checked : box30654_3_gram62.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram61_left = true :=
  Tree.checkToFrom_close_eq box30654_3_gram62_run (by decide +kernel)

private def box30654_3_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram61_right.bind (run row30654Orientation.signs 32 0x54212130321032a992a721a7a2b692b654a6ba86a586528631b586a5a175a165b19461849174a7649764a364826481547154a492ba42a4b9b3a996b796a764a742a797b6a2b692b6b5a675a6b4a684a654a6a5867586438684766385a7649764a364a492ba72ba42))).map Grid.toRows)
private def box30654_3_gram63_run0 : Option (Grid 12) := box30654_3_gram63_run0Rows.map Grid.ofRows
private theorem box30654_3_gram63_run0_eq : (box30654_3_gram61_right.bind (run row30654Orientation.signs 32 0x54212130321032a992a721a7a2b692b654a6ba86a586528631b586a5a175a165b19461849174a7649764a364826481547154a492ba42a4b9b3a996b796a764a742a797b6a2b692b6b5a675a6b4a684a654a6a5867586438684766385a7649764a364a492ba72ba42)) = box30654_3_gram63_run0 := by decide +kernel

private def box30654_3_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram63_run0.bind (run row30654Orientation.signs 20 0x54212130321032a992a721a7a2b692b654a6ba86a586528631b586a5a175a165b19461849174a764))).map Grid.toRows)
private def box30654_3_gram63_run32 : Option (Grid 12) := box30654_3_gram63_run32Rows.map Grid.ofRows
private theorem box30654_3_gram63_run32_eq : (box30654_3_gram63_run0.bind (run row30654Orientation.signs 20 0x54212130321032a992a721a7a2b692b654a6ba86a586528631b586a5a175a165b19461849174a764)) = box30654_3_gram63_run32 := by decide +kernel

private theorem box30654_3_gram63_run : box30654_3_gram61_right.bind (run row30654Orientation.signs 52 0x54212130321032a992a721a7a2b692b654a6ba86a586528631b586a5a175a165b19461849174a7649764a364826481547154a492ba42a4b9b3a996b796a764a742a797b6a2b692b6b5a675a6b4a684a654a6a5867586438684766385a7649764a364a492ba72ba42) = box30654_3_gram63_run32 :=
  run_from_eq row30654Orientation.signs 32 20 0x54212130321032a992a721a7a2b692b654a6ba86a586528631b586a5a175a165b19461849174a7649764a364826481547154a492ba42a4b9b3a996b796a764a742a797b6a2b692b6b5a675a6b4a684a654a6a5867586438684766385a7649764a364a492ba72ba42 box30654_3_gram63_run0_eq (box30654_3_gram63_run32_eq)

def box30654_3_gram63 : Tree 12 := .close 52 0x54212130321032a992a721a7a2b692b654a6ba86a586528631b586a5a175a165b19461849174a7649764a364826481547154a492ba42a4b9b3a996b796a764a742a797b6a2b692b6b5a675a6b4a684a654a6a5867586438684766385a7649764a364a492ba72ba42
private theorem box30654_3_gram63_checked : box30654_3_gram63.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram61_right = true :=
  Tree.checkToFrom_close_eq box30654_3_gram63_run (by decide +kernel)

def box30654_3_gram61 : Tree 12 := .split 82 0xa4b996b796a764a742a797b6a2b692b6b4a64386a7649764a492ba72ba42a4b963a996b796a764a742a797b6a2b692b6b4a6a7649764a364a492ba72ba42a4b963a996b796a764a742a797b6a2b692b6b4a64386a7649764a364a492ba72ba42a4b963a996b796a797b6a2b692b6b4a6976496b796a797b69764ba72ba4296b796a742a797b69764a26496b796a764a797b6a4768476a764976464b742b796a7b476b276 6 8 (-65628846600428) box30654_3_gram62 box30654_3_gram63
private theorem box30654_3_gram61_checked : box30654_3_gram61.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram60_left = true :=
  Tree.checkToFrom_split_eq box30654_3_gram61_run box30654_3_gram61_left_eq box30654_3_gram61_right_eq box30654_3_gram62_checked box30654_3_gram63_checked

private def box30654_3_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram60_right.bind (run row30654Orientation.signs 9 0x74b6b4a6ba76a47676a464b764a7a476a764))).map Grid.toRows)
private def box30654_3_gram64_run0 : Option (Grid 12) := box30654_3_gram64_run0Rows.map Grid.ofRows
private theorem box30654_3_gram64_run0_eq : (box30654_3_gram60_right.bind (run row30654Orientation.signs 9 0x74b6b4a6ba76a47676a464b764a7a476a764)) = box30654_3_gram64_run0 := by decide +kernel

private theorem box30654_3_gram64_run : box30654_3_gram60_right.bind (run row30654Orientation.signs 9 0x74b6b4a6ba76a47676a464b764a7a476a764) = box30654_3_gram64_run0 :=
  box30654_3_gram64_run0_eq

def box30654_3_gram64 : Tree 12 := .close 9 0x74b6b4a6ba76a47676a464b764a7a476a764
private theorem box30654_3_gram64_checked : box30654_3_gram64.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram60_right = true :=
  Tree.checkToFrom_close_eq box30654_3_gram64_run (by decide +kernel)

def box30654_3_gram60 : Tree 12 := .split 10 0x64b776a464b776a464b776a464b7b4a663b864b7 6 7 (132694931810658) box30654_3_gram61 box30654_3_gram64
private theorem box30654_3_gram60_checked : box30654_3_gram60.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram59_left = true :=
  Tree.checkToFrom_split_eq box30654_3_gram60_run box30654_3_gram60_left_eq box30654_3_gram60_right_eq box30654_3_gram61_checked box30654_3_gram64_checked

private def box30654_3_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram59_right.bind (run row30654Orientation.signs 1 0xa865))).map Grid.toRows)
private def box30654_3_gram65_run0 : Option (Grid 12) := box30654_3_gram65_run0Rows.map Grid.ofRows
private theorem box30654_3_gram65_run0_eq : (box30654_3_gram59_right.bind (run row30654Orientation.signs 1 0xa865)) = box30654_3_gram65_run0 := by decide +kernel

private theorem box30654_3_gram65_run : box30654_3_gram59_right.bind (run row30654Orientation.signs 1 0xa865) = box30654_3_gram65_run0 :=
  box30654_3_gram65_run0_eq

def box30654_3_gram65 : Tree 12 := .close 1 0xa865
private theorem box30654_3_gram65_checked : box30654_3_gram65.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram59_right = true :=
  Tree.checkToFrom_close_eq box30654_3_gram65_run (by decide +kernel)

def box30654_3_gram59 : Tree 12 := .split 0 0x0 6 8 (-49361986119166) box30654_3_gram60 box30654_3_gram65
private theorem box30654_3_gram59_checked : box30654_3_gram59.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram58_left = true :=
  Tree.checkToFrom_split_eq box30654_3_gram59_run box30654_3_gram59_left_eq box30654_3_gram59_right_eq box30654_3_gram60_checked box30654_3_gram65_checked

private def box30654_3_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_3_gram58_right.bind (run row30654Orientation.signs 3 0x807686a5a576))).map Grid.toRows)
private def box30654_3_gram66_run0 : Option (Grid 12) := box30654_3_gram66_run0Rows.map Grid.ofRows
private theorem box30654_3_gram66_run0_eq : (box30654_3_gram58_right.bind (run row30654Orientation.signs 3 0x807686a5a576)) = box30654_3_gram66_run0 := by decide +kernel

private theorem box30654_3_gram66_run : box30654_3_gram58_right.bind (run row30654Orientation.signs 3 0x807686a5a576) = box30654_3_gram66_run0 :=
  box30654_3_gram66_run0_eq

def box30654_3_gram66 : Tree 12 := .close 3 0x807686a5a576
private theorem box30654_3_gram66_checked : box30654_3_gram66.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram58_right = true :=
  Tree.checkToFrom_close_eq box30654_3_gram66_run (by decide +kernel)

def box30654_3_gram58 : Tree 12 := .split 3 0xb4a7ba85a586 6 7 (158156286363844) box30654_3_gram59 box30654_3_gram66
private theorem box30654_3_gram58_checked : box30654_3_gram58.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram50_right = true :=
  Tree.checkToFrom_split_eq box30654_3_gram58_run box30654_3_gram58_left_eq box30654_3_gram58_right_eq box30654_3_gram59_checked box30654_3_gram66_checked

def box30654_3_gram50 : Tree 12 := .split 1 0x64a7 6 8 (-81895707081689) box30654_3_gram51 box30654_3_gram58
theorem box30654_3_gram50_checked : box30654_3_gram50.checkToFrom row30654Orientation.signs (fun _ => false) box30654_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box30654_3_gram50_run box30654_3_gram50_left_eq box30654_3_gram50_right_eq box30654_3_gram51_checked box30654_3_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
