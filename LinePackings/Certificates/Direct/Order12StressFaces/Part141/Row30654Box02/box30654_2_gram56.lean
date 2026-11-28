module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box02.Bounds

/-! # Gram checks for row 30654 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30654_2_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram0_right.bind (run row30654Orientation.signs 1 0x64a7))).map Grid.toRows)
private def box30654_2_gram56_run0 : Option (Grid 12) := box30654_2_gram56_run0Rows.map Grid.ofRows
private theorem box30654_2_gram56_run0_eq : (box30654_2_gram0_right.bind (run row30654Orientation.signs 1 0x64a7)) = box30654_2_gram56_run0 := by decide +kernel

private theorem box30654_2_gram56_run : box30654_2_gram0_right.bind (run row30654Orientation.signs 1 0x64a7) = box30654_2_gram56_run0 :=
  box30654_2_gram56_run0_eq

private def box30654_2_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_2_gram56_run0 0 0 6 8 (-82005977891478) false).map Grid.toRows)
private def box30654_2_gram56_left : Option (Grid 12) := box30654_2_gram56_leftRows.map Grid.ofRows
private theorem box30654_2_gram56_left_eq : splitChild? row30654Orientation.signs box30654_2_gram56_run0 0 0 6 8 (-82005977891478) false = box30654_2_gram56_left := by decide +kernel

private def box30654_2_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_2_gram56_run0 0 0 6 8 (-82005977891478) true).map Grid.toRows)
private def box30654_2_gram56_right : Option (Grid 12) := box30654_2_gram56_rightRows.map Grid.ofRows
private theorem box30654_2_gram56_right_eq : splitChild? row30654Orientation.signs box30654_2_gram56_run0 0 0 6 8 (-82005977891478) true = box30654_2_gram56_right := by decide +kernel

private def box30654_2_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram56_left.bind (run row30654Orientation.signs 1 0x63b8))).map Grid.toRows)
private def box30654_2_gram57_run0 : Option (Grid 12) := box30654_2_gram57_run0Rows.map Grid.ofRows
private theorem box30654_2_gram57_run0_eq : (box30654_2_gram56_left.bind (run row30654Orientation.signs 1 0x63b8)) = box30654_2_gram57_run0 := by decide +kernel

private theorem box30654_2_gram57_run : box30654_2_gram56_left.bind (run row30654Orientation.signs 1 0x63b8) = box30654_2_gram57_run0 :=
  box30654_2_gram57_run0_eq

private def box30654_2_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_2_gram57_run0 0 0 6 7 (146834602059458) false).map Grid.toRows)
private def box30654_2_gram57_left : Option (Grid 12) := box30654_2_gram57_leftRows.map Grid.ofRows
private theorem box30654_2_gram57_left_eq : splitChild? row30654Orientation.signs box30654_2_gram57_run0 0 0 6 7 (146834602059458) false = box30654_2_gram57_left := by decide +kernel

private def box30654_2_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_2_gram57_run0 0 0 6 7 (146834602059458) true).map Grid.toRows)
private def box30654_2_gram57_right : Option (Grid 12) := box30654_2_gram57_rightRows.map Grid.ofRows
private theorem box30654_2_gram57_right_eq : splitChild? row30654Orientation.signs box30654_2_gram57_run0 0 0 6 7 (146834602059458) true = box30654_2_gram57_right := by decide +kernel

private def box30654_2_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram57_left.bind (run row30654Orientation.signs 27 0xa364ba424387b4a6738663a8a364a264ba4263a842b796a7a3b6b4a643868476ba4263a864b7b4a6a38484b2ba4286b764b782b6b276))).map Grid.toRows)
private def box30654_2_gram58_run0 : Option (Grid 12) := box30654_2_gram58_run0Rows.map Grid.ofRows
private theorem box30654_2_gram58_run0_eq : (box30654_2_gram57_left.bind (run row30654Orientation.signs 27 0xa364ba424387b4a6738663a8a364a264ba4263a842b796a7a3b6b4a643868476ba4263a864b7b4a6a38484b2ba4286b764b782b6b276)) = box30654_2_gram58_run0 := by decide +kernel

private theorem box30654_2_gram58_run : box30654_2_gram57_left.bind (run row30654Orientation.signs 27 0xa364ba424387b4a6738663a8a364a264ba4263a842b796a7a3b6b4a643868476ba4263a864b7b4a6a38484b2ba4286b764b782b6b276) = box30654_2_gram58_run0 :=
  box30654_2_gram58_run0_eq

private def box30654_2_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_2_gram58_run0 0 0 6 8 (-114318979750317) false).map Grid.toRows)
private def box30654_2_gram58_left : Option (Grid 12) := box30654_2_gram58_leftRows.map Grid.ofRows
private theorem box30654_2_gram58_left_eq : splitChild? row30654Orientation.signs box30654_2_gram58_run0 0 0 6 8 (-114318979750317) false = box30654_2_gram58_left := by decide +kernel

private def box30654_2_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_2_gram58_run0 0 0 6 8 (-114318979750317) true).map Grid.toRows)
private def box30654_2_gram58_right : Option (Grid 12) := box30654_2_gram58_rightRows.map Grid.ofRows
private theorem box30654_2_gram58_right_eq : splitChild? row30654Orientation.signs box30654_2_gram58_run0 0 0 6 8 (-114318979750317) true = box30654_2_gram58_right := by decide +kernel

private def box30654_2_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram58_left.bind (run row30654Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30654_2_gram59_run0 : Option (Grid 12) := box30654_2_gram59_run0Rows.map Grid.ofRows
private theorem box30654_2_gram59_run0_eq : (box30654_2_gram58_left.bind (run row30654Orientation.signs 1 0x8076)) = box30654_2_gram59_run0 := by decide +kernel

private theorem box30654_2_gram59_run : box30654_2_gram58_left.bind (run row30654Orientation.signs 1 0x8076) = box30654_2_gram59_run0 :=
  box30654_2_gram59_run0_eq

def box30654_2_gram59 : Tree 12 := .close 1 0x8076
private theorem box30654_2_gram59_checked : box30654_2_gram59.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram58_left = true :=
  Tree.checkToFrom_close_eq box30654_2_gram59_run (by decide +kernel)

private def box30654_2_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram58_right.bind (run row30654Orientation.signs 10 0x96b797b696b797b6a36463a853a896a7a5869764))).map Grid.toRows)
private def box30654_2_gram60_run0 : Option (Grid 12) := box30654_2_gram60_run0Rows.map Grid.ofRows
private theorem box30654_2_gram60_run0_eq : (box30654_2_gram58_right.bind (run row30654Orientation.signs 10 0x96b797b696b797b6a36463a853a896a7a5869764)) = box30654_2_gram60_run0 := by decide +kernel

private theorem box30654_2_gram60_run : box30654_2_gram58_right.bind (run row30654Orientation.signs 10 0x96b797b696b797b6a36463a853a896a7a5869764) = box30654_2_gram60_run0 :=
  box30654_2_gram60_run0_eq

private def box30654_2_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_2_gram60_run0 0 0 6 7 (128579731225528) false).map Grid.toRows)
private def box30654_2_gram60_left : Option (Grid 12) := box30654_2_gram60_leftRows.map Grid.ofRows
private theorem box30654_2_gram60_left_eq : splitChild? row30654Orientation.signs box30654_2_gram60_run0 0 0 6 7 (128579731225528) false = box30654_2_gram60_left := by decide +kernel

private def box30654_2_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_2_gram60_run0 0 0 6 7 (128579731225528) true).map Grid.toRows)
private def box30654_2_gram60_right : Option (Grid 12) := box30654_2_gram60_rightRows.map Grid.ofRows
private theorem box30654_2_gram60_right_eq : splitChild? row30654Orientation.signs box30654_2_gram60_run0 0 0 6 7 (128579731225528) true = box30654_2_gram60_right := by decide +kernel

private def box30654_2_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram60_left.bind (run row30654Orientation.signs 32 0x304240324351405150415431312042a732a421a4a764a36450b3a492b06240324051a4b9b3a992b797b6a2b6b5a654a6a176a1659764326461436043ba72ba424051312096b796a764a742a7438797b6a2b632b654a68476a7649764b462ba422130a4b9b3a996b764b742b797b6a2b632b67386ba76b476b276))).map Grid.toRows)
private def box30654_2_gram61_run0 : Option (Grid 12) := box30654_2_gram61_run0Rows.map Grid.ofRows
private theorem box30654_2_gram61_run0_eq : (box30654_2_gram60_left.bind (run row30654Orientation.signs 32 0x304240324351405150415431312042a732a421a4a764a36450b3a492b06240324051a4b9b3a992b797b6a2b6b5a654a6a176a1659764326461436043ba72ba424051312096b796a764a742a7438797b6a2b632b654a68476a7649764b462ba422130a4b9b3a996b764b742b797b6a2b632b67386ba76b476b276)) = box30654_2_gram61_run0 := by decide +kernel

private def box30654_2_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram61_run0.bind (run row30654Orientation.signs 29 0x304240324351405150415431312042a732a421a4a764a36450b3a492b06240324051a4b9b3a992b797b6a2b6b5a654a6a176a165976432646143))).map Grid.toRows)
private def box30654_2_gram61_run32 : Option (Grid 12) := box30654_2_gram61_run32Rows.map Grid.ofRows
private theorem box30654_2_gram61_run32_eq : (box30654_2_gram61_run0.bind (run row30654Orientation.signs 29 0x304240324351405150415431312042a732a421a4a764a36450b3a492b06240324051a4b9b3a992b797b6a2b6b5a654a6a176a165976432646143)) = box30654_2_gram61_run32 := by decide +kernel

private theorem box30654_2_gram61_run : box30654_2_gram60_left.bind (run row30654Orientation.signs 61 0x304240324351405150415431312042a732a421a4a764a36450b3a492b06240324051a4b9b3a992b797b6a2b6b5a654a6a176a1659764326461436043ba72ba424051312096b796a764a742a7438797b6a2b632b654a68476a7649764b462ba422130a4b9b3a996b764b742b797b6a2b632b67386ba76b476b276) = box30654_2_gram61_run32 :=
  run_from_eq row30654Orientation.signs 32 29 0x304240324351405150415431312042a732a421a4a764a36450b3a492b06240324051a4b9b3a992b797b6a2b6b5a654a6a176a1659764326461436043ba72ba424051312096b796a764a742a7438797b6a2b632b654a68476a7649764b462ba422130a4b9b3a996b764b742b797b6a2b632b67386ba76b476b276 box30654_2_gram61_run0_eq (box30654_2_gram61_run32_eq)

def box30654_2_gram61 : Tree 12 := .close 61 0x304240324351405150415431312042a732a421a4a764a36450b3a492b06240324051a4b9b3a992b797b6a2b6b5a654a6a176a1659764326461436043ba72ba424051312096b796a764a742a7438797b6a2b632b654a68476a7649764b462ba422130a4b9b3a996b764b742b797b6a2b632b67386ba76b476b276
private theorem box30654_2_gram61_checked : box30654_2_gram61.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram60_left = true :=
  Tree.checkToFrom_close_eq box30654_2_gram61_run (by decide +kernel)

private def box30654_2_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram60_right.bind (run row30654Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30654_2_gram62_run0 : Option (Grid 12) := box30654_2_gram62_run0Rows.map Grid.ofRows
private theorem box30654_2_gram62_run0_eq : (box30654_2_gram60_right.bind (run row30654Orientation.signs 1 0x8076)) = box30654_2_gram62_run0 := by decide +kernel

private theorem box30654_2_gram62_run : box30654_2_gram60_right.bind (run row30654Orientation.signs 1 0x8076) = box30654_2_gram62_run0 :=
  box30654_2_gram62_run0_eq

def box30654_2_gram62 : Tree 12 := .close 1 0x8076
private theorem box30654_2_gram62_checked : box30654_2_gram62.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram60_right = true :=
  Tree.checkToFrom_close_eq box30654_2_gram62_run (by decide +kernel)

def box30654_2_gram60 : Tree 12 := .split 10 0x96b797b696b797b6a36463a853a896a7a5869764 6 7 (128579731225528) box30654_2_gram61 box30654_2_gram62
private theorem box30654_2_gram60_checked : box30654_2_gram60.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram58_right = true :=
  Tree.checkToFrom_split_eq box30654_2_gram60_run box30654_2_gram60_left_eq box30654_2_gram60_right_eq box30654_2_gram61_checked box30654_2_gram62_checked

def box30654_2_gram58 : Tree 12 := .split 27 0xa364ba424387b4a6738663a8a364a264ba4263a842b796a7a3b6b4a643868476ba4263a864b7b4a6a38484b2ba4286b764b782b6b276 6 8 (-114318979750317) box30654_2_gram59 box30654_2_gram60
private theorem box30654_2_gram58_checked : box30654_2_gram58.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram57_left = true :=
  Tree.checkToFrom_split_eq box30654_2_gram58_run box30654_2_gram58_left_eq box30654_2_gram58_right_eq box30654_2_gram59_checked box30654_2_gram60_checked

private def box30654_2_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram57_right.bind (run row30654Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30654_2_gram63_run0 : Option (Grid 12) := box30654_2_gram63_run0Rows.map Grid.ofRows
private theorem box30654_2_gram63_run0_eq : (box30654_2_gram57_right.bind (run row30654Orientation.signs 1 0x8076)) = box30654_2_gram63_run0 := by decide +kernel

private theorem box30654_2_gram63_run : box30654_2_gram57_right.bind (run row30654Orientation.signs 1 0x8076) = box30654_2_gram63_run0 :=
  box30654_2_gram63_run0_eq

def box30654_2_gram63 : Tree 12 := .close 1 0x8076
private theorem box30654_2_gram63_checked : box30654_2_gram63.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram57_right = true :=
  Tree.checkToFrom_close_eq box30654_2_gram63_run (by decide +kernel)

def box30654_2_gram57 : Tree 12 := .split 1 0x63b8 6 7 (146834602059458) box30654_2_gram58 box30654_2_gram63
private theorem box30654_2_gram57_checked : box30654_2_gram57.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram56_left = true :=
  Tree.checkToFrom_split_eq box30654_2_gram57_run box30654_2_gram57_left_eq box30654_2_gram57_right_eq box30654_2_gram58_checked box30654_2_gram63_checked

private def box30654_2_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram56_right.bind (run row30654Orientation.signs 4 0xb4a7ba85a5866385))).map Grid.toRows)
private def box30654_2_gram64_run0 : Option (Grid 12) := box30654_2_gram64_run0Rows.map Grid.ofRows
private theorem box30654_2_gram64_run0_eq : (box30654_2_gram56_right.bind (run row30654Orientation.signs 4 0xb4a7ba85a5866385)) = box30654_2_gram64_run0 := by decide +kernel

private theorem box30654_2_gram64_run : box30654_2_gram56_right.bind (run row30654Orientation.signs 4 0xb4a7ba85a5866385) = box30654_2_gram64_run0 :=
  box30654_2_gram64_run0_eq

private def box30654_2_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_2_gram64_run0 0 0 6 7 (157610525625455) false).map Grid.toRows)
private def box30654_2_gram64_left : Option (Grid 12) := box30654_2_gram64_leftRows.map Grid.ofRows
private theorem box30654_2_gram64_left_eq : splitChild? row30654Orientation.signs box30654_2_gram64_run0 0 0 6 7 (157610525625455) false = box30654_2_gram64_left := by decide +kernel

private def box30654_2_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_2_gram64_run0 0 0 6 7 (157610525625455) true).map Grid.toRows)
private def box30654_2_gram64_right : Option (Grid 12) := box30654_2_gram64_rightRows.map Grid.ofRows
private theorem box30654_2_gram64_right_eq : splitChild? row30654Orientation.signs box30654_2_gram64_run0 0 0 6 7 (157610525625455) true = box30654_2_gram64_right := by decide +kernel

private theorem box30654_2_gram65_run : box30654_2_gram64_left.bind (run row30654Orientation.signs 0 0x0) = box30654_2_gram64_left :=
  run_from_zero row30654Orientation.signs 0 box30654_2_gram64_left

private def box30654_2_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_2_gram64_left 0 0 6 8 (-48879753907682) false).map Grid.toRows)
private def box30654_2_gram65_left : Option (Grid 12) := box30654_2_gram65_leftRows.map Grid.ofRows
private theorem box30654_2_gram65_left_eq : splitChild? row30654Orientation.signs box30654_2_gram64_left 0 0 6 8 (-48879753907682) false = box30654_2_gram65_left := by decide +kernel

private def box30654_2_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_2_gram64_left 0 0 6 8 (-48879753907682) true).map Grid.toRows)
private def box30654_2_gram65_right : Option (Grid 12) := box30654_2_gram65_rightRows.map Grid.ofRows
private theorem box30654_2_gram65_right_eq : splitChild? row30654Orientation.signs box30654_2_gram64_left 0 0 6 8 (-48879753907682) true = box30654_2_gram65_right := by decide +kernel

private def box30654_2_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram65_left.bind (run row30654Orientation.signs 5 0x64b796a7b4a663b864b7))).map Grid.toRows)
private def box30654_2_gram66_run0 : Option (Grid 12) := box30654_2_gram66_run0Rows.map Grid.ofRows
private theorem box30654_2_gram66_run0_eq : (box30654_2_gram65_left.bind (run row30654Orientation.signs 5 0x64b796a7b4a663b864b7)) = box30654_2_gram66_run0 := by decide +kernel

private theorem box30654_2_gram66_run : box30654_2_gram65_left.bind (run row30654Orientation.signs 5 0x64b796a7b4a663b864b7) = box30654_2_gram66_run0 :=
  box30654_2_gram66_run0_eq

private def box30654_2_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_2_gram66_run0 0 0 6 7 (133960315187403) false).map Grid.toRows)
private def box30654_2_gram66_left : Option (Grid 12) := box30654_2_gram66_leftRows.map Grid.ofRows
private theorem box30654_2_gram66_left_eq : splitChild? row30654Orientation.signs box30654_2_gram66_run0 0 0 6 7 (133960315187403) false = box30654_2_gram66_left := by decide +kernel

private def box30654_2_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_2_gram66_run0 0 0 6 7 (133960315187403) true).map Grid.toRows)
private def box30654_2_gram66_right : Option (Grid 12) := box30654_2_gram66_rightRows.map Grid.ofRows
private theorem box30654_2_gram66_right_eq : splitChild? row30654Orientation.signs box30654_2_gram66_run0 0 0 6 7 (133960315187403) true = box30654_2_gram66_right := by decide +kernel

private def box30654_2_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram66_left.bind (run row30654Orientation.signs 32 0xa4b996b796a764a742a797b692b6a7649764a492ba7296b796a742a797b692b6a7649764a264a492a4b996b796a764a797b692b69764a492ba7296b796a797b692b6a7649764a264a4b996b797b696b796a742a797b69764ba7296b796a797b69764a264a4b996b796a764a7a7649764ba4264b742b797b6ba76b476b276))).map Grid.toRows)
private def box30654_2_gram67_run0 : Option (Grid 12) := box30654_2_gram67_run0Rows.map Grid.ofRows
private theorem box30654_2_gram67_run0_eq : (box30654_2_gram66_left.bind (run row30654Orientation.signs 32 0xa4b996b796a764a742a797b692b6a7649764a492ba7296b796a742a797b692b6a7649764a264a492a4b996b796a764a797b692b69764a492ba7296b796a797b692b6a7649764a264a4b996b797b696b796a742a797b69764ba7296b796a797b69764a264a4b996b796a764a7a7649764ba4264b742b797b6ba76b476b276)) = box30654_2_gram67_run0 := by decide +kernel

private def box30654_2_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram67_run0.bind (run row30654Orientation.signs 31 0xa4b996b796a764a742a797b692b6a7649764a492ba7296b796a742a797b692b6a7649764a264a492a4b996b796a764a797b692b69764a492ba7296b796a7))).map Grid.toRows)
private def box30654_2_gram67_run32 : Option (Grid 12) := box30654_2_gram67_run32Rows.map Grid.ofRows
private theorem box30654_2_gram67_run32_eq : (box30654_2_gram67_run0.bind (run row30654Orientation.signs 31 0xa4b996b796a764a742a797b692b6a7649764a492ba7296b796a742a797b692b6a7649764a264a492a4b996b796a764a797b692b69764a492ba7296b796a7)) = box30654_2_gram67_run32 := by decide +kernel

private theorem box30654_2_gram67_run : box30654_2_gram66_left.bind (run row30654Orientation.signs 63 0xa4b996b796a764a742a797b692b6a7649764a492ba7296b796a742a797b692b6a7649764a264a492a4b996b796a764a797b692b69764a492ba7296b796a797b692b6a7649764a264a4b996b797b696b796a742a797b69764ba7296b796a797b69764a264a4b996b796a764a7a7649764ba4264b742b797b6ba76b476b276) = box30654_2_gram67_run32 :=
  run_from_eq row30654Orientation.signs 32 31 0xa4b996b796a764a742a797b692b6a7649764a492ba7296b796a742a797b692b6a7649764a264a492a4b996b796a764a797b692b69764a492ba7296b796a797b692b6a7649764a264a4b996b797b696b796a742a797b69764ba7296b796a797b69764a264a4b996b796a764a7a7649764ba4264b742b797b6ba76b476b276 box30654_2_gram67_run0_eq (box30654_2_gram67_run32_eq)

private def box30654_2_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_2_gram67_run32 0 0 6 8 (-65442865899580) false).map Grid.toRows)
private def box30654_2_gram67_left : Option (Grid 12) := box30654_2_gram67_leftRows.map Grid.ofRows
private theorem box30654_2_gram67_left_eq : splitChild? row30654Orientation.signs box30654_2_gram67_run32 0 0 6 8 (-65442865899580) false = box30654_2_gram67_left := by decide +kernel

private def box30654_2_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_2_gram67_run32 0 0 6 8 (-65442865899580) true).map Grid.toRows)
private def box30654_2_gram67_right : Option (Grid 12) := box30654_2_gram67_rightRows.map Grid.ofRows
private theorem box30654_2_gram67_right_eq : splitChild? row30654Orientation.signs box30654_2_gram67_run32 0 0 6 8 (-65442865899580) true = box30654_2_gram67_right := by decide +kernel

private def box30654_2_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram67_left.bind (run row30654Orientation.signs 6 0x63a8a36463b8a58643868476))).map Grid.toRows)
private def box30654_2_gram68_run0 : Option (Grid 12) := box30654_2_gram68_run0Rows.map Grid.ofRows
private theorem box30654_2_gram68_run0_eq : (box30654_2_gram67_left.bind (run row30654Orientation.signs 6 0x63a8a36463b8a58643868476)) = box30654_2_gram68_run0 := by decide +kernel

private theorem box30654_2_gram68_run : box30654_2_gram67_left.bind (run row30654Orientation.signs 6 0x63a8a36463b8a58643868476) = box30654_2_gram68_run0 :=
  box30654_2_gram68_run0_eq

private def box30654_2_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_2_gram68_run0 0 0 6 7 (122142587789501) false).map Grid.toRows)
private def box30654_2_gram68_left : Option (Grid 12) := box30654_2_gram68_leftRows.map Grid.ofRows
private theorem box30654_2_gram68_left_eq : splitChild? row30654Orientation.signs box30654_2_gram68_run0 0 0 6 7 (122142587789501) false = box30654_2_gram68_left := by decide +kernel

private def box30654_2_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_2_gram68_run0 0 0 6 7 (122142587789501) true).map Grid.toRows)
private def box30654_2_gram68_right : Option (Grid 12) := box30654_2_gram68_rightRows.map Grid.ofRows
private theorem box30654_2_gram68_right_eq : splitChild? row30654Orientation.signs box30654_2_gram68_run0 0 0 6 7 (122142587789501) true = box30654_2_gram68_right := by decide +kernel

private def box30654_2_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram68_left.bind (run row30654Orientation.signs 32 0x542121303120321032a992b792a721a797b6a2b654a6528631b5a175a165b1949174a7649764826471546143a492ba72b462ba423120b3a932a996b792b796a764a792a742a797b6a2b6b5a675a684a654a64386ba76a4768476a7649764a492ba72b4622130a4b996b764b742b797b6a2b692b632b67586ba76b276))).map Grid.toRows)
private def box30654_2_gram69_run0 : Option (Grid 12) := box30654_2_gram69_run0Rows.map Grid.ofRows
private theorem box30654_2_gram69_run0_eq : (box30654_2_gram68_left.bind (run row30654Orientation.signs 32 0x542121303120321032a992b792a721a797b6a2b654a6528631b5a175a165b1949174a7649764826471546143a492ba72b462ba423120b3a932a996b792b796a764a792a742a797b6a2b6b5a675a684a654a64386ba76a4768476a7649764a492ba72b4622130a4b996b764b742b797b6a2b692b632b67586ba76b276)) = box30654_2_gram69_run0 := by decide +kernel

private def box30654_2_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram69_run0.bind (run row30654Orientation.signs 30 0x542121303120321032a992b792a721a797b6a2b654a6528631b5a175a165b1949174a7649764826471546143a492ba72b462ba423120b3a932a996b7))).map Grid.toRows)
private def box30654_2_gram69_run32 : Option (Grid 12) := box30654_2_gram69_run32Rows.map Grid.ofRows
private theorem box30654_2_gram69_run32_eq : (box30654_2_gram69_run0.bind (run row30654Orientation.signs 30 0x542121303120321032a992b792a721a797b6a2b654a6528631b5a175a165b1949174a7649764826471546143a492ba72b462ba423120b3a932a996b7)) = box30654_2_gram69_run32 := by decide +kernel

private theorem box30654_2_gram69_run : box30654_2_gram68_left.bind (run row30654Orientation.signs 62 0x542121303120321032a992b792a721a797b6a2b654a6528631b5a175a165b1949174a7649764826471546143a492ba72b462ba423120b3a932a996b792b796a764a792a742a797b6a2b6b5a675a684a654a64386ba76a4768476a7649764a492ba72b4622130a4b996b764b742b797b6a2b692b632b67586ba76b276) = box30654_2_gram69_run32 :=
  run_from_eq row30654Orientation.signs 32 30 0x542121303120321032a992b792a721a797b6a2b654a6528631b5a175a165b1949174a7649764826471546143a492ba72b462ba423120b3a932a996b792b796a764a792a742a797b6a2b6b5a675a684a654a64386ba76a4768476a7649764a492ba72b4622130a4b996b764b742b797b6a2b692b632b67586ba76b276 box30654_2_gram69_run0_eq (box30654_2_gram69_run32_eq)

def box30654_2_gram69 : Tree 12 := .close 62 0x542121303120321032a992b792a721a797b6a2b654a6528631b5a175a165b1949174a7649764826471546143a492ba72b462ba423120b3a932a996b792b796a764a792a742a797b6a2b6b5a675a684a654a64386ba76a4768476a7649764a492ba72b4622130a4b996b764b742b797b6a2b692b632b67586ba76b276
private theorem box30654_2_gram69_checked : box30654_2_gram69.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram68_left = true :=
  Tree.checkToFrom_close_eq box30654_2_gram69_run (by decide +kernel)

private def box30654_2_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram68_right.bind (run row30654Orientation.signs 6 0x97b6976496b764b796a79764))).map Grid.toRows)
private def box30654_2_gram70_run0 : Option (Grid 12) := box30654_2_gram70_run0Rows.map Grid.ofRows
private theorem box30654_2_gram70_run0_eq : (box30654_2_gram68_right.bind (run row30654Orientation.signs 6 0x97b6976496b764b796a79764)) = box30654_2_gram70_run0 := by decide +kernel

private theorem box30654_2_gram70_run : box30654_2_gram68_right.bind (run row30654Orientation.signs 6 0x97b6976496b764b796a79764) = box30654_2_gram70_run0 :=
  box30654_2_gram70_run0_eq

def box30654_2_gram70 : Tree 12 := .close 6 0x97b6976496b764b796a79764
private theorem box30654_2_gram70_checked : box30654_2_gram70.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram68_right = true :=
  Tree.checkToFrom_close_eq box30654_2_gram70_run (by decide +kernel)

def box30654_2_gram68 : Tree 12 := .split 6 0x63a8a36463b8a58643868476 6 7 (122142587789501) box30654_2_gram69 box30654_2_gram70
private theorem box30654_2_gram68_checked : box30654_2_gram68.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram67_left = true :=
  Tree.checkToFrom_split_eq box30654_2_gram68_run box30654_2_gram68_left_eq box30654_2_gram68_right_eq box30654_2_gram69_checked box30654_2_gram70_checked

private def box30654_2_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram67_right.bind (run row30654Orientation.signs 32 0x6043604243514051504154314031312064a742a754a6a5864386847686a521a4a764a2643264a49240512130a4b963b864a742a792b654a6ba86a5864386847686a5a175a165a764a26432647154a492a4b996b796a764a742a797b692b654a6ba86a5867586438684766385a7649764a264a492))).map Grid.toRows)
private def box30654_2_gram71_run0 : Option (Grid 12) := box30654_2_gram71_run0Rows.map Grid.ofRows
private theorem box30654_2_gram71_run0_eq : (box30654_2_gram67_right.bind (run row30654Orientation.signs 32 0x6043604243514051504154314031312064a742a754a6a5864386847686a521a4a764a2643264a49240512130a4b963b864a742a792b654a6ba86a5864386847686a5a175a165a764a26432647154a492a4b996b796a764a742a797b692b654a6ba86a5867586438684766385a7649764a264a492)) = box30654_2_gram71_run0 := by decide +kernel

private def box30654_2_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram71_run0.bind (run row30654Orientation.signs 26 0x6043604243514051504154314031312064a742a754a6a5864386847686a521a4a764a2643264a49240512130a4b963b864a742a7))).map Grid.toRows)
private def box30654_2_gram71_run32 : Option (Grid 12) := box30654_2_gram71_run32Rows.map Grid.ofRows
private theorem box30654_2_gram71_run32_eq : (box30654_2_gram71_run0.bind (run row30654Orientation.signs 26 0x6043604243514051504154314031312064a742a754a6a5864386847686a521a4a764a2643264a49240512130a4b963b864a742a7)) = box30654_2_gram71_run32 := by decide +kernel

private theorem box30654_2_gram71_run : box30654_2_gram67_right.bind (run row30654Orientation.signs 58 0x6043604243514051504154314031312064a742a754a6a5864386847686a521a4a764a2643264a49240512130a4b963b864a742a792b654a6ba86a5864386847686a5a175a165a764a26432647154a492a4b996b796a764a742a797b692b654a6ba86a5867586438684766385a7649764a264a492) = box30654_2_gram71_run32 :=
  run_from_eq row30654Orientation.signs 32 26 0x6043604243514051504154314031312064a742a754a6a5864386847686a521a4a764a2643264a49240512130a4b963b864a742a792b654a6ba86a5864386847686a5a175a165a764a26432647154a492a4b996b796a764a742a797b692b654a6ba86a5867586438684766385a7649764a264a492 box30654_2_gram71_run0_eq (box30654_2_gram71_run32_eq)

def box30654_2_gram71 : Tree 12 := .close 58 0x6043604243514051504154314031312064a742a754a6a5864386847686a521a4a764a2643264a49240512130a4b963b864a742a792b654a6ba86a5864386847686a5a175a165a764a26432647154a492a4b996b796a764a742a797b692b654a6ba86a5867586438684766385a7649764a264a492
private theorem box30654_2_gram71_checked : box30654_2_gram71.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram67_right = true :=
  Tree.checkToFrom_close_eq box30654_2_gram71_run (by decide +kernel)

def box30654_2_gram67 : Tree 12 := .split 63 0xa4b996b796a764a742a797b692b6a7649764a492ba7296b796a742a797b692b6a7649764a264a492a4b996b796a764a797b692b69764a492ba7296b796a797b692b6a7649764a264a4b996b797b696b796a742a797b69764ba7296b796a797b69764a264a4b996b796a764a7a7649764ba4264b742b797b6ba76b476b276 6 8 (-65442865899580) box30654_2_gram68 box30654_2_gram71
private theorem box30654_2_gram67_checked : box30654_2_gram67.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram66_left = true :=
  Tree.checkToFrom_split_eq box30654_2_gram67_run box30654_2_gram67_left_eq box30654_2_gram67_right_eq box30654_2_gram68_checked box30654_2_gram71_checked

private def box30654_2_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram66_right.bind (run row30654Orientation.signs 22 0xa497a7b697b6a4b6ba7676a4ba649764b462ba4296b764b742b796a764a742a797b6b476a476b276a7649764))).map Grid.toRows)
private def box30654_2_gram72_run0 : Option (Grid 12) := box30654_2_gram72_run0Rows.map Grid.ofRows
private theorem box30654_2_gram72_run0_eq : (box30654_2_gram66_right.bind (run row30654Orientation.signs 22 0xa497a7b697b6a4b6ba7676a4ba649764b462ba4296b764b742b796a764a742a797b6b476a476b276a7649764)) = box30654_2_gram72_run0 := by decide +kernel

private theorem box30654_2_gram72_run : box30654_2_gram66_right.bind (run row30654Orientation.signs 22 0xa497a7b697b6a4b6ba7676a4ba649764b462ba4296b764b742b796a764a742a797b6b476a476b276a7649764) = box30654_2_gram72_run0 :=
  box30654_2_gram72_run0_eq

def box30654_2_gram72 : Tree 12 := .close 22 0xa497a7b697b6a4b6ba7676a4ba649764b462ba4296b764b742b796a764a742a797b6b476a476b276a7649764
private theorem box30654_2_gram72_checked : box30654_2_gram72.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram66_right = true :=
  Tree.checkToFrom_close_eq box30654_2_gram72_run (by decide +kernel)

def box30654_2_gram66 : Tree 12 := .split 5 0x64b796a7b4a663b864b7 6 7 (133960315187403) box30654_2_gram67 box30654_2_gram72
private theorem box30654_2_gram66_checked : box30654_2_gram66.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram65_left = true :=
  Tree.checkToFrom_split_eq box30654_2_gram66_run box30654_2_gram66_left_eq box30654_2_gram66_right_eq box30654_2_gram67_checked box30654_2_gram72_checked

private def box30654_2_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram65_right.bind (run row30654Orientation.signs 1 0xa865))).map Grid.toRows)
private def box30654_2_gram73_run0 : Option (Grid 12) := box30654_2_gram73_run0Rows.map Grid.ofRows
private theorem box30654_2_gram73_run0_eq : (box30654_2_gram65_right.bind (run row30654Orientation.signs 1 0xa865)) = box30654_2_gram73_run0 := by decide +kernel

private theorem box30654_2_gram73_run : box30654_2_gram65_right.bind (run row30654Orientation.signs 1 0xa865) = box30654_2_gram73_run0 :=
  box30654_2_gram73_run0_eq

def box30654_2_gram73 : Tree 12 := .close 1 0xa865
private theorem box30654_2_gram73_checked : box30654_2_gram73.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram65_right = true :=
  Tree.checkToFrom_close_eq box30654_2_gram73_run (by decide +kernel)

def box30654_2_gram65 : Tree 12 := .split 0 0x0 6 8 (-48879753907682) box30654_2_gram66 box30654_2_gram73
private theorem box30654_2_gram65_checked : box30654_2_gram65.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram64_left = true :=
  Tree.checkToFrom_split_eq box30654_2_gram65_run box30654_2_gram65_left_eq box30654_2_gram65_right_eq box30654_2_gram66_checked box30654_2_gram73_checked

private def box30654_2_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_2_gram64_right.bind (run row30654Orientation.signs 3 0x807686a5a576))).map Grid.toRows)
private def box30654_2_gram74_run0 : Option (Grid 12) := box30654_2_gram74_run0Rows.map Grid.ofRows
private theorem box30654_2_gram74_run0_eq : (box30654_2_gram64_right.bind (run row30654Orientation.signs 3 0x807686a5a576)) = box30654_2_gram74_run0 := by decide +kernel

private theorem box30654_2_gram74_run : box30654_2_gram64_right.bind (run row30654Orientation.signs 3 0x807686a5a576) = box30654_2_gram74_run0 :=
  box30654_2_gram74_run0_eq

def box30654_2_gram74 : Tree 12 := .close 3 0x807686a5a576
private theorem box30654_2_gram74_checked : box30654_2_gram74.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram64_right = true :=
  Tree.checkToFrom_close_eq box30654_2_gram74_run (by decide +kernel)

def box30654_2_gram64 : Tree 12 := .split 4 0xb4a7ba85a5866385 6 7 (157610525625455) box30654_2_gram65 box30654_2_gram74
private theorem box30654_2_gram64_checked : box30654_2_gram64.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram56_right = true :=
  Tree.checkToFrom_split_eq box30654_2_gram64_run box30654_2_gram64_left_eq box30654_2_gram64_right_eq box30654_2_gram65_checked box30654_2_gram74_checked

def box30654_2_gram56 : Tree 12 := .split 1 0x64a7 6 8 (-82005977891478) box30654_2_gram57 box30654_2_gram64
theorem box30654_2_gram56_checked : box30654_2_gram56.checkToFrom row30654Orientation.signs (fun _ => false) box30654_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box30654_2_gram56_run box30654_2_gram56_left_eq box30654_2_gram56_right_eq box30654_2_gram57_checked box30654_2_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
