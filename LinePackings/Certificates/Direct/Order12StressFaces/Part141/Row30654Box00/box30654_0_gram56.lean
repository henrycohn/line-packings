module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box00.Bounds

/-! # Gram checks for row 30654 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30654_0_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram0_right.bind (run row30654Orientation.signs 1 0x64a7))).map Grid.toRows)
private def box30654_0_gram56_run0 : Option (Grid 12) := box30654_0_gram56_run0Rows.map Grid.ofRows
private theorem box30654_0_gram56_run0_eq : (box30654_0_gram0_right.bind (run row30654Orientation.signs 1 0x64a7)) = box30654_0_gram56_run0 := by decide +kernel

private theorem box30654_0_gram56_run : box30654_0_gram0_right.bind (run row30654Orientation.signs 1 0x64a7) = box30654_0_gram56_run0 :=
  box30654_0_gram56_run0_eq

private def box30654_0_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram56_run0 0 0 6 8 (-82219221017799) false).map Grid.toRows)
private def box30654_0_gram56_left : Option (Grid 12) := box30654_0_gram56_leftRows.map Grid.ofRows
private theorem box30654_0_gram56_left_eq : splitChild? row30654Orientation.signs box30654_0_gram56_run0 0 0 6 8 (-82219221017799) false = box30654_0_gram56_left := by decide +kernel

private def box30654_0_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram56_run0 0 0 6 8 (-82219221017799) true).map Grid.toRows)
private def box30654_0_gram56_right : Option (Grid 12) := box30654_0_gram56_rightRows.map Grid.ofRows
private theorem box30654_0_gram56_right_eq : splitChild? row30654Orientation.signs box30654_0_gram56_run0 0 0 6 8 (-82219221017799) true = box30654_0_gram56_right := by decide +kernel

private def box30654_0_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram56_left.bind (run row30654Orientation.signs 1 0x63b8))).map Grid.toRows)
private def box30654_0_gram57_run0 : Option (Grid 12) := box30654_0_gram57_run0Rows.map Grid.ofRows
private theorem box30654_0_gram57_run0_eq : (box30654_0_gram56_left.bind (run row30654Orientation.signs 1 0x63b8)) = box30654_0_gram57_run0 := by decide +kernel

private theorem box30654_0_gram57_run : box30654_0_gram56_left.bind (run row30654Orientation.signs 1 0x63b8) = box30654_0_gram57_run0 :=
  box30654_0_gram57_run0_eq

private def box30654_0_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram57_run0 0 0 6 7 (146132750975481) false).map Grid.toRows)
private def box30654_0_gram57_left : Option (Grid 12) := box30654_0_gram57_leftRows.map Grid.ofRows
private theorem box30654_0_gram57_left_eq : splitChild? row30654Orientation.signs box30654_0_gram57_run0 0 0 6 7 (146132750975481) false = box30654_0_gram57_left := by decide +kernel

private def box30654_0_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram57_run0 0 0 6 7 (146132750975481) true).map Grid.toRows)
private def box30654_0_gram57_right : Option (Grid 12) := box30654_0_gram57_rightRows.map Grid.ofRows
private theorem box30654_0_gram57_right_eq : splitChild? row30654Orientation.signs box30654_0_gram57_run0 0 0 6 7 (146132750975481) true = box30654_0_gram57_right := by decide +kernel

private def box30654_0_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram57_left.bind (run row30654Orientation.signs 16 0xa3644387738663a8a3b6ba4263a8a3b6847663a864b7a384b4a2ba4286b7b276))).map Grid.toRows)
private def box30654_0_gram58_run0 : Option (Grid 12) := box30654_0_gram58_run0Rows.map Grid.ofRows
private theorem box30654_0_gram58_run0_eq : (box30654_0_gram57_left.bind (run row30654Orientation.signs 16 0xa3644387738663a8a3b6ba4263a8a3b6847663a864b7a384b4a2ba4286b7b276)) = box30654_0_gram58_run0 := by decide +kernel

private theorem box30654_0_gram58_run : box30654_0_gram57_left.bind (run row30654Orientation.signs 16 0xa3644387738663a8a3b6ba4263a8a3b6847663a864b7a384b4a2ba4286b7b276) = box30654_0_gram58_run0 :=
  box30654_0_gram58_run0_eq

private def box30654_0_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram58_run0 0 0 6 8 (-116521030689449) false).map Grid.toRows)
private def box30654_0_gram58_left : Option (Grid 12) := box30654_0_gram58_leftRows.map Grid.ofRows
private theorem box30654_0_gram58_left_eq : splitChild? row30654Orientation.signs box30654_0_gram58_run0 0 0 6 8 (-116521030689449) false = box30654_0_gram58_left := by decide +kernel

private def box30654_0_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram58_run0 0 0 6 8 (-116521030689449) true).map Grid.toRows)
private def box30654_0_gram58_right : Option (Grid 12) := box30654_0_gram58_rightRows.map Grid.ofRows
private theorem box30654_0_gram58_right_eq : splitChild? row30654Orientation.signs box30654_0_gram58_run0 0 0 6 8 (-116521030689449) true = box30654_0_gram58_right := by decide +kernel

private def box30654_0_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram58_left.bind (run row30654Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30654_0_gram59_run0 : Option (Grid 12) := box30654_0_gram59_run0Rows.map Grid.ofRows
private theorem box30654_0_gram59_run0_eq : (box30654_0_gram58_left.bind (run row30654Orientation.signs 1 0x8076)) = box30654_0_gram59_run0 := by decide +kernel

private theorem box30654_0_gram59_run : box30654_0_gram58_left.bind (run row30654Orientation.signs 1 0x8076) = box30654_0_gram59_run0 :=
  box30654_0_gram59_run0_eq

def box30654_0_gram59 : Tree 12 := .close 1 0x8076
private theorem box30654_0_gram59_checked : box30654_0_gram59.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram58_left = true :=
  Tree.checkToFrom_close_eq box30654_0_gram59_run (by decide +kernel)

private def box30654_0_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram58_right.bind (run row30654Orientation.signs 2 0x63a8a586))).map Grid.toRows)
private def box30654_0_gram60_run0 : Option (Grid 12) := box30654_0_gram60_run0Rows.map Grid.ofRows
private theorem box30654_0_gram60_run0_eq : (box30654_0_gram58_right.bind (run row30654Orientation.signs 2 0x63a8a586)) = box30654_0_gram60_run0 := by decide +kernel

private theorem box30654_0_gram60_run : box30654_0_gram58_right.bind (run row30654Orientation.signs 2 0x63a8a586) = box30654_0_gram60_run0 :=
  box30654_0_gram60_run0_eq

private def box30654_0_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram60_run0 0 0 6 7 (127508174767579) false).map Grid.toRows)
private def box30654_0_gram60_left : Option (Grid 12) := box30654_0_gram60_leftRows.map Grid.ofRows
private theorem box30654_0_gram60_left_eq : splitChild? row30654Orientation.signs box30654_0_gram60_run0 0 0 6 7 (127508174767579) false = box30654_0_gram60_left := by decide +kernel

private def box30654_0_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram60_run0 0 0 6 7 (127508174767579) true).map Grid.toRows)
private def box30654_0_gram60_right : Option (Grid 12) := box30654_0_gram60_rightRows.map Grid.ofRows
private theorem box30654_0_gram60_right_eq : splitChild? row30654Orientation.signs box30654_0_gram60_run0 0 0 6 7 (127508174767579) true = box30654_0_gram60_right := by decide +kernel

private def box30654_0_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram60_left.bind (run row30654Orientation.signs 24 0x60436042405150b3b0625041b3a9b5a654a66043405164a7438754a68476a764a364a4b964b742b77386ba76b476b276))).map Grid.toRows)
private def box30654_0_gram61_run0 : Option (Grid 12) := box30654_0_gram61_run0Rows.map Grid.ofRows
private theorem box30654_0_gram61_run0_eq : (box30654_0_gram60_left.bind (run row30654Orientation.signs 24 0x60436042405150b3b0625041b3a9b5a654a66043405164a7438754a68476a764a364a4b964b742b77386ba76b476b276)) = box30654_0_gram61_run0 := by decide +kernel

private theorem box30654_0_gram61_run : box30654_0_gram60_left.bind (run row30654Orientation.signs 24 0x60436042405150b3b0625041b3a9b5a654a66043405164a7438754a68476a764a364a4b964b742b77386ba76b476b276) = box30654_0_gram61_run0 :=
  box30654_0_gram61_run0_eq

def box30654_0_gram61 : Tree 12 := .close 24 0x60436042405150b3b0625041b3a9b5a654a66043405164a7438754a68476a764a364a4b964b742b77386ba76b476b276
private theorem box30654_0_gram61_checked : box30654_0_gram61.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram60_left = true :=
  Tree.checkToFrom_close_eq box30654_0_gram61_run (by decide +kernel)

private def box30654_0_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram60_right.bind (run row30654Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30654_0_gram62_run0 : Option (Grid 12) := box30654_0_gram62_run0Rows.map Grid.ofRows
private theorem box30654_0_gram62_run0_eq : (box30654_0_gram60_right.bind (run row30654Orientation.signs 1 0x8076)) = box30654_0_gram62_run0 := by decide +kernel

private theorem box30654_0_gram62_run : box30654_0_gram60_right.bind (run row30654Orientation.signs 1 0x8076) = box30654_0_gram62_run0 :=
  box30654_0_gram62_run0_eq

def box30654_0_gram62 : Tree 12 := .close 1 0x8076
private theorem box30654_0_gram62_checked : box30654_0_gram62.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram60_right = true :=
  Tree.checkToFrom_close_eq box30654_0_gram62_run (by decide +kernel)

def box30654_0_gram60 : Tree 12 := .split 2 0x63a8a586 6 7 (127508174767579) box30654_0_gram61 box30654_0_gram62
private theorem box30654_0_gram60_checked : box30654_0_gram60.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram58_right = true :=
  Tree.checkToFrom_split_eq box30654_0_gram60_run box30654_0_gram60_left_eq box30654_0_gram60_right_eq box30654_0_gram61_checked box30654_0_gram62_checked

def box30654_0_gram58 : Tree 12 := .split 16 0xa3644387738663a8a3b6ba4263a8a3b6847663a864b7a384b4a2ba4286b7b276 6 8 (-116521030689449) box30654_0_gram59 box30654_0_gram60
private theorem box30654_0_gram58_checked : box30654_0_gram58.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram57_left = true :=
  Tree.checkToFrom_split_eq box30654_0_gram58_run box30654_0_gram58_left_eq box30654_0_gram58_right_eq box30654_0_gram59_checked box30654_0_gram60_checked

private def box30654_0_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram57_right.bind (run row30654Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30654_0_gram63_run0 : Option (Grid 12) := box30654_0_gram63_run0Rows.map Grid.ofRows
private theorem box30654_0_gram63_run0_eq : (box30654_0_gram57_right.bind (run row30654Orientation.signs 1 0x8076)) = box30654_0_gram63_run0 := by decide +kernel

private theorem box30654_0_gram63_run : box30654_0_gram57_right.bind (run row30654Orientation.signs 1 0x8076) = box30654_0_gram63_run0 :=
  box30654_0_gram63_run0_eq

def box30654_0_gram63 : Tree 12 := .close 1 0x8076
private theorem box30654_0_gram63_checked : box30654_0_gram63.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram57_right = true :=
  Tree.checkToFrom_close_eq box30654_0_gram63_run (by decide +kernel)

def box30654_0_gram57 : Tree 12 := .split 1 0x63b8 6 7 (146132750975481) box30654_0_gram58 box30654_0_gram63
private theorem box30654_0_gram57_checked : box30654_0_gram57.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram56_left = true :=
  Tree.checkToFrom_split_eq box30654_0_gram57_run box30654_0_gram57_left_eq box30654_0_gram57_right_eq box30654_0_gram58_checked box30654_0_gram63_checked

private def box30654_0_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram56_right.bind (run row30654Orientation.signs 5 0xb4a664b7b4a7ba85a586))).map Grid.toRows)
private def box30654_0_gram64_run0 : Option (Grid 12) := box30654_0_gram64_run0Rows.map Grid.ofRows
private theorem box30654_0_gram64_run0_eq : (box30654_0_gram56_right.bind (run row30654Orientation.signs 5 0xb4a664b7b4a7ba85a586)) = box30654_0_gram64_run0 := by decide +kernel

private theorem box30654_0_gram64_run : box30654_0_gram56_right.bind (run row30654Orientation.signs 5 0xb4a664b7b4a7ba85a586) = box30654_0_gram64_run0 :=
  box30654_0_gram64_run0_eq

private def box30654_0_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram64_run0 0 0 6 8 (-47914549545855) false).map Grid.toRows)
private def box30654_0_gram64_left : Option (Grid 12) := box30654_0_gram64_leftRows.map Grid.ofRows
private theorem box30654_0_gram64_left_eq : splitChild? row30654Orientation.signs box30654_0_gram64_run0 0 0 6 8 (-47914549545855) false = box30654_0_gram64_left := by decide +kernel

private def box30654_0_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram64_run0 0 0 6 8 (-47914549545855) true).map Grid.toRows)
private def box30654_0_gram64_right : Option (Grid 12) := box30654_0_gram64_rightRows.map Grid.ofRows
private theorem box30654_0_gram64_right_eq : splitChild? row30654Orientation.signs box30654_0_gram64_run0 0 0 6 8 (-47914549545855) true = box30654_0_gram64_right := by decide +kernel

private def box30654_0_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram64_left.bind (run row30654Orientation.signs 11 0x64b776a464b796a776a464b776a464b7b4a676a464b7))).map Grid.toRows)
private def box30654_0_gram65_run0 : Option (Grid 12) := box30654_0_gram65_run0Rows.map Grid.ofRows
private theorem box30654_0_gram65_run0_eq : (box30654_0_gram64_left.bind (run row30654Orientation.signs 11 0x64b776a464b796a776a464b776a464b7b4a676a464b7)) = box30654_0_gram65_run0 := by decide +kernel

private theorem box30654_0_gram65_run : box30654_0_gram64_left.bind (run row30654Orientation.signs 11 0x64b776a464b796a776a464b776a464b7b4a676a464b7) = box30654_0_gram65_run0 :=
  box30654_0_gram65_run0_eq

private def box30654_0_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram65_run0 0 0 6 7 (136337594100354) false).map Grid.toRows)
private def box30654_0_gram65_left : Option (Grid 12) := box30654_0_gram65_leftRows.map Grid.ofRows
private theorem box30654_0_gram65_left_eq : splitChild? row30654Orientation.signs box30654_0_gram65_run0 0 0 6 7 (136337594100354) false = box30654_0_gram65_left := by decide +kernel

private def box30654_0_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram65_run0 0 0 6 7 (136337594100354) true).map Grid.toRows)
private def box30654_0_gram65_right : Option (Grid 12) := box30654_0_gram65_rightRows.map Grid.ofRows
private theorem box30654_0_gram65_right_eq : splitChild? row30654Orientation.signs box30654_0_gram65_run0 0 0 6 7 (136337594100354) true = box30654_0_gram65_right := by decide +kernel

private def box30654_0_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram65_left.bind (run row30654Orientation.signs 9 0x96a7976496a764a7a764976496a7976464b7))).map Grid.toRows)
private def box30654_0_gram66_run0 : Option (Grid 12) := box30654_0_gram66_run0Rows.map Grid.ofRows
private theorem box30654_0_gram66_run0_eq : (box30654_0_gram65_left.bind (run row30654Orientation.signs 9 0x96a7976496a764a7a764976496a7976464b7)) = box30654_0_gram66_run0 := by decide +kernel

private theorem box30654_0_gram66_run : box30654_0_gram65_left.bind (run row30654Orientation.signs 9 0x96a7976496a764a7a764976496a7976464b7) = box30654_0_gram66_run0 :=
  box30654_0_gram66_run0_eq

private def box30654_0_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram66_run0 0 0 6 8 (-65066885281827) false).map Grid.toRows)
private def box30654_0_gram66_left : Option (Grid 12) := box30654_0_gram66_leftRows.map Grid.ofRows
private theorem box30654_0_gram66_left_eq : splitChild? row30654Orientation.signs box30654_0_gram66_run0 0 0 6 8 (-65066885281827) false = box30654_0_gram66_left := by decide +kernel

private def box30654_0_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram66_run0 0 0 6 8 (-65066885281827) true).map Grid.toRows)
private def box30654_0_gram66_right : Option (Grid 12) := box30654_0_gram66_rightRows.map Grid.ofRows
private theorem box30654_0_gram66_right_eq : splitChild? row30654Orientation.signs box30654_0_gram66_run0 0 0 6 8 (-65066885281827) true = box30654_0_gram66_right := by decide +kernel

private def box30654_0_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram66_left.bind (run row30654Orientation.signs 18 0x63a8a36496b797b6438663a896b797b6a364a4b963b863a896b797b6ba86a58643868476))).map Grid.toRows)
private def box30654_0_gram67_run0 : Option (Grid 12) := box30654_0_gram67_run0Rows.map Grid.ofRows
private theorem box30654_0_gram67_run0_eq : (box30654_0_gram66_left.bind (run row30654Orientation.signs 18 0x63a8a36496b797b6438663a896b797b6a364a4b963b863a896b797b6ba86a58643868476)) = box30654_0_gram67_run0 := by decide +kernel

private theorem box30654_0_gram67_run : box30654_0_gram66_left.bind (run row30654Orientation.signs 18 0x63a8a36496b797b6438663a896b797b6a364a4b963b863a896b797b6ba86a58643868476) = box30654_0_gram67_run0 :=
  box30654_0_gram67_run0_eq

private def box30654_0_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram67_run0 0 0 6 7 (122610596330016) false).map Grid.toRows)
private def box30654_0_gram67_left : Option (Grid 12) := box30654_0_gram67_leftRows.map Grid.ofRows
private theorem box30654_0_gram67_left_eq : splitChild? row30654Orientation.signs box30654_0_gram67_run0 0 0 6 7 (122610596330016) false = box30654_0_gram67_left := by decide +kernel

private def box30654_0_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram67_run0 0 0 6 7 (122610596330016) true).map Grid.toRows)
private def box30654_0_gram67_right : Option (Grid 12) := box30654_0_gram67_rightRows.map Grid.ofRows
private theorem box30654_0_gram67_right_eq : splitChild? row30654Orientation.signs box30654_0_gram67_run0 0 0 6 7 (122610596330016) true = box30654_0_gram67_right := by decide +kernel

private def box30654_0_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram67_left.bind (run row30654Orientation.signs 32 0x321031b521a4b19491a2b462a175a165715461432130312032b675a654a64386a764a4922130a4b9b3a992b764a792a742a797b6a2b632b68476a7649764a364ba72ba42a4b996b764b742b797b6a2b67586ba76b476b276))).map Grid.toRows)
private def box30654_0_gram68_run0 : Option (Grid 12) := box30654_0_gram68_run0Rows.map Grid.ofRows
private theorem box30654_0_gram68_run0_eq : (box30654_0_gram67_left.bind (run row30654Orientation.signs 32 0x321031b521a4b19491a2b462a175a165715461432130312032b675a654a64386a764a4922130a4b9b3a992b764a792a742a797b6a2b632b68476a7649764a364ba72ba42a4b996b764b742b797b6a2b67586ba76b476b276)) = box30654_0_gram68_run0 := by decide +kernel

private def box30654_0_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram68_run0.bind (run row30654Orientation.signs 12 0x321031b521a4b19491a2b462a175a1657154614321303120))).map Grid.toRows)
private def box30654_0_gram68_run32 : Option (Grid 12) := box30654_0_gram68_run32Rows.map Grid.ofRows
private theorem box30654_0_gram68_run32_eq : (box30654_0_gram68_run0.bind (run row30654Orientation.signs 12 0x321031b521a4b19491a2b462a175a1657154614321303120)) = box30654_0_gram68_run32 := by decide +kernel

private theorem box30654_0_gram68_run : box30654_0_gram67_left.bind (run row30654Orientation.signs 44 0x321031b521a4b19491a2b462a175a165715461432130312032b675a654a64386a764a4922130a4b9b3a992b764a792a742a797b6a2b632b68476a7649764a364ba72ba42a4b996b764b742b797b6a2b67586ba76b476b276) = box30654_0_gram68_run32 :=
  run_from_eq row30654Orientation.signs 32 12 0x321031b521a4b19491a2b462a175a165715461432130312032b675a654a64386a764a4922130a4b9b3a992b764a792a742a797b6a2b632b68476a7649764a364ba72ba42a4b996b764b742b797b6a2b67586ba76b476b276 box30654_0_gram68_run0_eq (box30654_0_gram68_run32_eq)

def box30654_0_gram68 : Tree 12 := .close 44 0x321031b521a4b19491a2b462a175a165715461432130312032b675a654a64386a764a4922130a4b9b3a992b764a792a742a797b6a2b632b68476a7649764a364ba72ba42a4b996b764b742b797b6a2b67586ba76b476b276
private theorem box30654_0_gram68_checked : box30654_0_gram68.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram67_left = true :=
  Tree.checkToFrom_close_eq box30654_0_gram68_run (by decide +kernel)

private def box30654_0_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram67_right.bind (run row30654Orientation.signs 7 0x96b796a797b6976464b796a79764))).map Grid.toRows)
private def box30654_0_gram69_run0 : Option (Grid 12) := box30654_0_gram69_run0Rows.map Grid.ofRows
private theorem box30654_0_gram69_run0_eq : (box30654_0_gram67_right.bind (run row30654Orientation.signs 7 0x96b796a797b6976464b796a79764)) = box30654_0_gram69_run0 := by decide +kernel

private theorem box30654_0_gram69_run : box30654_0_gram67_right.bind (run row30654Orientation.signs 7 0x96b796a797b6976464b796a79764) = box30654_0_gram69_run0 :=
  box30654_0_gram69_run0_eq

def box30654_0_gram69 : Tree 12 := .close 7 0x96b796a797b6976464b796a79764
private theorem box30654_0_gram69_checked : box30654_0_gram69.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram67_right = true :=
  Tree.checkToFrom_close_eq box30654_0_gram69_run (by decide +kernel)

def box30654_0_gram67 : Tree 12 := .split 18 0x63a8a36496b797b6438663a896b797b6a364a4b963b863a896b797b6ba86a58643868476 6 7 (122610596330016) box30654_0_gram68 box30654_0_gram69
private theorem box30654_0_gram67_checked : box30654_0_gram67.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram66_left = true :=
  Tree.checkToFrom_split_eq box30654_0_gram67_run box30654_0_gram67_left_eq box30654_0_gram67_right_eq box30654_0_gram68_checked box30654_0_gram69_checked

private def box30654_0_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram66_right.bind (run row30654Orientation.signs 6 0x8264504184a654a6a5866385))).map Grid.toRows)
private def box30654_0_gram70_run0 : Option (Grid 12) := box30654_0_gram70_run0Rows.map Grid.ofRows
private theorem box30654_0_gram70_run0_eq : (box30654_0_gram66_right.bind (run row30654Orientation.signs 6 0x8264504184a654a6a5866385)) = box30654_0_gram70_run0 := by decide +kernel

private theorem box30654_0_gram70_run : box30654_0_gram66_right.bind (run row30654Orientation.signs 6 0x8264504184a654a6a5866385) = box30654_0_gram70_run0 :=
  box30654_0_gram70_run0_eq

private def box30654_0_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram70_run0 0 0 6 7 (122610596330016) false).map Grid.toRows)
private def box30654_0_gram70_left : Option (Grid 12) := box30654_0_gram70_leftRows.map Grid.ofRows
private theorem box30654_0_gram70_left_eq : splitChild? row30654Orientation.signs box30654_0_gram70_run0 0 0 6 7 (122610596330016) false = box30654_0_gram70_left := by decide +kernel

private def box30654_0_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram70_run0 0 0 6 7 (122610596330016) true).map Grid.toRows)
private def box30654_0_gram70_right : Option (Grid 12) := box30654_0_gram70_rightRows.map Grid.ofRows
private theorem box30654_0_gram70_right_eq : splitChild? row30654Orientation.signs box30654_0_gram70_run0 0 0 6 7 (122610596330016) true = box30654_0_gram70_right := by decide +kernel

private def box30654_0_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram70_left.bind (run row30654Orientation.signs 27 0x60436042405154a64386847650b3b082b072b05270428032a4b963b832b864b742b782b652b6b5a6b4a6ba865286ba76b876b2768276))).map Grid.toRows)
private def box30654_0_gram71_run0 : Option (Grid 12) := box30654_0_gram71_run0Rows.map Grid.ofRows
private theorem box30654_0_gram71_run0_eq : (box30654_0_gram70_left.bind (run row30654Orientation.signs 27 0x60436042405154a64386847650b3b082b072b05270428032a4b963b832b864b742b782b652b6b5a6b4a6ba865286ba76b876b2768276)) = box30654_0_gram71_run0 := by decide +kernel

private theorem box30654_0_gram71_run : box30654_0_gram70_left.bind (run row30654Orientation.signs 27 0x60436042405154a64386847650b3b082b072b05270428032a4b963b832b864b742b782b652b6b5a6b4a6ba865286ba76b876b2768276) = box30654_0_gram71_run0 :=
  box30654_0_gram71_run0_eq

def box30654_0_gram71 : Tree 12 := .close 27 0x60436042405154a64386847650b3b082b072b05270428032a4b963b832b864b742b782b652b6b5a6b4a6ba865286ba76b876b2768276
private theorem box30654_0_gram71_checked : box30654_0_gram71.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram70_left = true :=
  Tree.checkToFrom_close_eq box30654_0_gram71_run (by decide +kernel)

private def box30654_0_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram70_right.bind (run row30654Orientation.signs 9 0x96b796a797b6976496b764b796a797b69764))).map Grid.toRows)
private def box30654_0_gram72_run0 : Option (Grid 12) := box30654_0_gram72_run0Rows.map Grid.ofRows
private theorem box30654_0_gram72_run0_eq : (box30654_0_gram70_right.bind (run row30654Orientation.signs 9 0x96b796a797b6976496b764b796a797b69764)) = box30654_0_gram72_run0 := by decide +kernel

private theorem box30654_0_gram72_run : box30654_0_gram70_right.bind (run row30654Orientation.signs 9 0x96b796a797b6976496b764b796a797b69764) = box30654_0_gram72_run0 :=
  box30654_0_gram72_run0_eq

def box30654_0_gram72 : Tree 12 := .close 9 0x96b796a797b6976496b764b796a797b69764
private theorem box30654_0_gram72_checked : box30654_0_gram72.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram70_right = true :=
  Tree.checkToFrom_close_eq box30654_0_gram72_run (by decide +kernel)

def box30654_0_gram70 : Tree 12 := .split 6 0x8264504184a654a6a5866385 6 7 (122610596330016) box30654_0_gram71 box30654_0_gram72
private theorem box30654_0_gram70_checked : box30654_0_gram70.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram66_right = true :=
  Tree.checkToFrom_split_eq box30654_0_gram70_run box30654_0_gram70_left_eq box30654_0_gram70_right_eq box30654_0_gram71_checked box30654_0_gram72_checked

def box30654_0_gram66 : Tree 12 := .split 9 0x96a7976496a764a7a764976496a7976464b7 6 8 (-65066885281827) box30654_0_gram67 box30654_0_gram70
private theorem box30654_0_gram66_checked : box30654_0_gram66.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram65_left = true :=
  Tree.checkToFrom_split_eq box30654_0_gram66_run box30654_0_gram66_left_eq box30654_0_gram66_right_eq box30654_0_gram67_checked box30654_0_gram70_checked

private def box30654_0_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram65_right.bind (run row30654Orientation.signs 13 0x96b796a797b676a4976496b764b796a764a797b6a47676a49764))).map Grid.toRows)
private def box30654_0_gram73_run0 : Option (Grid 12) := box30654_0_gram73_run0Rows.map Grid.ofRows
private theorem box30654_0_gram73_run0_eq : (box30654_0_gram65_right.bind (run row30654Orientation.signs 13 0x96b796a797b676a4976496b764b796a764a797b6a47676a49764)) = box30654_0_gram73_run0 := by decide +kernel

private theorem box30654_0_gram73_run : box30654_0_gram65_right.bind (run row30654Orientation.signs 13 0x96b796a797b676a4976496b764b796a764a797b6a47676a49764) = box30654_0_gram73_run0 :=
  box30654_0_gram73_run0_eq

def box30654_0_gram73 : Tree 12 := .close 13 0x96b796a797b676a4976496b764b796a764a797b6a47676a49764
private theorem box30654_0_gram73_checked : box30654_0_gram73.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram65_right = true :=
  Tree.checkToFrom_close_eq box30654_0_gram73_run (by decide +kernel)

def box30654_0_gram65 : Tree 12 := .split 11 0x64b776a464b796a776a464b776a464b7b4a676a464b7 6 7 (136337594100354) box30654_0_gram66 box30654_0_gram73
private theorem box30654_0_gram65_checked : box30654_0_gram65.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram64_left = true :=
  Tree.checkToFrom_split_eq box30654_0_gram65_run box30654_0_gram65_left_eq box30654_0_gram65_right_eq box30654_0_gram66_checked box30654_0_gram73_checked

private def box30654_0_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram64_right.bind (run row30654Orientation.signs 1 0xa865))).map Grid.toRows)
private def box30654_0_gram74_run0 : Option (Grid 12) := box30654_0_gram74_run0Rows.map Grid.ofRows
private theorem box30654_0_gram74_run0_eq : (box30654_0_gram64_right.bind (run row30654Orientation.signs 1 0xa865)) = box30654_0_gram74_run0 := by decide +kernel

private theorem box30654_0_gram74_run : box30654_0_gram64_right.bind (run row30654Orientation.signs 1 0xa865) = box30654_0_gram74_run0 :=
  box30654_0_gram74_run0_eq

def box30654_0_gram74 : Tree 12 := .close 1 0xa865
private theorem box30654_0_gram74_checked : box30654_0_gram74.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram64_right = true :=
  Tree.checkToFrom_close_eq box30654_0_gram74_run (by decide +kernel)

def box30654_0_gram64 : Tree 12 := .split 5 0xb4a664b7b4a7ba85a586 6 8 (-47914549545855) box30654_0_gram65 box30654_0_gram74
private theorem box30654_0_gram64_checked : box30654_0_gram64.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram56_right = true :=
  Tree.checkToFrom_split_eq box30654_0_gram64_run box30654_0_gram64_left_eq box30654_0_gram64_right_eq box30654_0_gram65_checked box30654_0_gram74_checked

def box30654_0_gram56 : Tree 12 := .split 1 0x64a7 6 8 (-82219221017799) box30654_0_gram57 box30654_0_gram64
theorem box30654_0_gram56_checked : box30654_0_gram56.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box30654_0_gram56_run box30654_0_gram56_left_eq box30654_0_gram56_right_eq box30654_0_gram57_checked box30654_0_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
