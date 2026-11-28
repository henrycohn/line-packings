module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12077Box06.Bounds

/-! # Gram checks for row 12077 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12077_6_gram60_run : box12077_6_gram16_right.bind (run row12077Orientation.signs 0 0x0) = box12077_6_gram16_right :=
  run_from_zero row12077Orientation.signs 0 box12077_6_gram16_right

private def box12077_6_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram16_right 0 0 8 10 (-66641564686245) false).map Grid.toRows)
private def box12077_6_gram60_left : Option (Grid 12) := box12077_6_gram60_leftRows.map Grid.ofRows
private theorem box12077_6_gram60_left_eq : splitChild? row12077Orientation.signs box12077_6_gram16_right 0 0 8 10 (-66641564686245) false = box12077_6_gram60_left := by decide +kernel

private def box12077_6_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram16_right 0 0 8 10 (-66641564686245) true).map Grid.toRows)
private def box12077_6_gram60_right : Option (Grid 12) := box12077_6_gram60_rightRows.map Grid.ofRows
private theorem box12077_6_gram60_right_eq : splitChild? row12077Orientation.signs box12077_6_gram16_right 0 0 8 10 (-66641564686245) true = box12077_6_gram60_right := by decide +kernel

private def box12077_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram60_left.bind (run row12077Orientation.signs 11 0x52b8b5a8b2a8a8b682a6a6b8ba86a6b9a9b8a685a285))).map Grid.toRows)
private def box12077_6_gram61_run0 : Option (Grid 12) := box12077_6_gram61_run0Rows.map Grid.ofRows
private theorem box12077_6_gram61_run0_eq : (box12077_6_gram60_left.bind (run row12077Orientation.signs 11 0x52b8b5a8b2a8a8b682a6a6b8ba86a6b9a9b8a685a285)) = box12077_6_gram61_run0 := by decide +kernel

private theorem box12077_6_gram61_run : box12077_6_gram60_left.bind (run row12077Orientation.signs 11 0x52b8b5a8b2a8a8b682a6a6b8ba86a6b9a9b8a685a285) = box12077_6_gram61_run0 :=
  box12077_6_gram61_run0_eq

def box12077_6_gram61 : Tree 12 := .close 11 0x52b8b5a8b2a8a8b682a6a6b8ba86a6b9a9b8a685a285
private theorem box12077_6_gram61_checked : box12077_6_gram61.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram60_left = true :=
  Tree.checkToFrom_close_eq box12077_6_gram61_run (by decide +kernel)

private def box12077_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram60_right.bind (run row12077Orientation.signs 9 0xa376a6b8a6b9a9b8a0b8b0a8a685a085a083))).map Grid.toRows)
private def box12077_6_gram62_run0 : Option (Grid 12) := box12077_6_gram62_run0Rows.map Grid.ofRows
private theorem box12077_6_gram62_run0_eq : (box12077_6_gram60_right.bind (run row12077Orientation.signs 9 0xa376a6b8a6b9a9b8a0b8b0a8a685a085a083)) = box12077_6_gram62_run0 := by decide +kernel

private theorem box12077_6_gram62_run : box12077_6_gram60_right.bind (run row12077Orientation.signs 9 0xa376a6b8a6b9a9b8a0b8b0a8a685a085a083) = box12077_6_gram62_run0 :=
  box12077_6_gram62_run0_eq

private def box12077_6_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram62_run0 0 0 10 11 (-66641564686245) false).map Grid.toRows)
private def box12077_6_gram62_left : Option (Grid 12) := box12077_6_gram62_leftRows.map Grid.ofRows
private theorem box12077_6_gram62_left_eq : splitChild? row12077Orientation.signs box12077_6_gram62_run0 0 0 10 11 (-66641564686245) false = box12077_6_gram62_left := by decide +kernel

private def box12077_6_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram62_run0 0 0 10 11 (-66641564686245) true).map Grid.toRows)
private def box12077_6_gram62_right : Option (Grid 12) := box12077_6_gram62_rightRows.map Grid.ofRows
private theorem box12077_6_gram62_right_eq : splitChild? row12077Orientation.signs box12077_6_gram62_run0 0 0 10 11 (-66641564686245) true = box12077_6_gram62_right := by decide +kernel

private def box12077_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram62_left.bind (run row12077Orientation.signs 7 0x65b9b5a775a887ba84b9b4a9a9b8))).map Grid.toRows)
private def box12077_6_gram63_run0 : Option (Grid 12) := box12077_6_gram63_run0Rows.map Grid.ofRows
private theorem box12077_6_gram63_run0_eq : (box12077_6_gram62_left.bind (run row12077Orientation.signs 7 0x65b9b5a775a887ba84b9b4a9a9b8)) = box12077_6_gram63_run0 := by decide +kernel

private theorem box12077_6_gram63_run : box12077_6_gram62_left.bind (run row12077Orientation.signs 7 0x65b9b5a775a887ba84b9b4a9a9b8) = box12077_6_gram63_run0 :=
  box12077_6_gram63_run0_eq

private def box12077_6_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram63_run0 0 0 8 10 (-43352836386112) false).map Grid.toRows)
private def box12077_6_gram63_left : Option (Grid 12) := box12077_6_gram63_leftRows.map Grid.ofRows
private theorem box12077_6_gram63_left_eq : splitChild? row12077Orientation.signs box12077_6_gram63_run0 0 0 8 10 (-43352836386112) false = box12077_6_gram63_left := by decide +kernel

private def box12077_6_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12077Orientation.signs box12077_6_gram63_run0 0 0 8 10 (-43352836386112) true).map Grid.toRows)
private def box12077_6_gram63_right : Option (Grid 12) := box12077_6_gram63_rightRows.map Grid.ofRows
private theorem box12077_6_gram63_right_eq : splitChild? row12077Orientation.signs box12077_6_gram63_run0 0 0 8 10 (-43352836386112) true = box12077_6_gram63_right := by decide +kernel

private def box12077_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram63_left.bind (run row12077Orientation.signs 25 0x304143bab4a9a9b840b8b3a8b3a7a387a9b6a8b687a684a6ba86a68576b487ba74ba65b9b4a9a9b8a6b876a8b5a7ba86a685))).map Grid.toRows)
private def box12077_6_gram64_run0 : Option (Grid 12) := box12077_6_gram64_run0Rows.map Grid.ofRows
private theorem box12077_6_gram64_run0_eq : (box12077_6_gram63_left.bind (run row12077Orientation.signs 25 0x304143bab4a9a9b840b8b3a8b3a7a387a9b6a8b687a684a6ba86a68576b487ba74ba65b9b4a9a9b8a6b876a8b5a7ba86a685)) = box12077_6_gram64_run0 := by decide +kernel

private theorem box12077_6_gram64_run : box12077_6_gram63_left.bind (run row12077Orientation.signs 25 0x304143bab4a9a9b840b8b3a8b3a7a387a9b6a8b687a684a6ba86a68576b487ba74ba65b9b4a9a9b8a6b876a8b5a7ba86a685) = box12077_6_gram64_run0 :=
  box12077_6_gram64_run0_eq

def box12077_6_gram64 : Tree 12 := .close 25 0x304143bab4a9a9b840b8b3a8b3a7a387a9b6a8b687a684a6ba86a68576b487ba74ba65b9b4a9a9b8a6b876a8b5a7ba86a685
private theorem box12077_6_gram64_checked : box12077_6_gram64.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram63_left = true :=
  Tree.checkToFrom_close_eq box12077_6_gram64_run (by decide +kernel)

private def box12077_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram63_right.bind (run row12077Orientation.signs 32 0xa3b8b3a8a3b7b3a7a394431093b8b3a8a3b740314310b3a8a3b7409590544031431054bab3a8a3b790b6b586409550626032326065b865a8b3a860a8b5a790b6a38054bab4a9a9b8a6b8a0b890b875a854a8b0a860a8a685a083))).map Grid.toRows)
private def box12077_6_gram65_run0 : Option (Grid 12) := box12077_6_gram65_run0Rows.map Grid.ofRows
private theorem box12077_6_gram65_run0_eq : (box12077_6_gram63_right.bind (run row12077Orientation.signs 32 0xa3b8b3a8a3b7b3a7a394431093b8b3a8a3b740314310b3a8a3b7409590544031431054bab3a8a3b790b6b586409550626032326065b865a8b3a860a8b5a790b6a38054bab4a9a9b8a6b8a0b890b875a854a8b0a860a8a685a083)) = box12077_6_gram65_run0 := by decide +kernel

private def box12077_6_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram65_run0.bind (run row12077Orientation.signs 13 0xa3b8b3a8a3b7b3a7a394431093b8b3a8a3b740314310b3a8a3b7))).map Grid.toRows)
private def box12077_6_gram65_run32 : Option (Grid 12) := box12077_6_gram65_run32Rows.map Grid.ofRows
private theorem box12077_6_gram65_run32_eq : (box12077_6_gram65_run0.bind (run row12077Orientation.signs 13 0xa3b8b3a8a3b7b3a7a394431093b8b3a8a3b740314310b3a8a3b7)) = box12077_6_gram65_run32 := by decide +kernel

private theorem box12077_6_gram65_run : box12077_6_gram63_right.bind (run row12077Orientation.signs 45 0xa3b8b3a8a3b7b3a7a394431093b8b3a8a3b740314310b3a8a3b7409590544031431054bab3a8a3b790b6b586409550626032326065b865a8b3a860a8b5a790b6a38054bab4a9a9b8a6b8a0b890b875a854a8b0a860a8a685a083) = box12077_6_gram65_run32 :=
  run_from_eq row12077Orientation.signs 32 13 0xa3b8b3a8a3b7b3a7a394431093b8b3a8a3b740314310b3a8a3b7409590544031431054bab3a8a3b790b6b586409550626032326065b865a8b3a860a8b5a790b6a38054bab4a9a9b8a6b8a0b890b875a854a8b0a860a8a685a083 box12077_6_gram65_run0_eq (box12077_6_gram65_run32_eq)

def box12077_6_gram65 : Tree 12 := .close 45 0xa3b8b3a8a3b7b3a7a394431093b8b3a8a3b740314310b3a8a3b7409590544031431054bab3a8a3b790b6b586409550626032326065b865a8b3a860a8b5a790b6a38054bab4a9a9b8a6b8a0b890b875a854a8b0a860a8a685a083
private theorem box12077_6_gram65_checked : box12077_6_gram65.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram63_right = true :=
  Tree.checkToFrom_close_eq box12077_6_gram65_run (by decide +kernel)

def box12077_6_gram63 : Tree 12 := .split 7 0x65b9b5a775a887ba84b9b4a9a9b8 8 10 (-43352836386112) box12077_6_gram64 box12077_6_gram65
private theorem box12077_6_gram63_checked : box12077_6_gram63.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram62_left = true :=
  Tree.checkToFrom_split_eq box12077_6_gram63_run box12077_6_gram63_left_eq box12077_6_gram63_right_eq box12077_6_gram64_checked box12077_6_gram65_checked

private def box12077_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram62_right.bind (run row12077Orientation.signs 32 0x60b990b8b096809690a4a09460324031326063204310a0b860b8b0a8a8b690b680a640a6a986a062a6526032403165a03260431060b8b0a840a6a286a062a652403165a0a28682a5a65265a043baa28660323260a2505092a38090b860b8b0a860a890b6a08360a8a376a6b8a0b8))).map Grid.toRows)
private def box12077_6_gram66_run0 : Option (Grid 12) := box12077_6_gram66_run0Rows.map Grid.ofRows
private theorem box12077_6_gram66_run0_eq : (box12077_6_gram62_right.bind (run row12077Orientation.signs 32 0x60b990b8b096809690a4a09460324031326063204310a0b860b8b0a8a8b690b680a640a6a986a062a6526032403165a03260431060b8b0a840a6a286a062a652403165a0a28682a5a65265a043baa28660323260a2505092a38090b860b8b0a860a890b6a08360a8a376a6b8a0b8)) = box12077_6_gram66_run0 := by decide +kernel

private def box12077_6_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12077_6_gram66_run0.bind (run row12077Orientation.signs 23 0x60b990b8b096809690a4a09460324031326063204310a0b860b8b0a8a8b690b680a640a6a986a062a65260324031))).map Grid.toRows)
private def box12077_6_gram66_run32 : Option (Grid 12) := box12077_6_gram66_run32Rows.map Grid.ofRows
private theorem box12077_6_gram66_run32_eq : (box12077_6_gram66_run0.bind (run row12077Orientation.signs 23 0x60b990b8b096809690a4a09460324031326063204310a0b860b8b0a8a8b690b680a640a6a986a062a65260324031)) = box12077_6_gram66_run32 := by decide +kernel

private theorem box12077_6_gram66_run : box12077_6_gram62_right.bind (run row12077Orientation.signs 55 0x60b990b8b096809690a4a09460324031326063204310a0b860b8b0a8a8b690b680a640a6a986a062a6526032403165a03260431060b8b0a840a6a286a062a652403165a0a28682a5a65265a043baa28660323260a2505092a38090b860b8b0a860a890b6a08360a8a376a6b8a0b8) = box12077_6_gram66_run32 :=
  run_from_eq row12077Orientation.signs 32 23 0x60b990b8b096809690a4a09460324031326063204310a0b860b8b0a8a8b690b680a640a6a986a062a6526032403165a03260431060b8b0a840a6a286a062a652403165a0a28682a5a65265a043baa28660323260a2505092a38090b860b8b0a860a890b6a08360a8a376a6b8a0b8 box12077_6_gram66_run0_eq (box12077_6_gram66_run32_eq)

def box12077_6_gram66 : Tree 12 := .close 55 0x60b990b8b096809690a4a09460324031326063204310a0b860b8b0a8a8b690b680a640a6a986a062a6526032403165a03260431060b8b0a840a6a286a062a652403165a0a28682a5a65265a043baa28660323260a2505092a38090b860b8b0a860a890b6a08360a8a376a6b8a0b8
private theorem box12077_6_gram66_checked : box12077_6_gram66.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram62_right = true :=
  Tree.checkToFrom_close_eq box12077_6_gram66_run (by decide +kernel)

def box12077_6_gram62 : Tree 12 := .split 9 0xa376a6b8a6b9a9b8a0b8b0a8a685a085a083 10 11 (-66641564686245) box12077_6_gram63 box12077_6_gram66
private theorem box12077_6_gram62_checked : box12077_6_gram62.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram60_right = true :=
  Tree.checkToFrom_split_eq box12077_6_gram62_run box12077_6_gram62_left_eq box12077_6_gram62_right_eq box12077_6_gram63_checked box12077_6_gram66_checked

def box12077_6_gram60 : Tree 12 := .split 0 0x0 8 10 (-66641564686245) box12077_6_gram61 box12077_6_gram62
theorem box12077_6_gram60_checked : box12077_6_gram60.checkToFrom row12077Orientation.signs (fun _ => false) box12077_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box12077_6_gram60_run box12077_6_gram60_left_eq box12077_6_gram60_right_eq box12077_6_gram61_checked box12077_6_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
