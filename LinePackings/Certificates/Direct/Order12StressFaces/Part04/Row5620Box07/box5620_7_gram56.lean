module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box07.Bounds

/-! # Gram checks for row 5620 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram0_right.bind (run row5620Orientation.signs 8 0x2130321082639362916250623261213032106032326121303210326121303210326121303210))).map Grid.toRows)
private def box5620_7_gram56_run0 : Option (Grid 12) := box5620_7_gram56_run0Rows.map Grid.ofRows
private theorem box5620_7_gram56_run0_eq : (box5620_7_gram0_right.bind (run row5620Orientation.signs 8 0x2130321082639362916250623261213032106032326121303210326121303210326121303210)) = box5620_7_gram56_run0 := by decide +kernel

private def box5620_7_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram56_run0.bind (run row5620Orientation.signs 8 0x21303210826393629162506232612130321060323261))).map Grid.toRows)
private def box5620_7_gram56_run8 : Option (Grid 12) := box5620_7_gram56_run8Rows.map Grid.ofRows
private theorem box5620_7_gram56_run8_eq : (box5620_7_gram56_run0.bind (run row5620Orientation.signs 8 0x21303210826393629162506232612130321060323261)) = box5620_7_gram56_run8 := by decide +kernel

private def box5620_7_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram56_run8.bind (run row5620Orientation.signs 3 0x213032108263))).map Grid.toRows)
private def box5620_7_gram56_run16 : Option (Grid 12) := box5620_7_gram56_run16Rows.map Grid.ofRows
private theorem box5620_7_gram56_run16_eq : (box5620_7_gram56_run8.bind (run row5620Orientation.signs 3 0x213032108263)) = box5620_7_gram56_run16 := by decide +kernel

private theorem box5620_7_gram56_run : box5620_7_gram0_right.bind (run row5620Orientation.signs 19 0x2130321082639362916250623261213032106032326121303210326121303210326121303210) = box5620_7_gram56_run16 :=
  run_from_eq row5620Orientation.signs 8 11 0x2130321082639362916250623261213032106032326121303210326121303210326121303210 box5620_7_gram56_run0_eq (run_from_eq row5620Orientation.signs 8 3 0x21303210826393629162506232612130321060323261 box5620_7_gram56_run8_eq (box5620_7_gram56_run16_eq))

private def box5620_7_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram56_run16 0 0 1 9 (106738709684075) false).map Grid.toRows)
private def box5620_7_gram56_left : Option (Grid 12) := box5620_7_gram56_leftRows.map Grid.ofRows
private theorem box5620_7_gram56_left_eq : splitChild? row5620Orientation.signs box5620_7_gram56_run16 0 0 1 9 (106738709684075) false = box5620_7_gram56_left := by decide +kernel

private def box5620_7_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram56_run16 0 0 1 9 (106738709684075) true).map Grid.toRows)
private def box5620_7_gram56_right : Option (Grid 12) := box5620_7_gram56_rightRows.map Grid.ofRows
private theorem box5620_7_gram56_right_eq : splitChild? row5620Orientation.signs box5620_7_gram56_run16 0 0 1 9 (106738709684075) true = box5620_7_gram56_right := by decide +kernel

private theorem box5620_7_gram57_run : box5620_7_gram56_left.bind (run row5620Orientation.signs 0 0x0) = box5620_7_gram56_left :=
  run_from_zero row5620Orientation.signs 0 box5620_7_gram56_left

private def box5620_7_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram56_left 0 0 3 9 (-128022280355604) false).map Grid.toRows)
private def box5620_7_gram57_left : Option (Grid 12) := box5620_7_gram57_leftRows.map Grid.ofRows
private theorem box5620_7_gram57_left_eq : splitChild? row5620Orientation.signs box5620_7_gram56_left 0 0 3 9 (-128022280355604) false = box5620_7_gram57_left := by decide +kernel

private def box5620_7_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram56_left 0 0 3 9 (-128022280355604) true).map Grid.toRows)
private def box5620_7_gram57_right : Option (Grid 12) := box5620_7_gram57_rightRows.map Grid.ofRows
private theorem box5620_7_gram57_right_eq : splitChild? row5620Orientation.signs box5620_7_gram56_left 0 0 3 9 (-128022280355604) true = box5620_7_gram57_right := by decide +kernel

private def box5620_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram57_left.bind (run row5620Orientation.signs 3 0x726390739843))).map Grid.toRows)
private def box5620_7_gram58_run0 : Option (Grid 12) := box5620_7_gram58_run0Rows.map Grid.ofRows
private theorem box5620_7_gram58_run0_eq : (box5620_7_gram57_left.bind (run row5620Orientation.signs 3 0x726390739843)) = box5620_7_gram58_run0 := by decide +kernel

private theorem box5620_7_gram58_run : box5620_7_gram57_left.bind (run row5620Orientation.signs 3 0x726390739843) = box5620_7_gram58_run0 :=
  box5620_7_gram58_run0_eq

private def box5620_7_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram58_run0 0 0 7 9 (-67545793703079) false).map Grid.toRows)
private def box5620_7_gram58_left : Option (Grid 12) := box5620_7_gram58_leftRows.map Grid.ofRows
private theorem box5620_7_gram58_left_eq : splitChild? row5620Orientation.signs box5620_7_gram58_run0 0 0 7 9 (-67545793703079) false = box5620_7_gram58_left := by decide +kernel

private def box5620_7_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram58_run0 0 0 7 9 (-67545793703079) true).map Grid.toRows)
private def box5620_7_gram58_right : Option (Grid 12) := box5620_7_gram58_rightRows.map Grid.ofRows
private theorem box5620_7_gram58_right_eq : splitChild? row5620Orientation.signs box5620_7_gram58_run0 0 0 7 9 (-67545793703079) true = box5620_7_gram58_right := by decide +kernel

private theorem box5620_7_gram59_run : box5620_7_gram58_left.bind (run row5620Orientation.signs 0 0x0) = box5620_7_gram58_left :=
  run_from_zero row5620Orientation.signs 0 box5620_7_gram58_left

private def box5620_7_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram58_left 0 0 1 9 (63942655578427) false).map Grid.toRows)
private def box5620_7_gram59_left : Option (Grid 12) := box5620_7_gram59_leftRows.map Grid.ofRows
private theorem box5620_7_gram59_left_eq : splitChild? row5620Orientation.signs box5620_7_gram58_left 0 0 1 9 (63942655578427) false = box5620_7_gram59_left := by decide +kernel

private def box5620_7_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram58_left 0 0 1 9 (63942655578427) true).map Grid.toRows)
private def box5620_7_gram59_right : Option (Grid 12) := box5620_7_gram59_rightRows.map Grid.ofRows
private theorem box5620_7_gram59_right_eq : splitChild? row5620Orientation.signs box5620_7_gram58_left 0 0 1 9 (63942655578427) true = box5620_7_gram59_right := by decide +kernel

private theorem box5620_7_gram60_run : box5620_7_gram59_left.bind (run row5620Orientation.signs 0 0x0) = box5620_7_gram59_left :=
  run_from_zero row5620Orientation.signs 0 box5620_7_gram59_left

private def box5620_7_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram59_left 0 0 3 9 (-167382825374790) false).map Grid.toRows)
private def box5620_7_gram60_left : Option (Grid 12) := box5620_7_gram60_leftRows.map Grid.ofRows
private theorem box5620_7_gram60_left_eq : splitChild? row5620Orientation.signs box5620_7_gram59_left 0 0 3 9 (-167382825374790) false = box5620_7_gram60_left := by decide +kernel

private def box5620_7_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram59_left 0 0 3 9 (-167382825374790) true).map Grid.toRows)
private def box5620_7_gram60_right : Option (Grid 12) := box5620_7_gram60_rightRows.map Grid.ofRows
private theorem box5620_7_gram60_right_eq : splitChild? row5620Orientation.signs box5620_7_gram59_left 0 0 3 9 (-167382825374790) true = box5620_7_gram60_right := by decide +kernel

private def box5620_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram60_left.bind (run row5620Orientation.signs 4 0x6097769390739063))).map Grid.toRows)
private def box5620_7_gram61_run0 : Option (Grid 12) := box5620_7_gram61_run0Rows.map Grid.ofRows
private theorem box5620_7_gram61_run0_eq : (box5620_7_gram60_left.bind (run row5620Orientation.signs 4 0x6097769390739063)) = box5620_7_gram61_run0 := by decide +kernel

private theorem box5620_7_gram61_run : box5620_7_gram60_left.bind (run row5620Orientation.signs 4 0x6097769390739063) = box5620_7_gram61_run0 :=
  box5620_7_gram61_run0_eq

private def box5620_7_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram61_run0 0 0 7 9 (-90745389818229) false).map Grid.toRows)
private def box5620_7_gram61_left : Option (Grid 12) := box5620_7_gram61_leftRows.map Grid.ofRows
private theorem box5620_7_gram61_left_eq : splitChild? row5620Orientation.signs box5620_7_gram61_run0 0 0 7 9 (-90745389818229) false = box5620_7_gram61_left := by decide +kernel

private def box5620_7_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram61_run0 0 0 7 9 (-90745389818229) true).map Grid.toRows)
private def box5620_7_gram61_right : Option (Grid 12) := box5620_7_gram61_rightRows.map Grid.ofRows
private theorem box5620_7_gram61_right_eq : splitChild? row5620Orientation.signs box5620_7_gram61_run0 0 0 7 9 (-90745389818229) true = box5620_7_gram61_right := by decide +kernel

private def box5620_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram61_left.bind (run row5620Orientation.signs 5 0xa173a063a697a3977196))).map Grid.toRows)
private def box5620_7_gram62_run0 : Option (Grid 12) := box5620_7_gram62_run0Rows.map Grid.ofRows
private theorem box5620_7_gram62_run0_eq : (box5620_7_gram61_left.bind (run row5620Orientation.signs 5 0xa173a063a697a3977196)) = box5620_7_gram62_run0 := by decide +kernel

private theorem box5620_7_gram62_run : box5620_7_gram61_left.bind (run row5620Orientation.signs 5 0xa173a063a697a3977196) = box5620_7_gram62_run0 :=
  box5620_7_gram62_run0_eq

private def box5620_7_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram62_run0 0 0 3 9 (-187063097884383) false).map Grid.toRows)
private def box5620_7_gram62_left : Option (Grid 12) := box5620_7_gram62_leftRows.map Grid.ofRows
private theorem box5620_7_gram62_left_eq : splitChild? row5620Orientation.signs box5620_7_gram62_run0 0 0 3 9 (-187063097884383) false = box5620_7_gram62_left := by decide +kernel

private def box5620_7_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram62_run0 0 0 3 9 (-187063097884383) true).map Grid.toRows)
private def box5620_7_gram62_right : Option (Grid 12) := box5620_7_gram62_rightRows.map Grid.ofRows
private theorem box5620_7_gram62_right_eq : splitChild? row5620Orientation.signs box5620_7_gram62_run0 0 0 3 9 (-187063097884383) true = box5620_7_gram62_right := by decide +kernel

private def box5620_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram62_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_7_gram63_run0 : Option (Grid 12) := box5620_7_gram63_run0Rows.map Grid.ofRows
private theorem box5620_7_gram63_run0_eq : (box5620_7_gram62_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_7_gram63_run0 := by decide +kernel

private theorem box5620_7_gram63_run : box5620_7_gram62_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_7_gram63_run0 :=
  box5620_7_gram63_run0_eq

def box5620_7_gram63 : Tree 12 := .close 1 0x9031
private theorem box5620_7_gram63_checked : box5620_7_gram63.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram62_left = true :=
  Tree.checkToFrom_close_eq box5620_7_gram63_run (by decide +kernel)

private def box5620_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram62_right.bind (run row5620Orientation.signs 8 0x72a5a29595a275907290a29595a250a2a092a29192612190a176a295716395a2a29192612190a697a097a176769391739063))).map Grid.toRows)
private def box5620_7_gram64_run0 : Option (Grid 12) := box5620_7_gram64_run0Rows.map Grid.ofRows
private theorem box5620_7_gram64_run0_eq : (box5620_7_gram62_right.bind (run row5620Orientation.signs 8 0x72a5a29595a275907290a29595a250a2a092a29192612190a176a295716395a2a29192612190a697a097a176769391739063)) = box5620_7_gram64_run0 := by decide +kernel

private def box5620_7_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram64_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a275907290a29595a250a2a092a29192612190a176a295716395a2a291))).map Grid.toRows)
private def box5620_7_gram64_run8 : Option (Grid 12) := box5620_7_gram64_run8Rows.map Grid.ofRows
private theorem box5620_7_gram64_run8_eq : (box5620_7_gram64_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a275907290a29595a250a2a092a29192612190a176a295716395a2a291)) = box5620_7_gram64_run8 := by decide +kernel

private def box5620_7_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram64_run8.bind (run row5620Orientation.signs 8 0x72a5a29595a275907290a29595a250a2a092))).map Grid.toRows)
private def box5620_7_gram64_run16 : Option (Grid 12) := box5620_7_gram64_run16Rows.map Grid.ofRows
private theorem box5620_7_gram64_run16_eq : (box5620_7_gram64_run8.bind (run row5620Orientation.signs 8 0x72a5a29595a275907290a29595a250a2a092)) = box5620_7_gram64_run16 := by decide +kernel

private def box5620_7_gram64_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram64_run16.bind (run row5620Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5620_7_gram64_run24 : Option (Grid 12) := box5620_7_gram64_run24Rows.map Grid.ofRows
private theorem box5620_7_gram64_run24_eq : (box5620_7_gram64_run16.bind (run row5620Orientation.signs 1 0x72a5)) = box5620_7_gram64_run24 := by decide +kernel

private theorem box5620_7_gram64_run : box5620_7_gram62_right.bind (run row5620Orientation.signs 25 0x72a5a29595a275907290a29595a250a2a092a29192612190a176a295716395a2a29192612190a697a097a176769391739063) = box5620_7_gram64_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0x72a5a29595a275907290a29595a250a2a092a29192612190a176a295716395a2a29192612190a697a097a176769391739063 box5620_7_gram64_run0_eq (run_from_eq row5620Orientation.signs 8 9 0x72a5a29595a275907290a29595a250a2a092a29192612190a176a295716395a2a291 box5620_7_gram64_run8_eq (run_from_eq row5620Orientation.signs 8 1 0x72a5a29595a275907290a29595a250a2a092 box5620_7_gram64_run16_eq (box5620_7_gram64_run24_eq)))

def box5620_7_gram64 : Tree 12 := .close 25 0x72a5a29595a275907290a29595a250a2a092a29192612190a176a295716395a2a29192612190a697a097a176769391739063
private theorem box5620_7_gram64_checked : box5620_7_gram64.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram62_right = true :=
  Tree.checkToFrom_close_eq box5620_7_gram64_run (by decide +kernel)

def box5620_7_gram62 : Tree 12 := .split 5 0xa173a063a697a3977196 3 9 (-187063097884383) box5620_7_gram63 box5620_7_gram64
private theorem box5620_7_gram62_checked : box5620_7_gram62.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram61_left = true :=
  Tree.checkToFrom_split_eq box5620_7_gram62_run box5620_7_gram62_left_eq box5620_7_gram62_right_eq box5620_7_gram63_checked box5620_7_gram64_checked

private def box5620_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram61_right.bind (run row5620Orientation.signs 8 0x72a5a29575907290a2979076769395a2509292617290219061309310a297609790767693976391639261729021909130613093106097907676939073))).map Grid.toRows)
private def box5620_7_gram65_run0 : Option (Grid 12) := box5620_7_gram65_run0Rows.map Grid.ofRows
private theorem box5620_7_gram65_run0_eq : (box5620_7_gram61_right.bind (run row5620Orientation.signs 8 0x72a5a29575907290a2979076769395a2509292617290219061309310a297609790767693976391639261729021909130613093106097907676939073)) = box5620_7_gram65_run0 := by decide +kernel

private def box5620_7_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram65_run0.bind (run row5620Orientation.signs 8 0x72a5a29575907290a2979076769395a2509292617290219061309310a2976097907676939763916392617290))).map Grid.toRows)
private def box5620_7_gram65_run8 : Option (Grid 12) := box5620_7_gram65_run8Rows.map Grid.ofRows
private theorem box5620_7_gram65_run8_eq : (box5620_7_gram65_run0.bind (run row5620Orientation.signs 8 0x72a5a29575907290a2979076769395a2509292617290219061309310a2976097907676939763916392617290)) = box5620_7_gram65_run8 := by decide +kernel

private def box5620_7_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram65_run8.bind (run row5620Orientation.signs 8 0x72a5a29575907290a2979076769395a2509292617290219061309310))).map Grid.toRows)
private def box5620_7_gram65_run16 : Option (Grid 12) := box5620_7_gram65_run16Rows.map Grid.ofRows
private theorem box5620_7_gram65_run16_eq : (box5620_7_gram65_run8.bind (run row5620Orientation.signs 8 0x72a5a29575907290a2979076769395a2509292617290219061309310)) = box5620_7_gram65_run16 := by decide +kernel

private def box5620_7_gram65_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram65_run16.bind (run row5620Orientation.signs 6 0x72a5a29575907290a2979076))).map Grid.toRows)
private def box5620_7_gram65_run24 : Option (Grid 12) := box5620_7_gram65_run24Rows.map Grid.ofRows
private theorem box5620_7_gram65_run24_eq : (box5620_7_gram65_run16.bind (run row5620Orientation.signs 6 0x72a5a29575907290a2979076)) = box5620_7_gram65_run24 := by decide +kernel

private theorem box5620_7_gram65_run : box5620_7_gram61_right.bind (run row5620Orientation.signs 30 0x72a5a29575907290a2979076769395a2509292617290219061309310a297609790767693976391639261729021909130613093106097907676939073) = box5620_7_gram65_run24 :=
  run_from_eq row5620Orientation.signs 8 22 0x72a5a29575907290a2979076769395a2509292617290219061309310a297609790767693976391639261729021909130613093106097907676939073 box5620_7_gram65_run0_eq (run_from_eq row5620Orientation.signs 8 14 0x72a5a29575907290a2979076769395a2509292617290219061309310a2976097907676939763916392617290 box5620_7_gram65_run8_eq (run_from_eq row5620Orientation.signs 8 6 0x72a5a29575907290a2979076769395a2509292617290219061309310 box5620_7_gram65_run16_eq (box5620_7_gram65_run24_eq)))

def box5620_7_gram65 : Tree 12 := .close 30 0x72a5a29575907290a2979076769395a2509292617290219061309310a297609790767693976391639261729021909130613093106097907676939073
private theorem box5620_7_gram65_checked : box5620_7_gram65.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram61_right = true :=
  Tree.checkToFrom_close_eq box5620_7_gram65_run (by decide +kernel)

def box5620_7_gram61 : Tree 12 := .split 4 0x6097769390739063 7 9 (-90745389818229) box5620_7_gram62 box5620_7_gram65
private theorem box5620_7_gram61_checked : box5620_7_gram61.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram60_left = true :=
  Tree.checkToFrom_split_eq box5620_7_gram61_run box5620_7_gram61_left_eq box5620_7_gram61_right_eq box5620_7_gram62_checked box5620_7_gram65_checked

private def box5620_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram60_right.bind (run row5620Orientation.signs 3 0x719676939063))).map Grid.toRows)
private def box5620_7_gram66_run0 : Option (Grid 12) := box5620_7_gram66_run0Rows.map Grid.ofRows
private theorem box5620_7_gram66_run0_eq : (box5620_7_gram60_right.bind (run row5620Orientation.signs 3 0x719676939063)) = box5620_7_gram66_run0 := by decide +kernel

private theorem box5620_7_gram66_run : box5620_7_gram60_right.bind (run row5620Orientation.signs 3 0x719676939063) = box5620_7_gram66_run0 :=
  box5620_7_gram66_run0_eq

private def box5620_7_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram66_run0 0 0 7 9 (-90745389818229) false).map Grid.toRows)
private def box5620_7_gram66_left : Option (Grid 12) := box5620_7_gram66_leftRows.map Grid.ofRows
private theorem box5620_7_gram66_left_eq : splitChild? row5620Orientation.signs box5620_7_gram66_run0 0 0 7 9 (-90745389818229) false = box5620_7_gram66_left := by decide +kernel

private def box5620_7_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram66_run0 0 0 7 9 (-90745389818229) true).map Grid.toRows)
private def box5620_7_gram66_right : Option (Grid 12) := box5620_7_gram66_rightRows.map Grid.ofRows
private theorem box5620_7_gram66_right_eq : splitChild? row5620Orientation.signs box5620_7_gram66_run0 0 0 7 9 (-90745389818229) true = box5620_7_gram66_right := by decide +kernel

private def box5620_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram66_left.bind (run row5620Orientation.signs 2 0xa173a397))).map Grid.toRows)
private def box5620_7_gram67_run0 : Option (Grid 12) := box5620_7_gram67_run0Rows.map Grid.ofRows
private theorem box5620_7_gram67_run0_eq : (box5620_7_gram66_left.bind (run row5620Orientation.signs 2 0xa173a397)) = box5620_7_gram67_run0 := by decide +kernel

private theorem box5620_7_gram67_run : box5620_7_gram66_left.bind (run row5620Orientation.signs 2 0xa173a397) = box5620_7_gram67_run0 :=
  box5620_7_gram67_run0_eq

private def box5620_7_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram67_run0 0 0 1 9 (42544628525603) false).map Grid.toRows)
private def box5620_7_gram67_left : Option (Grid 12) := box5620_7_gram67_leftRows.map Grid.ofRows
private theorem box5620_7_gram67_left_eq : splitChild? row5620Orientation.signs box5620_7_gram67_run0 0 0 1 9 (42544628525603) false = box5620_7_gram67_left := by decide +kernel

private def box5620_7_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram67_run0 0 0 1 9 (42544628525603) true).map Grid.toRows)
private def box5620_7_gram67_right : Option (Grid 12) := box5620_7_gram67_rightRows.map Grid.ofRows
private theorem box5620_7_gram67_right_eq : splitChild? row5620Orientation.signs box5620_7_gram67_run0 0 0 1 9 (42544628525603) true = box5620_7_gram67_right := by decide +kernel

private def box5620_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram67_left.bind (run row5620Orientation.signs 8 0x7132729121303210329772a5a29595a2a291759021303210a19795a27192907250626032a291926121303210329772a5a2957590729395a250626032a2919261326121903210a29595a2a29192612190a295a17395a2a29192617190))).map Grid.toRows)
private def box5620_7_gram68_run0 : Option (Grid 12) := box5620_7_gram68_run0Rows.map Grid.ofRows
private theorem box5620_7_gram68_run0_eq : (box5620_7_gram67_left.bind (run row5620Orientation.signs 8 0x7132729121303210329772a5a29595a2a291759021303210a19795a27192907250626032a291926121303210329772a5a2957590729395a250626032a2919261326121903210a29595a2a29192612190a295a17395a2a29192617190)) = box5620_7_gram68_run0 := by decide +kernel

private def box5620_7_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram68_run0.bind (run row5620Orientation.signs 8 0x7132729121303210329772a5a29595a2a291759021303210a19795a27192907250626032a291926121303210329772a5a2957590729395a250626032a2919261326121903210a29595a2a291))).map Grid.toRows)
private def box5620_7_gram68_run8 : Option (Grid 12) := box5620_7_gram68_run8Rows.map Grid.ofRows
private theorem box5620_7_gram68_run8_eq : (box5620_7_gram68_run0.bind (run row5620Orientation.signs 8 0x7132729121303210329772a5a29595a2a291759021303210a19795a27192907250626032a291926121303210329772a5a2957590729395a250626032a2919261326121903210a29595a2a291)) = box5620_7_gram68_run8 := by decide +kernel

private def box5620_7_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram68_run8.bind (run row5620Orientation.signs 8 0x7132729121303210329772a5a29595a2a291759021303210a19795a27192907250626032a291926121303210329772a5a2957590729395a250626032))).map Grid.toRows)
private def box5620_7_gram68_run16 : Option (Grid 12) := box5620_7_gram68_run16Rows.map Grid.ofRows
private theorem box5620_7_gram68_run16_eq : (box5620_7_gram68_run8.bind (run row5620Orientation.signs 8 0x7132729121303210329772a5a29595a2a291759021303210a19795a27192907250626032a291926121303210329772a5a2957590729395a250626032)) = box5620_7_gram68_run16 := by decide +kernel

private def box5620_7_gram68_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram68_run16.bind (run row5620Orientation.signs 8 0x7132729121303210329772a5a29595a2a291759021303210a19795a27192907250626032a291926121303210))).map Grid.toRows)
private def box5620_7_gram68_run24 : Option (Grid 12) := box5620_7_gram68_run24Rows.map Grid.ofRows
private theorem box5620_7_gram68_run24_eq : (box5620_7_gram68_run16.bind (run row5620Orientation.signs 8 0x7132729121303210329772a5a29595a2a291759021303210a19795a27192907250626032a291926121303210)) = box5620_7_gram68_run24 := by decide +kernel

private def box5620_7_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram68_run24.bind (run row5620Orientation.signs 8 0x7132729121303210329772a5a29595a2a291759021303210a19795a2))).map Grid.toRows)
private def box5620_7_gram68_run32 : Option (Grid 12) := box5620_7_gram68_run32Rows.map Grid.ofRows
private theorem box5620_7_gram68_run32_eq : (box5620_7_gram68_run24.bind (run row5620Orientation.signs 8 0x7132729121303210329772a5a29595a2a291759021303210a19795a2)) = box5620_7_gram68_run32 := by decide +kernel

private def box5620_7_gram68_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram68_run32.bind (run row5620Orientation.signs 6 0x7132729121303210329772a5))).map Grid.toRows)
private def box5620_7_gram68_run40 : Option (Grid 12) := box5620_7_gram68_run40Rows.map Grid.ofRows
private theorem box5620_7_gram68_run40_eq : (box5620_7_gram68_run32.bind (run row5620Orientation.signs 6 0x7132729121303210329772a5)) = box5620_7_gram68_run40 := by decide +kernel

private theorem box5620_7_gram68_run : box5620_7_gram67_left.bind (run row5620Orientation.signs 46 0x7132729121303210329772a5a29595a2a291759021303210a19795a27192907250626032a291926121303210329772a5a2957590729395a250626032a2919261326121903210a29595a2a29192612190a295a17395a2a29192617190) = box5620_7_gram68_run40 :=
  run_from_eq row5620Orientation.signs 8 38 0x7132729121303210329772a5a29595a2a291759021303210a19795a27192907250626032a291926121303210329772a5a2957590729395a250626032a2919261326121903210a29595a2a29192612190a295a17395a2a29192617190 box5620_7_gram68_run0_eq (run_from_eq row5620Orientation.signs 8 30 0x7132729121303210329772a5a29595a2a291759021303210a19795a27192907250626032a291926121303210329772a5a2957590729395a250626032a2919261326121903210a29595a2a291 box5620_7_gram68_run8_eq (run_from_eq row5620Orientation.signs 8 22 0x7132729121303210329772a5a29595a2a291759021303210a19795a27192907250626032a291926121303210329772a5a2957590729395a250626032 box5620_7_gram68_run16_eq (run_from_eq row5620Orientation.signs 8 14 0x7132729121303210329772a5a29595a2a291759021303210a19795a27192907250626032a291926121303210 box5620_7_gram68_run24_eq (run_from_eq row5620Orientation.signs 8 6 0x7132729121303210329772a5a29595a2a291759021303210a19795a2 box5620_7_gram68_run32_eq (box5620_7_gram68_run40_eq)))))

def box5620_7_gram68 : Tree 12 := .close 46 0x7132729121303210329772a5a29595a2a291759021303210a19795a27192907250626032a291926121303210329772a5a2957590729395a250626032a2919261326121903210a29595a2a29192612190a295a17395a2a29192617190
private theorem box5620_7_gram68_checked : box5620_7_gram68.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram67_left = true :=
  Tree.checkToFrom_close_eq box5620_7_gram68_run (by decide +kernel)

private def box5620_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram67_right.bind (run row5620Orientation.signs 2 0x82918194))).map Grid.toRows)
private def box5620_7_gram69_run0 : Option (Grid 12) := box5620_7_gram69_run0Rows.map Grid.ofRows
private theorem box5620_7_gram69_run0_eq : (box5620_7_gram67_right.bind (run row5620Orientation.signs 2 0x82918194)) = box5620_7_gram69_run0 := by decide +kernel

private theorem box5620_7_gram69_run : box5620_7_gram67_right.bind (run row5620Orientation.signs 2 0x82918194) = box5620_7_gram69_run0 :=
  box5620_7_gram69_run0_eq

private def box5620_7_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram69_run0 0 0 3 9 (-147702552865197) false).map Grid.toRows)
private def box5620_7_gram69_left : Option (Grid 12) := box5620_7_gram69_leftRows.map Grid.ofRows
private theorem box5620_7_gram69_left_eq : splitChild? row5620Orientation.signs box5620_7_gram69_run0 0 0 3 9 (-147702552865197) false = box5620_7_gram69_left := by decide +kernel

private def box5620_7_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram69_run0 0 0 3 9 (-147702552865197) true).map Grid.toRows)
private def box5620_7_gram69_right : Option (Grid 12) := box5620_7_gram69_rightRows.map Grid.ofRows
private theorem box5620_7_gram69_right_eq : splitChild? row5620Orientation.signs box5620_7_gram69_run0 0 0 3 9 (-147702552865197) true = box5620_7_gram69_right := by decide +kernel

private def box5620_7_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram69_left.bind (run row5620Orientation.signs 8 0x31203296928621944283829142913261984142902190813083969286806282919841803181303210804380628291803121908396819490639843439140919031))).map Grid.toRows)
private def box5620_7_gram70_run0 : Option (Grid 12) := box5620_7_gram70_run0Rows.map Grid.ofRows
private theorem box5620_7_gram70_run0_eq : (box5620_7_gram69_left.bind (run row5620Orientation.signs 8 0x31203296928621944283829142913261984142902190813083969286806282919841803181303210804380628291803121908396819490639843439140919031)) = box5620_7_gram70_run0 := by decide +kernel

private def box5620_7_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram70_run0.bind (run row5620Orientation.signs 8 0x312032969286219442838291429132619841429021908130839692868062829198418031813032108043806282918031))).map Grid.toRows)
private def box5620_7_gram70_run8 : Option (Grid 12) := box5620_7_gram70_run8Rows.map Grid.ofRows
private theorem box5620_7_gram70_run8_eq : (box5620_7_gram70_run0.bind (run row5620Orientation.signs 8 0x312032969286219442838291429132619841429021908130839692868062829198418031813032108043806282918031)) = box5620_7_gram70_run8 := by decide +kernel

private def box5620_7_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram70_run8.bind (run row5620Orientation.signs 8 0x3120329692862194428382914291326198414290219081308396928680628291))).map Grid.toRows)
private def box5620_7_gram70_run16 : Option (Grid 12) := box5620_7_gram70_run16Rows.map Grid.ofRows
private theorem box5620_7_gram70_run16_eq : (box5620_7_gram70_run8.bind (run row5620Orientation.signs 8 0x3120329692862194428382914291326198414290219081308396928680628291)) = box5620_7_gram70_run16 := by decide +kernel

private def box5620_7_gram70_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram70_run16.bind (run row5620Orientation.signs 8 0x31203296928621944283829142913261))).map Grid.toRows)
private def box5620_7_gram70_run24 : Option (Grid 12) := box5620_7_gram70_run24Rows.map Grid.ofRows
private theorem box5620_7_gram70_run24_eq : (box5620_7_gram70_run16.bind (run row5620Orientation.signs 8 0x31203296928621944283829142913261)) = box5620_7_gram70_run24 := by decide +kernel

private theorem box5620_7_gram70_run : box5620_7_gram69_left.bind (run row5620Orientation.signs 32 0x31203296928621944283829142913261984142902190813083969286806282919841803181303210804380628291803121908396819490639843439140919031) = box5620_7_gram70_run24 :=
  run_from_eq row5620Orientation.signs 8 24 0x31203296928621944283829142913261984142902190813083969286806282919841803181303210804380628291803121908396819490639843439140919031 box5620_7_gram70_run0_eq (run_from_eq row5620Orientation.signs 8 16 0x312032969286219442838291429132619841429021908130839692868062829198418031813032108043806282918031 box5620_7_gram70_run8_eq (run_from_eq row5620Orientation.signs 8 8 0x3120329692862194428382914291326198414290219081308396928680628291 box5620_7_gram70_run16_eq (box5620_7_gram70_run24_eq)))

def box5620_7_gram70 : Tree 12 := .close 32 0x31203296928621944283829142913261984142902190813083969286806282919841803181303210804380628291803121908396819490639843439140919031
private theorem box5620_7_gram70_checked : box5620_7_gram70.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram69_left = true :=
  Tree.checkToFrom_close_eq box5620_7_gram70_run (by decide +kernel)

private def box5620_7_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram69_right.bind (run row5620Orientation.signs 8 0x92819841813021308396329692868194806282919841803198218130213032103296928681948062983282919841803121303210839632969286819481629832829198412130321081948162983282912130329681949832))).map Grid.toRows)
private def box5620_7_gram71_run0 : Option (Grid 12) := box5620_7_gram71_run0Rows.map Grid.ofRows
private theorem box5620_7_gram71_run0_eq : (box5620_7_gram69_right.bind (run row5620Orientation.signs 8 0x92819841813021308396329692868194806282919841803198218130213032103296928681948062983282919841803121303210839632969286819481629832829198412130321081948162983282912130329681949832)) = box5620_7_gram71_run0 := by decide +kernel

private def box5620_7_gram71_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram71_run0.bind (run row5620Orientation.signs 8 0x928198418130213083963296928681948062829198418031982181302130321032969286819480629832829198418031213032108396329692868194816298328291984121303210))).map Grid.toRows)
private def box5620_7_gram71_run8 : Option (Grid 12) := box5620_7_gram71_run8Rows.map Grid.ofRows
private theorem box5620_7_gram71_run8_eq : (box5620_7_gram71_run0.bind (run row5620Orientation.signs 8 0x928198418130213083963296928681948062829198418031982181302130321032969286819480629832829198418031213032108396329692868194816298328291984121303210)) = box5620_7_gram71_run8 := by decide +kernel

private def box5620_7_gram71_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram71_run8.bind (run row5620Orientation.signs 8 0x9281984181302130839632969286819480628291984180319821813021303210329692868194806298328291984180312130321083963296))).map Grid.toRows)
private def box5620_7_gram71_run16 : Option (Grid 12) := box5620_7_gram71_run16Rows.map Grid.ofRows
private theorem box5620_7_gram71_run16_eq : (box5620_7_gram71_run8.bind (run row5620Orientation.signs 8 0x9281984181302130839632969286819480628291984180319821813021303210329692868194806298328291984180312130321083963296)) = box5620_7_gram71_run16 := by decide +kernel

private def box5620_7_gram71_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram71_run16.bind (run row5620Orientation.signs 8 0x92819841813021308396329692868194806282919841803198218130213032103296928681948062))).map Grid.toRows)
private def box5620_7_gram71_run24 : Option (Grid 12) := box5620_7_gram71_run24Rows.map Grid.ofRows
private theorem box5620_7_gram71_run24_eq : (box5620_7_gram71_run16.bind (run row5620Orientation.signs 8 0x92819841813021308396329692868194806282919841803198218130213032103296928681948062)) = box5620_7_gram71_run24 := by decide +kernel

private def box5620_7_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram71_run24.bind (run row5620Orientation.signs 8 0x928198418130213083963296928681948062829198418031))).map Grid.toRows)
private def box5620_7_gram71_run32 : Option (Grid 12) := box5620_7_gram71_run32Rows.map Grid.ofRows
private theorem box5620_7_gram71_run32_eq : (box5620_7_gram71_run24.bind (run row5620Orientation.signs 8 0x928198418130213083963296928681948062829198418031)) = box5620_7_gram71_run32 := by decide +kernel

private def box5620_7_gram71_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram71_run32.bind (run row5620Orientation.signs 4 0x9281984181302130))).map Grid.toRows)
private def box5620_7_gram71_run40 : Option (Grid 12) := box5620_7_gram71_run40Rows.map Grid.ofRows
private theorem box5620_7_gram71_run40_eq : (box5620_7_gram71_run32.bind (run row5620Orientation.signs 4 0x9281984181302130)) = box5620_7_gram71_run40 := by decide +kernel

private theorem box5620_7_gram71_run : box5620_7_gram69_right.bind (run row5620Orientation.signs 44 0x92819841813021308396329692868194806282919841803198218130213032103296928681948062983282919841803121303210839632969286819481629832829198412130321081948162983282912130329681949832) = box5620_7_gram71_run40 :=
  run_from_eq row5620Orientation.signs 8 36 0x92819841813021308396329692868194806282919841803198218130213032103296928681948062983282919841803121303210839632969286819481629832829198412130321081948162983282912130329681949832 box5620_7_gram71_run0_eq (run_from_eq row5620Orientation.signs 8 28 0x928198418130213083963296928681948062829198418031982181302130321032969286819480629832829198418031213032108396329692868194816298328291984121303210 box5620_7_gram71_run8_eq (run_from_eq row5620Orientation.signs 8 20 0x9281984181302130839632969286819480628291984180319821813021303210329692868194806298328291984180312130321083963296 box5620_7_gram71_run16_eq (run_from_eq row5620Orientation.signs 8 12 0x92819841813021308396329692868194806282919841803198218130213032103296928681948062 box5620_7_gram71_run24_eq (run_from_eq row5620Orientation.signs 8 4 0x928198418130213083963296928681948062829198418031 box5620_7_gram71_run32_eq (box5620_7_gram71_run40_eq)))))

def box5620_7_gram71 : Tree 12 := .close 44 0x92819841813021308396329692868194806282919841803198218130213032103296928681948062983282919841803121303210839632969286819481629832829198412130321081948162983282912130329681949832
private theorem box5620_7_gram71_checked : box5620_7_gram71.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram69_right = true :=
  Tree.checkToFrom_close_eq box5620_7_gram71_run (by decide +kernel)

def box5620_7_gram69 : Tree 12 := .split 2 0x82918194 3 9 (-147702552865197) box5620_7_gram70 box5620_7_gram71
private theorem box5620_7_gram69_checked : box5620_7_gram69.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram67_right = true :=
  Tree.checkToFrom_split_eq box5620_7_gram69_run box5620_7_gram69_left_eq box5620_7_gram69_right_eq box5620_7_gram70_checked box5620_7_gram71_checked

def box5620_7_gram67 : Tree 12 := .split 2 0xa173a397 1 9 (42544628525603) box5620_7_gram68 box5620_7_gram69
private theorem box5620_7_gram67_checked : box5620_7_gram67.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram66_left = true :=
  Tree.checkToFrom_split_eq box5620_7_gram67_run box5620_7_gram67_left_eq box5620_7_gram67_right_eq box5620_7_gram68_checked box5620_7_gram69_checked

private def box5620_7_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram66_right.bind (run row5620Orientation.signs 8 0xa29595a2a297a29595a2a291a17350627290a397609776939073))).map Grid.toRows)
private def box5620_7_gram72_run0 : Option (Grid 12) := box5620_7_gram72_run0Rows.map Grid.ofRows
private theorem box5620_7_gram72_run0_eq : (box5620_7_gram66_right.bind (run row5620Orientation.signs 8 0xa29595a2a297a29595a2a291a17350627290a397609776939073)) = box5620_7_gram72_run0 := by decide +kernel

private def box5620_7_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram72_run0.bind (run row5620Orientation.signs 5 0xa29595a2a297a29595a2))).map Grid.toRows)
private def box5620_7_gram72_run8 : Option (Grid 12) := box5620_7_gram72_run8Rows.map Grid.ofRows
private theorem box5620_7_gram72_run8_eq : (box5620_7_gram72_run0.bind (run row5620Orientation.signs 5 0xa29595a2a297a29595a2)) = box5620_7_gram72_run8 := by decide +kernel

private theorem box5620_7_gram72_run : box5620_7_gram66_right.bind (run row5620Orientation.signs 13 0xa29595a2a297a29595a2a291a17350627290a397609776939073) = box5620_7_gram72_run8 :=
  run_from_eq row5620Orientation.signs 8 5 0xa29595a2a297a29595a2a291a17350627290a397609776939073 box5620_7_gram72_run0_eq (box5620_7_gram72_run8_eq)

private def box5620_7_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram72_run8 0 0 1 9 (42544628525603) false).map Grid.toRows)
private def box5620_7_gram72_left : Option (Grid 12) := box5620_7_gram72_leftRows.map Grid.ofRows
private theorem box5620_7_gram72_left_eq : splitChild? row5620Orientation.signs box5620_7_gram72_run8 0 0 1 9 (42544628525603) false = box5620_7_gram72_left := by decide +kernel

private def box5620_7_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram72_run8 0 0 1 9 (42544628525603) true).map Grid.toRows)
private def box5620_7_gram72_right : Option (Grid 12) := box5620_7_gram72_rightRows.map Grid.ofRows
private theorem box5620_7_gram72_right_eq : splitChild? row5620Orientation.signs box5620_7_gram72_run8 0 0 1 9 (42544628525603) true = box5620_7_gram72_right := by decide +kernel

private def box5620_7_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram72_left.bind (run row5620Orientation.signs 8 0x31203297219772a5a29595a2a291926175902190a1976197719695a2a29192612190))).map Grid.toRows)
private def box5620_7_gram73_run0 : Option (Grid 12) := box5620_7_gram73_run0Rows.map Grid.ofRows
private theorem box5620_7_gram73_run0_eq : (box5620_7_gram72_left.bind (run row5620Orientation.signs 8 0x31203297219772a5a29595a2a291926175902190a1976197719695a2a29192612190)) = box5620_7_gram73_run0 := by decide +kernel

private def box5620_7_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram73_run0.bind (run row5620Orientation.signs 8 0x31203297219772a5a29595a2a29192617590))).map Grid.toRows)
private def box5620_7_gram73_run8 : Option (Grid 12) := box5620_7_gram73_run8Rows.map Grid.ofRows
private theorem box5620_7_gram73_run8_eq : (box5620_7_gram73_run0.bind (run row5620Orientation.signs 8 0x31203297219772a5a29595a2a29192617590)) = box5620_7_gram73_run8 := by decide +kernel

private def box5620_7_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram73_run8.bind (run row5620Orientation.signs 1 0x3120))).map Grid.toRows)
private def box5620_7_gram73_run16 : Option (Grid 12) := box5620_7_gram73_run16Rows.map Grid.ofRows
private theorem box5620_7_gram73_run16_eq : (box5620_7_gram73_run8.bind (run row5620Orientation.signs 1 0x3120)) = box5620_7_gram73_run16 := by decide +kernel

private theorem box5620_7_gram73_run : box5620_7_gram72_left.bind (run row5620Orientation.signs 17 0x31203297219772a5a29595a2a291926175902190a1976197719695a2a29192612190) = box5620_7_gram73_run16 :=
  run_from_eq row5620Orientation.signs 8 9 0x31203297219772a5a29595a2a291926175902190a1976197719695a2a29192612190 box5620_7_gram73_run0_eq (run_from_eq row5620Orientation.signs 8 1 0x31203297219772a5a29595a2a29192617590 box5620_7_gram73_run8_eq (box5620_7_gram73_run16_eq))

def box5620_7_gram73 : Tree 12 := .close 17 0x31203297219772a5a29595a2a291926175902190a1976197719695a2a29192612190
private theorem box5620_7_gram73_checked : box5620_7_gram73.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram72_left = true :=
  Tree.checkToFrom_close_eq box5620_7_gram73_run (by decide +kernel)

private def box5620_7_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram72_right.bind (run row5620Orientation.signs 3 0x829181944391))).map Grid.toRows)
private def box5620_7_gram74_run0 : Option (Grid 12) := box5620_7_gram74_run0Rows.map Grid.ofRows
private theorem box5620_7_gram74_run0_eq : (box5620_7_gram72_right.bind (run row5620Orientation.signs 3 0x829181944391)) = box5620_7_gram74_run0 := by decide +kernel

private theorem box5620_7_gram74_run : box5620_7_gram72_right.bind (run row5620Orientation.signs 3 0x829181944391) = box5620_7_gram74_run0 :=
  box5620_7_gram74_run0_eq

private def box5620_7_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram74_run0 0 0 3 9 (-147702552865197) false).map Grid.toRows)
private def box5620_7_gram74_left : Option (Grid 12) := box5620_7_gram74_leftRows.map Grid.ofRows
private theorem box5620_7_gram74_left_eq : splitChild? row5620Orientation.signs box5620_7_gram74_run0 0 0 3 9 (-147702552865197) false = box5620_7_gram74_left := by decide +kernel

private def box5620_7_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram74_run0 0 0 3 9 (-147702552865197) true).map Grid.toRows)
private def box5620_7_gram74_right : Option (Grid 12) := box5620_7_gram74_rightRows.map Grid.ofRows
private theorem box5620_7_gram74_right_eq : splitChild? row5620Orientation.signs box5620_7_gram74_run0 0 0 3 9 (-147702552865197) true = box5620_7_gram74_right := by decide +kernel

private def box5620_7_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram74_left.bind (run row5620Orientation.signs 8 0x1083814343828062829142913261984198214321813021303210839632969286819421944283806282914291984142308130421032108043806282914091326180312190839681949073906398434391))).map Grid.toRows)
private def box5620_7_gram75_run0 : Option (Grid 12) := box5620_7_gram75_run0Rows.map Grid.ofRows
private theorem box5620_7_gram75_run0_eq : (box5620_7_gram74_left.bind (run row5620Orientation.signs 8 0x1083814343828062829142913261984198214321813021303210839632969286819421944283806282914291984142308130421032108043806282914091326180312190839681949073906398434391)) = box5620_7_gram75_run0 := by decide +kernel

private def box5620_7_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram75_run0.bind (run row5620Orientation.signs 8 0x10838143438280628291429132619841982143218130213032108396329692868194219442838062829142919841423081304210321080438062829140913261))).map Grid.toRows)
private def box5620_7_gram75_run8 : Option (Grid 12) := box5620_7_gram75_run8Rows.map Grid.ofRows
private theorem box5620_7_gram75_run8_eq : (box5620_7_gram75_run0.bind (run row5620Orientation.signs 8 0x10838143438280628291429132619841982143218130213032108396329692868194219442838062829142919841423081304210321080438062829140913261)) = box5620_7_gram75_run8 := by decide +kernel

private def box5620_7_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram75_run8.bind (run row5620Orientation.signs 8 0x108381434382806282914291326198419821432181302130321083963296928681942194428380628291429198414230))).map Grid.toRows)
private def box5620_7_gram75_run16 : Option (Grid 12) := box5620_7_gram75_run16Rows.map Grid.ofRows
private theorem box5620_7_gram75_run16_eq : (box5620_7_gram75_run8.bind (run row5620Orientation.signs 8 0x108381434382806282914291326198419821432181302130321083963296928681942194428380628291429198414230)) = box5620_7_gram75_run16 := by decide +kernel

private def box5620_7_gram75_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram75_run16.bind (run row5620Orientation.signs 8 0x1083814343828062829142913261984198214321813021303210839632969286))).map Grid.toRows)
private def box5620_7_gram75_run24 : Option (Grid 12) := box5620_7_gram75_run24Rows.map Grid.ofRows
private theorem box5620_7_gram75_run24_eq : (box5620_7_gram75_run16.bind (run row5620Orientation.signs 8 0x1083814343828062829142913261984198214321813021303210839632969286)) = box5620_7_gram75_run24 := by decide +kernel

private def box5620_7_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram75_run24.bind (run row5620Orientation.signs 8 0x10838143438280628291429132619841))).map Grid.toRows)
private def box5620_7_gram75_run32 : Option (Grid 12) := box5620_7_gram75_run32Rows.map Grid.ofRows
private theorem box5620_7_gram75_run32_eq : (box5620_7_gram75_run24.bind (run row5620Orientation.signs 8 0x10838143438280628291429132619841)) = box5620_7_gram75_run32 := by decide +kernel

private theorem box5620_7_gram75_run : box5620_7_gram74_left.bind (run row5620Orientation.signs 40 0x1083814343828062829142913261984198214321813021303210839632969286819421944283806282914291984142308130421032108043806282914091326180312190839681949073906398434391) = box5620_7_gram75_run32 :=
  run_from_eq row5620Orientation.signs 8 32 0x1083814343828062829142913261984198214321813021303210839632969286819421944283806282914291984142308130421032108043806282914091326180312190839681949073906398434391 box5620_7_gram75_run0_eq (run_from_eq row5620Orientation.signs 8 24 0x10838143438280628291429132619841982143218130213032108396329692868194219442838062829142919841423081304210321080438062829140913261 box5620_7_gram75_run8_eq (run_from_eq row5620Orientation.signs 8 16 0x108381434382806282914291326198419821432181302130321083963296928681942194428380628291429198414230 box5620_7_gram75_run16_eq (run_from_eq row5620Orientation.signs 8 8 0x1083814343828062829142913261984198214321813021303210839632969286 box5620_7_gram75_run24_eq (box5620_7_gram75_run32_eq))))

def box5620_7_gram75 : Tree 12 := .close 40 0x1083814343828062829142913261984198214321813021303210839632969286819421944283806282914291984142308130421032108043806282914091326180312190839681949073906398434391
private theorem box5620_7_gram75_checked : box5620_7_gram75.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram74_left = true :=
  Tree.checkToFrom_close_eq box5620_7_gram75_run (by decide +kernel)

private def box5620_7_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram74_right.bind (run row5620Orientation.signs 8 0x218442838143438281624291432121303210839632969286829442839832829142914381984142302130839632969286819440838162806298328291984180314290321083968194816298328291409121903296819490639832))).map Grid.toRows)
private def box5620_7_gram76_run0 : Option (Grid 12) := box5620_7_gram76_run0Rows.map Grid.ofRows
private theorem box5620_7_gram76_run0_eq : (box5620_7_gram74_right.bind (run row5620Orientation.signs 8 0x218442838143438281624291432121303210839632969286829442839832829142914381984142302130839632969286819440838162806298328291984180314290321083968194816298328291409121903296819490639832)) = box5620_7_gram76_run0 := by decide +kernel

private def box5620_7_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram76_run0.bind (run row5620Orientation.signs 8 0x2184428381434382816242914321213032108396329692868294428398328291429143819841423021308396329692868194408381628062983282919841803142903210839681948162))).map Grid.toRows)
private def box5620_7_gram76_run8 : Option (Grid 12) := box5620_7_gram76_run8Rows.map Grid.ofRows
private theorem box5620_7_gram76_run8_eq : (box5620_7_gram76_run0.bind (run row5620Orientation.signs 8 0x2184428381434382816242914321213032108396329692868294428398328291429143819841423021308396329692868194408381628062983282919841803142903210839681948162)) = box5620_7_gram76_run8 := by decide +kernel

private def box5620_7_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram76_run8.bind (run row5620Orientation.signs 8 0x21844283814343828162429143212130321083963296928682944283983282914291438198414230213083963296928681944083816280629832))).map Grid.toRows)
private def box5620_7_gram76_run16 : Option (Grid 12) := box5620_7_gram76_run16Rows.map Grid.ofRows
private theorem box5620_7_gram76_run16_eq : (box5620_7_gram76_run8.bind (run row5620Orientation.signs 8 0x21844283814343828162429143212130321083963296928682944283983282914291438198414230213083963296928681944083816280629832)) = box5620_7_gram76_run16 := by decide +kernel

private def box5620_7_gram76_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram76_run16.bind (run row5620Orientation.signs 8 0x218442838143438281624291432121303210839632969286829442839832829142914381984142302130))).map Grid.toRows)
private def box5620_7_gram76_run24 : Option (Grid 12) := box5620_7_gram76_run24Rows.map Grid.ofRows
private theorem box5620_7_gram76_run24_eq : (box5620_7_gram76_run16.bind (run row5620Orientation.signs 8 0x218442838143438281624291432121303210839632969286829442839832829142914381984142302130)) = box5620_7_gram76_run24 := by decide +kernel

private def box5620_7_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram76_run24.bind (run row5620Orientation.signs 8 0x2184428381434382816242914321213032108396329692868294))).map Grid.toRows)
private def box5620_7_gram76_run32 : Option (Grid 12) := box5620_7_gram76_run32Rows.map Grid.ofRows
private theorem box5620_7_gram76_run32_eq : (box5620_7_gram76_run24.bind (run row5620Orientation.signs 8 0x2184428381434382816242914321213032108396329692868294)) = box5620_7_gram76_run32 := by decide +kernel

private def box5620_7_gram76_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram76_run32.bind (run row5620Orientation.signs 5 0x21844283814343828162))).map Grid.toRows)
private def box5620_7_gram76_run40 : Option (Grid 12) := box5620_7_gram76_run40Rows.map Grid.ofRows
private theorem box5620_7_gram76_run40_eq : (box5620_7_gram76_run32.bind (run row5620Orientation.signs 5 0x21844283814343828162)) = box5620_7_gram76_run40 := by decide +kernel

private theorem box5620_7_gram76_run : box5620_7_gram74_right.bind (run row5620Orientation.signs 45 0x218442838143438281624291432121303210839632969286829442839832829142914381984142302130839632969286819440838162806298328291984180314290321083968194816298328291409121903296819490639832) = box5620_7_gram76_run40 :=
  run_from_eq row5620Orientation.signs 8 37 0x218442838143438281624291432121303210839632969286829442839832829142914381984142302130839632969286819440838162806298328291984180314290321083968194816298328291409121903296819490639832 box5620_7_gram76_run0_eq (run_from_eq row5620Orientation.signs 8 29 0x2184428381434382816242914321213032108396329692868294428398328291429143819841423021308396329692868194408381628062983282919841803142903210839681948162 box5620_7_gram76_run8_eq (run_from_eq row5620Orientation.signs 8 21 0x21844283814343828162429143212130321083963296928682944283983282914291438198414230213083963296928681944083816280629832 box5620_7_gram76_run16_eq (run_from_eq row5620Orientation.signs 8 13 0x218442838143438281624291432121303210839632969286829442839832829142914381984142302130 box5620_7_gram76_run24_eq (run_from_eq row5620Orientation.signs 8 5 0x2184428381434382816242914321213032108396329692868294 box5620_7_gram76_run32_eq (box5620_7_gram76_run40_eq)))))

def box5620_7_gram76 : Tree 12 := .close 45 0x218442838143438281624291432121303210839632969286829442839832829142914381984142302130839632969286819440838162806298328291984180314290321083968194816298328291409121903296819490639832
private theorem box5620_7_gram76_checked : box5620_7_gram76.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram74_right = true :=
  Tree.checkToFrom_close_eq box5620_7_gram76_run (by decide +kernel)

def box5620_7_gram74 : Tree 12 := .split 3 0x829181944391 3 9 (-147702552865197) box5620_7_gram75 box5620_7_gram76
private theorem box5620_7_gram74_checked : box5620_7_gram74.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram72_right = true :=
  Tree.checkToFrom_split_eq box5620_7_gram74_run box5620_7_gram74_left_eq box5620_7_gram74_right_eq box5620_7_gram75_checked box5620_7_gram76_checked

def box5620_7_gram72 : Tree 12 := .split 13 0xa29595a2a297a29595a2a291a17350627290a397609776939073 1 9 (42544628525603) box5620_7_gram73 box5620_7_gram74
private theorem box5620_7_gram72_checked : box5620_7_gram72.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram66_right = true :=
  Tree.checkToFrom_split_eq box5620_7_gram72_run box5620_7_gram72_left_eq box5620_7_gram72_right_eq box5620_7_gram73_checked box5620_7_gram74_checked

def box5620_7_gram66 : Tree 12 := .split 3 0x719676939063 7 9 (-90745389818229) box5620_7_gram67 box5620_7_gram72
private theorem box5620_7_gram66_checked : box5620_7_gram66.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram60_right = true :=
  Tree.checkToFrom_split_eq box5620_7_gram66_run box5620_7_gram66_left_eq box5620_7_gram66_right_eq box5620_7_gram67_checked box5620_7_gram72_checked

def box5620_7_gram60 : Tree 12 := .split 0 0x0 3 9 (-167382825374790) box5620_7_gram61 box5620_7_gram66
private theorem box5620_7_gram60_checked : box5620_7_gram60.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram59_left = true :=
  Tree.checkToFrom_split_eq box5620_7_gram60_run box5620_7_gram60_left_eq box5620_7_gram60_right_eq box5620_7_gram61_checked box5620_7_gram66_checked

private def box5620_7_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram59_right.bind (run row5620Orientation.signs 8 0x9362928132619841982193218130213032108396928621868194806282919841803198218130806282918031839681949321))).map Grid.toRows)
private def box5620_7_gram77_run0 : Option (Grid 12) := box5620_7_gram77_run0Rows.map Grid.ofRows
private theorem box5620_7_gram77_run0_eq : (box5620_7_gram59_right.bind (run row5620Orientation.signs 8 0x9362928132619841982193218130213032108396928621868194806282919841803198218130806282918031839681949321)) = box5620_7_gram77_run0 := by decide +kernel

private def box5620_7_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram77_run0.bind (run row5620Orientation.signs 8 0x93629281326198419821932181302130321083969286218681948062829198418031))).map Grid.toRows)
private def box5620_7_gram77_run8 : Option (Grid 12) := box5620_7_gram77_run8Rows.map Grid.ofRows
private theorem box5620_7_gram77_run8_eq : (box5620_7_gram77_run0.bind (run row5620Orientation.signs 8 0x93629281326198419821932181302130321083969286218681948062829198418031)) = box5620_7_gram77_run8 := by decide +kernel

private def box5620_7_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram77_run8.bind (run row5620Orientation.signs 8 0x936292813261984198219321813021303210))).map Grid.toRows)
private def box5620_7_gram77_run16 : Option (Grid 12) := box5620_7_gram77_run16Rows.map Grid.ofRows
private theorem box5620_7_gram77_run16_eq : (box5620_7_gram77_run8.bind (run row5620Orientation.signs 8 0x936292813261984198219321813021303210)) = box5620_7_gram77_run16 := by decide +kernel

private def box5620_7_gram77_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram77_run16.bind (run row5620Orientation.signs 1 0x9362))).map Grid.toRows)
private def box5620_7_gram77_run24 : Option (Grid 12) := box5620_7_gram77_run24Rows.map Grid.ofRows
private theorem box5620_7_gram77_run24_eq : (box5620_7_gram77_run16.bind (run row5620Orientation.signs 1 0x9362)) = box5620_7_gram77_run24 := by decide +kernel

private theorem box5620_7_gram77_run : box5620_7_gram59_right.bind (run row5620Orientation.signs 25 0x9362928132619841982193218130213032108396928621868194806282919841803198218130806282918031839681949321) = box5620_7_gram77_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0x9362928132619841982193218130213032108396928621868194806282919841803198218130806282918031839681949321 box5620_7_gram77_run0_eq (run_from_eq row5620Orientation.signs 8 9 0x93629281326198419821932181302130321083969286218681948062829198418031 box5620_7_gram77_run8_eq (run_from_eq row5620Orientation.signs 8 1 0x936292813261984198219321813021303210 box5620_7_gram77_run16_eq (box5620_7_gram77_run24_eq)))

def box5620_7_gram77 : Tree 12 := .close 25 0x9362928132619841982193218130213032108396928621868194806282919841803198218130806282918031839681949321
private theorem box5620_7_gram77_checked : box5620_7_gram77.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram59_right = true :=
  Tree.checkToFrom_close_eq box5620_7_gram77_run (by decide +kernel)

def box5620_7_gram59 : Tree 12 := .split 0 0x0 1 9 (63942655578427) box5620_7_gram60 box5620_7_gram77
private theorem box5620_7_gram59_checked : box5620_7_gram59.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram58_left = true :=
  Tree.checkToFrom_split_eq box5620_7_gram59_run box5620_7_gram59_left_eq box5620_7_gram59_right_eq box5620_7_gram60_checked box5620_7_gram77_checked

private def box5620_7_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram58_right.bind (run row5620Orientation.signs 8 0x9376907676939063a397937676939073))).map Grid.toRows)
private def box5620_7_gram78_run0 : Option (Grid 12) := box5620_7_gram78_run0Rows.map Grid.ofRows
private theorem box5620_7_gram78_run0_eq : (box5620_7_gram58_right.bind (run row5620Orientation.signs 8 0x9376907676939063a397937676939073)) = box5620_7_gram78_run0 := by decide +kernel

private theorem box5620_7_gram78_run : box5620_7_gram58_right.bind (run row5620Orientation.signs 8 0x9376907676939063a397937676939073) = box5620_7_gram78_run0 :=
  box5620_7_gram78_run0_eq

private def box5620_7_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram78_run0 0 0 1 9 (63942655578427) false).map Grid.toRows)
private def box5620_7_gram78_left : Option (Grid 12) := box5620_7_gram78_leftRows.map Grid.ofRows
private theorem box5620_7_gram78_left_eq : splitChild? row5620Orientation.signs box5620_7_gram78_run0 0 0 1 9 (63942655578427) false = box5620_7_gram78_left := by decide +kernel

private def box5620_7_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram78_run0 0 0 1 9 (63942655578427) true).map Grid.toRows)
private def box5620_7_gram78_right : Option (Grid 12) := box5620_7_gram78_rightRows.map Grid.ofRows
private theorem box5620_7_gram78_right_eq : splitChild? row5620Orientation.signs box5620_7_gram78_run0 0 0 1 9 (63942655578427) true = box5620_7_gram78_right := by decide +kernel

private def box5620_7_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram78_left.bind (run row5620Orientation.signs 3 0xa091a1737192))).map Grid.toRows)
private def box5620_7_gram79_run0 : Option (Grid 12) := box5620_7_gram79_run0Rows.map Grid.ofRows
private theorem box5620_7_gram79_run0_eq : (box5620_7_gram78_left.bind (run row5620Orientation.signs 3 0xa091a1737192)) = box5620_7_gram79_run0 := by decide +kernel

private theorem box5620_7_gram79_run : box5620_7_gram78_left.bind (run row5620Orientation.signs 3 0xa091a1737192) = box5620_7_gram79_run0 :=
  box5620_7_gram79_run0_eq

private def box5620_7_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram79_run0 0 0 3 9 (-159630316025092) false).map Grid.toRows)
private def box5620_7_gram79_left : Option (Grid 12) := box5620_7_gram79_leftRows.map Grid.ofRows
private theorem box5620_7_gram79_left_eq : splitChild? row5620Orientation.signs box5620_7_gram79_run0 0 0 3 9 (-159630316025092) false = box5620_7_gram79_left := by decide +kernel

private def box5620_7_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram79_run0 0 0 3 9 (-159630316025092) true).map Grid.toRows)
private def box5620_7_gram79_right : Option (Grid 12) := box5620_7_gram79_rightRows.map Grid.ofRows
private theorem box5620_7_gram79_right_eq : splitChild? row5620Orientation.signs box5620_7_gram79_run0 0 0 3 9 (-159630316025092) true = box5620_7_gram79_right := by decide +kernel

private def box5620_7_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram79_left.bind (run row5620Orientation.signs 8 0x9052926195a091306130a09750977096907650a295a07690a290a0976097709690767693609390739763))).map Grid.toRows)
private def box5620_7_gram80_run0 : Option (Grid 12) := box5620_7_gram80_run0Rows.map Grid.ofRows
private theorem box5620_7_gram80_run0_eq : (box5620_7_gram79_left.bind (run row5620Orientation.signs 8 0x9052926195a091306130a09750977096907650a295a07690a290a0976097709690767693609390739763)) = box5620_7_gram80_run0 := by decide +kernel

private def box5620_7_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram80_run0.bind (run row5620Orientation.signs 8 0x9052926195a091306130a09750977096907650a295a07690a290))).map Grid.toRows)
private def box5620_7_gram80_run8 : Option (Grid 12) := box5620_7_gram80_run8Rows.map Grid.ofRows
private theorem box5620_7_gram80_run8_eq : (box5620_7_gram80_run0.bind (run row5620Orientation.signs 8 0x9052926195a091306130a09750977096907650a295a07690a290)) = box5620_7_gram80_run8 := by decide +kernel

private def box5620_7_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram80_run8.bind (run row5620Orientation.signs 5 0x9052926195a091306130))).map Grid.toRows)
private def box5620_7_gram80_run16 : Option (Grid 12) := box5620_7_gram80_run16Rows.map Grid.ofRows
private theorem box5620_7_gram80_run16_eq : (box5620_7_gram80_run8.bind (run row5620Orientation.signs 5 0x9052926195a091306130)) = box5620_7_gram80_run16 := by decide +kernel

private theorem box5620_7_gram80_run : box5620_7_gram79_left.bind (run row5620Orientation.signs 21 0x9052926195a091306130a09750977096907650a295a07690a290a0976097709690767693609390739763) = box5620_7_gram80_run16 :=
  run_from_eq row5620Orientation.signs 8 13 0x9052926195a091306130a09750977096907650a295a07690a290a0976097709690767693609390739763 box5620_7_gram80_run0_eq (run_from_eq row5620Orientation.signs 8 5 0x9052926195a091306130a09750977096907650a295a07690a290 box5620_7_gram80_run8_eq (box5620_7_gram80_run16_eq))

def box5620_7_gram80 : Tree 12 := .close 21 0x9052926195a091306130a09750977096907650a295a07690a290a0976097709690767693609390739763
private theorem box5620_7_gram80_checked : box5620_7_gram80.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram79_left = true :=
  Tree.checkToFrom_close_eq box5620_7_gram80_run (by decide +kernel)

private def box5620_7_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram79_right.bind (run row5620Orientation.signs 8 0x4031983243913210917676912190769382939063))).map Grid.toRows)
private def box5620_7_gram81_run0 : Option (Grid 12) := box5620_7_gram81_run0Rows.map Grid.ofRows
private theorem box5620_7_gram81_run0_eq : (box5620_7_gram79_right.bind (run row5620Orientation.signs 8 0x4031983243913210917676912190769382939063)) = box5620_7_gram81_run0 := by decide +kernel

private def box5620_7_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram81_run0.bind (run row5620Orientation.signs 2 0x40319832))).map Grid.toRows)
private def box5620_7_gram81_run8 : Option (Grid 12) := box5620_7_gram81_run8Rows.map Grid.ofRows
private theorem box5620_7_gram81_run8_eq : (box5620_7_gram81_run0.bind (run row5620Orientation.signs 2 0x40319832)) = box5620_7_gram81_run8 := by decide +kernel

private theorem box5620_7_gram81_run : box5620_7_gram79_right.bind (run row5620Orientation.signs 10 0x4031983243913210917676912190769382939063) = box5620_7_gram81_run8 :=
  run_from_eq row5620Orientation.signs 8 2 0x4031983243913210917676912190769382939063 box5620_7_gram81_run0_eq (box5620_7_gram81_run8_eq)

private def box5620_7_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram81_run8 0 0 7 9 (-46800050118947) false).map Grid.toRows)
private def box5620_7_gram81_left : Option (Grid 12) := box5620_7_gram81_leftRows.map Grid.ofRows
private theorem box5620_7_gram81_left_eq : splitChild? row5620Orientation.signs box5620_7_gram81_run8 0 0 7 9 (-46800050118947) false = box5620_7_gram81_left := by decide +kernel

private def box5620_7_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram81_run8 0 0 7 9 (-46800050118947) true).map Grid.toRows)
private def box5620_7_gram81_right : Option (Grid 12) := box5620_7_gram81_rightRows.map Grid.ofRows
private theorem box5620_7_gram81_right_eq : splitChild? row5620Orientation.signs box5620_7_gram81_run8 0 0 7 9 (-46800050118947) true = box5620_7_gram81_right := by decide +kernel

private def box5620_7_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram81_left.bind (run row5620Orientation.signs 8 0xb38787b3b973b38781628396827687b3b1738143b387879698323210827687b372902190b387879683969076a17398323261a397619760977196))).map Grid.toRows)
private def box5620_7_gram82_run0 : Option (Grid 12) := box5620_7_gram82_run0Rows.map Grid.ofRows
private theorem box5620_7_gram82_run0_eq : (box5620_7_gram81_left.bind (run row5620Orientation.signs 8 0xb38787b3b973b38781628396827687b3b1738143b387879698323210827687b372902190b387879683969076a17398323261a397619760977196)) = box5620_7_gram82_run0 := by decide +kernel

private def box5620_7_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram82_run0.bind (run row5620Orientation.signs 8 0xb38787b3b973b38781628396827687b3b1738143b387879698323210827687b372902190b38787968396))).map Grid.toRows)
private def box5620_7_gram82_run8 : Option (Grid 12) := box5620_7_gram82_run8Rows.map Grid.ofRows
private theorem box5620_7_gram82_run8_eq : (box5620_7_gram82_run0.bind (run row5620Orientation.signs 8 0xb38787b3b973b38781628396827687b3b1738143b387879698323210827687b372902190b38787968396)) = box5620_7_gram82_run8 := by decide +kernel

private def box5620_7_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram82_run8.bind (run row5620Orientation.signs 8 0xb38787b3b973b38781628396827687b3b1738143b38787969832))).map Grid.toRows)
private def box5620_7_gram82_run16 : Option (Grid 12) := box5620_7_gram82_run16Rows.map Grid.ofRows
private theorem box5620_7_gram82_run16_eq : (box5620_7_gram82_run8.bind (run row5620Orientation.signs 8 0xb38787b3b973b38781628396827687b3b1738143b38787969832)) = box5620_7_gram82_run16 := by decide +kernel

private def box5620_7_gram82_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram82_run16.bind (run row5620Orientation.signs 5 0xb38787b3b973b3878162))).map Grid.toRows)
private def box5620_7_gram82_run24 : Option (Grid 12) := box5620_7_gram82_run24Rows.map Grid.ofRows
private theorem box5620_7_gram82_run24_eq : (box5620_7_gram82_run16.bind (run row5620Orientation.signs 5 0xb38787b3b973b3878162)) = box5620_7_gram82_run24 := by decide +kernel

private theorem box5620_7_gram82_run : box5620_7_gram81_left.bind (run row5620Orientation.signs 29 0xb38787b3b973b38781628396827687b3b1738143b387879698323210827687b372902190b387879683969076a17398323261a397619760977196) = box5620_7_gram82_run24 :=
  run_from_eq row5620Orientation.signs 8 21 0xb38787b3b973b38781628396827687b3b1738143b387879698323210827687b372902190b387879683969076a17398323261a397619760977196 box5620_7_gram82_run0_eq (run_from_eq row5620Orientation.signs 8 13 0xb38787b3b973b38781628396827687b3b1738143b387879698323210827687b372902190b38787968396 box5620_7_gram82_run8_eq (run_from_eq row5620Orientation.signs 8 5 0xb38787b3b973b38781628396827687b3b1738143b38787969832 box5620_7_gram82_run16_eq (box5620_7_gram82_run24_eq)))

private def box5620_7_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram82_run24 0 0 1 9 (45922992511012) false).map Grid.toRows)
private def box5620_7_gram82_left : Option (Grid 12) := box5620_7_gram82_leftRows.map Grid.ofRows
private theorem box5620_7_gram82_left_eq : splitChild? row5620Orientation.signs box5620_7_gram82_run24 0 0 1 9 (45922992511012) false = box5620_7_gram82_left := by decide +kernel

private def box5620_7_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_7_gram82_run24 0 0 1 9 (45922992511012) true).map Grid.toRows)
private def box5620_7_gram82_right : Option (Grid 12) := box5620_7_gram82_rightRows.map Grid.ofRows
private theorem box5620_7_gram82_right_eq : splitChild? row5620Orientation.signs box5620_7_gram82_run24 0 0 1 9 (45922992511012) true = box5620_7_gram82_right := by decide +kernel

private def box5620_7_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram82_left.bind (run row5620Orientation.signs 8 0x72a5a29595a2a29172917590a17691769076607395a2a6917691a29192612190))).map Grid.toRows)
private def box5620_7_gram83_run0 : Option (Grid 12) := box5620_7_gram83_run0Rows.map Grid.ofRows
private theorem box5620_7_gram83_run0_eq : (box5620_7_gram82_left.bind (run row5620Orientation.signs 8 0x72a5a29595a2a29172917590a17691769076607395a2a6917691a29192612190)) = box5620_7_gram83_run0 := by decide +kernel

private def box5620_7_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram83_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a2a29172917590a1769176))).map Grid.toRows)
private def box5620_7_gram83_run8 : Option (Grid 12) := box5620_7_gram83_run8Rows.map Grid.ofRows
private theorem box5620_7_gram83_run8_eq : (box5620_7_gram83_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a2a29172917590a1769176)) = box5620_7_gram83_run8 := by decide +kernel

private theorem box5620_7_gram83_run : box5620_7_gram82_left.bind (run row5620Orientation.signs 16 0x72a5a29595a2a29172917590a17691769076607395a2a6917691a29192612190) = box5620_7_gram83_run8 :=
  run_from_eq row5620Orientation.signs 8 8 0x72a5a29595a2a29172917590a17691769076607395a2a6917691a29192612190 box5620_7_gram83_run0_eq (box5620_7_gram83_run8_eq)

def box5620_7_gram83 : Tree 12 := .close 16 0x72a5a29595a2a29172917590a17691769076607395a2a6917691a29192612190
private theorem box5620_7_gram83_checked : box5620_7_gram83.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram82_left = true :=
  Tree.checkToFrom_close_eq box5620_7_gram83_run (by decide +kernel)

private def box5620_7_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram82_right.bind (run row5620Orientation.signs 8 0x98629842829142919841982121909270813072b883b7879692868294819487b3428380629832b29182914291438198418031219081303210b38787968396329692868194b98487b3b483b183b9738043b19280629832b291829132619841803142902190b387879692868194b984b483439140919841))).map Grid.toRows)
private def box5620_7_gram84_run0 : Option (Grid 12) := box5620_7_gram84_run0Rows.map Grid.ofRows
private theorem box5620_7_gram84_run0_eq : (box5620_7_gram82_right.bind (run row5620Orientation.signs 8 0x98629842829142919841982121909270813072b883b7879692868294819487b3428380629832b29182914291438198418031219081303210b38787968396329692868194b98487b3b483b183b9738043b19280629832b291829132619841803142902190b387879692868194b984b483439140919841)) = box5620_7_gram84_run0 := by decide +kernel

private def box5620_7_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram84_run0.bind (run row5620Orientation.signs 8 0x98629842829142919841982121909270813072b883b7879692868294819487b3428380629832b29182914291438198418031219081303210b38787968396329692868194b98487b3b483b183b9738043b19280629832b291829132619841803142902190b387))).map Grid.toRows)
private def box5620_7_gram84_run8 : Option (Grid 12) := box5620_7_gram84_run8Rows.map Grid.ofRows
private theorem box5620_7_gram84_run8_eq : (box5620_7_gram84_run0.bind (run row5620Orientation.signs 8 0x98629842829142919841982121909270813072b883b7879692868294819487b3428380629832b29182914291438198418031219081303210b38787968396329692868194b98487b3b483b183b9738043b19280629832b291829132619841803142902190b387)) = box5620_7_gram84_run8 := by decide +kernel

private def box5620_7_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram84_run8.bind (run row5620Orientation.signs 8 0x98629842829142919841982121909270813072b883b7879692868294819487b3428380629832b29182914291438198418031219081303210b38787968396329692868194b98487b3b483b183b9738043b19280629832))).map Grid.toRows)
private def box5620_7_gram84_run16 : Option (Grid 12) := box5620_7_gram84_run16Rows.map Grid.ofRows
private theorem box5620_7_gram84_run16_eq : (box5620_7_gram84_run8.bind (run row5620Orientation.signs 8 0x98629842829142919841982121909270813072b883b7879692868294819487b3428380629832b29182914291438198418031219081303210b38787968396329692868194b98487b3b483b183b9738043b19280629832)) = box5620_7_gram84_run16 := by decide +kernel

private def box5620_7_gram84_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram84_run16.bind (run row5620Orientation.signs 8 0x98629842829142919841982121909270813072b883b7879692868294819487b3428380629832b29182914291438198418031219081303210b38787968396329692868194b984))).map Grid.toRows)
private def box5620_7_gram84_run24 : Option (Grid 12) := box5620_7_gram84_run24Rows.map Grid.ofRows
private theorem box5620_7_gram84_run24_eq : (box5620_7_gram84_run16.bind (run row5620Orientation.signs 8 0x98629842829142919841982121909270813072b883b7879692868294819487b3428380629832b29182914291438198418031219081303210b38787968396329692868194b984)) = box5620_7_gram84_run24 := by decide +kernel

private def box5620_7_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram84_run24.bind (run row5620Orientation.signs 8 0x98629842829142919841982121909270813072b883b7879692868294819487b3428380629832b2918291429143819841803121908130))).map Grid.toRows)
private def box5620_7_gram84_run32 : Option (Grid 12) := box5620_7_gram84_run32Rows.map Grid.ofRows
private theorem box5620_7_gram84_run32_eq : (box5620_7_gram84_run24.bind (run row5620Orientation.signs 8 0x98629842829142919841982121909270813072b883b7879692868294819487b3428380629832b2918291429143819841803121908130)) = box5620_7_gram84_run32 := by decide +kernel

private def box5620_7_gram84_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram84_run32.bind (run row5620Orientation.signs 8 0x98629842829142919841982121909270813072b883b7879692868294819487b3428380629832))).map Grid.toRows)
private def box5620_7_gram84_run40 : Option (Grid 12) := box5620_7_gram84_run40Rows.map Grid.ofRows
private theorem box5620_7_gram84_run40_eq : (box5620_7_gram84_run32.bind (run row5620Orientation.signs 8 0x98629842829142919841982121909270813072b883b7879692868294819487b3428380629832)) = box5620_7_gram84_run40 := by decide +kernel

private def box5620_7_gram84_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram84_run40.bind (run row5620Orientation.signs 8 0x98629842829142919841982121909270813072b883b7))).map Grid.toRows)
private def box5620_7_gram84_run48 : Option (Grid 12) := box5620_7_gram84_run48Rows.map Grid.ofRows
private theorem box5620_7_gram84_run48_eq : (box5620_7_gram84_run40.bind (run row5620Orientation.signs 8 0x98629842829142919841982121909270813072b883b7)) = box5620_7_gram84_run48 := by decide +kernel

private def box5620_7_gram84_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram84_run48.bind (run row5620Orientation.signs 3 0x986298428291))).map Grid.toRows)
private def box5620_7_gram84_run56 : Option (Grid 12) := box5620_7_gram84_run56Rows.map Grid.ofRows
private theorem box5620_7_gram84_run56_eq : (box5620_7_gram84_run48.bind (run row5620Orientation.signs 3 0x986298428291)) = box5620_7_gram84_run56 := by decide +kernel

private theorem box5620_7_gram84_run : box5620_7_gram82_right.bind (run row5620Orientation.signs 59 0x98629842829142919841982121909270813072b883b7879692868294819487b3428380629832b29182914291438198418031219081303210b38787968396329692868194b98487b3b483b183b9738043b19280629832b291829132619841803142902190b387879692868194b984b483439140919841) = box5620_7_gram84_run56 :=
  run_from_eq row5620Orientation.signs 8 51 0x98629842829142919841982121909270813072b883b7879692868294819487b3428380629832b29182914291438198418031219081303210b38787968396329692868194b98487b3b483b183b9738043b19280629832b291829132619841803142902190b387879692868194b984b483439140919841 box5620_7_gram84_run0_eq (run_from_eq row5620Orientation.signs 8 43 0x98629842829142919841982121909270813072b883b7879692868294819487b3428380629832b29182914291438198418031219081303210b38787968396329692868194b98487b3b483b183b9738043b19280629832b291829132619841803142902190b387 box5620_7_gram84_run8_eq (run_from_eq row5620Orientation.signs 8 35 0x98629842829142919841982121909270813072b883b7879692868294819487b3428380629832b29182914291438198418031219081303210b38787968396329692868194b98487b3b483b183b9738043b19280629832 box5620_7_gram84_run16_eq (run_from_eq row5620Orientation.signs 8 27 0x98629842829142919841982121909270813072b883b7879692868294819487b3428380629832b29182914291438198418031219081303210b38787968396329692868194b984 box5620_7_gram84_run24_eq (run_from_eq row5620Orientation.signs 8 19 0x98629842829142919841982121909270813072b883b7879692868294819487b3428380629832b2918291429143819841803121908130 box5620_7_gram84_run32_eq (run_from_eq row5620Orientation.signs 8 11 0x98629842829142919841982121909270813072b883b7879692868294819487b3428380629832 box5620_7_gram84_run40_eq (run_from_eq row5620Orientation.signs 8 3 0x98629842829142919841982121909270813072b883b7 box5620_7_gram84_run48_eq (box5620_7_gram84_run56_eq)))))))

def box5620_7_gram84 : Tree 12 := .close 59 0x98629842829142919841982121909270813072b883b7879692868294819487b3428380629832b29182914291438198418031219081303210b38787968396329692868194b98487b3b483b183b9738043b19280629832b291829132619841803142902190b387879692868194b984b483439140919841
private theorem box5620_7_gram84_checked : box5620_7_gram84.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram82_right = true :=
  Tree.checkToFrom_close_eq box5620_7_gram84_run (by decide +kernel)

def box5620_7_gram82 : Tree 12 := .split 29 0xb38787b3b973b38781628396827687b3b1738143b387879698323210827687b372902190b387879683969076a17398323261a397619760977196 1 9 (45922992511012) box5620_7_gram83 box5620_7_gram84
private theorem box5620_7_gram82_checked : box5620_7_gram82.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram81_left = true :=
  Tree.checkToFrom_split_eq box5620_7_gram82_run box5620_7_gram82_left_eq box5620_7_gram82_right_eq box5620_7_gram83_checked box5620_7_gram84_checked

private def box5620_7_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram81_right.bind (run row5620Orientation.signs 8 0x32844283824343914291926132614290219083b7619787967196927691769076617390736073716376917290))).map Grid.toRows)
private def box5620_7_gram85_run0 : Option (Grid 12) := box5620_7_gram85_run0Rows.map Grid.ofRows
private theorem box5620_7_gram85_run0_eq : (box5620_7_gram81_right.bind (run row5620Orientation.signs 8 0x32844283824343914291926132614290219083b7619787967196927691769076617390736073716376917290)) = box5620_7_gram85_run0 := by decide +kernel

private def box5620_7_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram85_run0.bind (run row5620Orientation.signs 8 0x32844283824343914291926132614290219083b76197879671969276))).map Grid.toRows)
private def box5620_7_gram85_run8 : Option (Grid 12) := box5620_7_gram85_run8Rows.map Grid.ofRows
private theorem box5620_7_gram85_run8_eq : (box5620_7_gram85_run0.bind (run row5620Orientation.signs 8 0x32844283824343914291926132614290219083b76197879671969276)) = box5620_7_gram85_run8 := by decide +kernel

private def box5620_7_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram85_run8.bind (run row5620Orientation.signs 6 0x328442838243439142919261))).map Grid.toRows)
private def box5620_7_gram85_run16 : Option (Grid 12) := box5620_7_gram85_run16Rows.map Grid.ofRows
private theorem box5620_7_gram85_run16_eq : (box5620_7_gram85_run8.bind (run row5620Orientation.signs 6 0x328442838243439142919261)) = box5620_7_gram85_run16 := by decide +kernel

private theorem box5620_7_gram85_run : box5620_7_gram81_right.bind (run row5620Orientation.signs 22 0x32844283824343914291926132614290219083b7619787967196927691769076617390736073716376917290) = box5620_7_gram85_run16 :=
  run_from_eq row5620Orientation.signs 8 14 0x32844283824343914291926132614290219083b7619787967196927691769076617390736073716376917290 box5620_7_gram85_run0_eq (run_from_eq row5620Orientation.signs 8 6 0x32844283824343914291926132614290219083b76197879671969276 box5620_7_gram85_run8_eq (box5620_7_gram85_run16_eq))

def box5620_7_gram85 : Tree 12 := .close 22 0x32844283824343914291926132614290219083b7619787967196927691769076617390736073716376917290
private theorem box5620_7_gram85_checked : box5620_7_gram85.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram81_right = true :=
  Tree.checkToFrom_close_eq box5620_7_gram85_run (by decide +kernel)

def box5620_7_gram81 : Tree 12 := .split 10 0x4031983243913210917676912190769382939063 7 9 (-46800050118947) box5620_7_gram82 box5620_7_gram85
private theorem box5620_7_gram81_checked : box5620_7_gram81.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram79_right = true :=
  Tree.checkToFrom_split_eq box5620_7_gram81_run box5620_7_gram81_left_eq box5620_7_gram81_right_eq box5620_7_gram82_checked box5620_7_gram85_checked

def box5620_7_gram79 : Tree 12 := .split 3 0xa091a1737192 3 9 (-159630316025092) box5620_7_gram80 box5620_7_gram81
private theorem box5620_7_gram79_checked : box5620_7_gram79.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram78_left = true :=
  Tree.checkToFrom_split_eq box5620_7_gram79_run box5620_7_gram79_left_eq box5620_7_gram79_right_eq box5620_7_gram80_checked box5620_7_gram81_checked

private def box5620_7_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram78_right.bind (run row5620Orientation.signs 8 0x9362928132619841982193218130213032108396928621868194806282919841803198218130806282918031839681949321))).map Grid.toRows)
private def box5620_7_gram86_run0 : Option (Grid 12) := box5620_7_gram86_run0Rows.map Grid.ofRows
private theorem box5620_7_gram86_run0_eq : (box5620_7_gram78_right.bind (run row5620Orientation.signs 8 0x9362928132619841982193218130213032108396928621868194806282919841803198218130806282918031839681949321)) = box5620_7_gram86_run0 := by decide +kernel

private def box5620_7_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram86_run0.bind (run row5620Orientation.signs 8 0x93629281326198419821932181302130321083969286218681948062829198418031))).map Grid.toRows)
private def box5620_7_gram86_run8 : Option (Grid 12) := box5620_7_gram86_run8Rows.map Grid.ofRows
private theorem box5620_7_gram86_run8_eq : (box5620_7_gram86_run0.bind (run row5620Orientation.signs 8 0x93629281326198419821932181302130321083969286218681948062829198418031)) = box5620_7_gram86_run8 := by decide +kernel

private def box5620_7_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram86_run8.bind (run row5620Orientation.signs 8 0x936292813261984198219321813021303210))).map Grid.toRows)
private def box5620_7_gram86_run16 : Option (Grid 12) := box5620_7_gram86_run16Rows.map Grid.ofRows
private theorem box5620_7_gram86_run16_eq : (box5620_7_gram86_run8.bind (run row5620Orientation.signs 8 0x936292813261984198219321813021303210)) = box5620_7_gram86_run16 := by decide +kernel

private def box5620_7_gram86_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram86_run16.bind (run row5620Orientation.signs 1 0x9362))).map Grid.toRows)
private def box5620_7_gram86_run24 : Option (Grid 12) := box5620_7_gram86_run24Rows.map Grid.ofRows
private theorem box5620_7_gram86_run24_eq : (box5620_7_gram86_run16.bind (run row5620Orientation.signs 1 0x9362)) = box5620_7_gram86_run24 := by decide +kernel

private theorem box5620_7_gram86_run : box5620_7_gram78_right.bind (run row5620Orientation.signs 25 0x9362928132619841982193218130213032108396928621868194806282919841803198218130806282918031839681949321) = box5620_7_gram86_run24 :=
  run_from_eq row5620Orientation.signs 8 17 0x9362928132619841982193218130213032108396928621868194806282919841803198218130806282918031839681949321 box5620_7_gram86_run0_eq (run_from_eq row5620Orientation.signs 8 9 0x93629281326198419821932181302130321083969286218681948062829198418031 box5620_7_gram86_run8_eq (run_from_eq row5620Orientation.signs 8 1 0x936292813261984198219321813021303210 box5620_7_gram86_run16_eq (box5620_7_gram86_run24_eq)))

def box5620_7_gram86 : Tree 12 := .close 25 0x9362928132619841982193218130213032108396928621868194806282919841803198218130806282918031839681949321
private theorem box5620_7_gram86_checked : box5620_7_gram86.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram78_right = true :=
  Tree.checkToFrom_close_eq box5620_7_gram86_run (by decide +kernel)

def box5620_7_gram78 : Tree 12 := .split 8 0x9376907676939063a397937676939073 1 9 (63942655578427) box5620_7_gram79 box5620_7_gram86
private theorem box5620_7_gram78_checked : box5620_7_gram78.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram58_right = true :=
  Tree.checkToFrom_split_eq box5620_7_gram78_run box5620_7_gram78_left_eq box5620_7_gram78_right_eq box5620_7_gram79_checked box5620_7_gram86_checked

def box5620_7_gram58 : Tree 12 := .split 3 0x726390739843 7 9 (-67545793703079) box5620_7_gram59 box5620_7_gram78
private theorem box5620_7_gram58_checked : box5620_7_gram58.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram57_left = true :=
  Tree.checkToFrom_split_eq box5620_7_gram58_run box5620_7_gram58_left_eq box5620_7_gram58_right_eq box5620_7_gram59_checked box5620_7_gram78_checked

private def box5620_7_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram57_right.bind (run row5620Orientation.signs 8 0x923132109184816298328291984193212130321081949184816298329132932121303210819491848293816298329321213032968293))).map Grid.toRows)
private def box5620_7_gram87_run0 : Option (Grid 12) := box5620_7_gram87_run0Rows.map Grid.ofRows
private theorem box5620_7_gram87_run0_eq : (box5620_7_gram57_right.bind (run row5620Orientation.signs 8 0x923132109184816298328291984193212130321081949184816298329132932121303210819491848293816298329321213032968293)) = box5620_7_gram87_run0 := by decide +kernel

private def box5620_7_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram87_run0.bind (run row5620Orientation.signs 8 0x9231321091848162983282919841932121303210819491848162983291329321213032108194))).map Grid.toRows)
private def box5620_7_gram87_run8 : Option (Grid 12) := box5620_7_gram87_run8Rows.map Grid.ofRows
private theorem box5620_7_gram87_run8_eq : (box5620_7_gram87_run0.bind (run row5620Orientation.signs 8 0x9231321091848162983282919841932121303210819491848162983291329321213032108194)) = box5620_7_gram87_run8 := by decide +kernel

private def box5620_7_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram87_run8.bind (run row5620Orientation.signs 8 0x92313210918481629832829198419321213032108194))).map Grid.toRows)
private def box5620_7_gram87_run16 : Option (Grid 12) := box5620_7_gram87_run16Rows.map Grid.ofRows
private theorem box5620_7_gram87_run16_eq : (box5620_7_gram87_run8.bind (run row5620Orientation.signs 8 0x92313210918481629832829198419321213032108194)) = box5620_7_gram87_run16 := by decide +kernel

private def box5620_7_gram87_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram87_run16.bind (run row5620Orientation.signs 3 0x923132109184))).map Grid.toRows)
private def box5620_7_gram87_run24 : Option (Grid 12) := box5620_7_gram87_run24Rows.map Grid.ofRows
private theorem box5620_7_gram87_run24_eq : (box5620_7_gram87_run16.bind (run row5620Orientation.signs 3 0x923132109184)) = box5620_7_gram87_run24 := by decide +kernel

private theorem box5620_7_gram87_run : box5620_7_gram57_right.bind (run row5620Orientation.signs 27 0x923132109184816298328291984193212130321081949184816298329132932121303210819491848293816298329321213032968293) = box5620_7_gram87_run24 :=
  run_from_eq row5620Orientation.signs 8 19 0x923132109184816298328291984193212130321081949184816298329132932121303210819491848293816298329321213032968293 box5620_7_gram87_run0_eq (run_from_eq row5620Orientation.signs 8 11 0x9231321091848162983282919841932121303210819491848162983291329321213032108194 box5620_7_gram87_run8_eq (run_from_eq row5620Orientation.signs 8 3 0x92313210918481629832829198419321213032108194 box5620_7_gram87_run16_eq (box5620_7_gram87_run24_eq)))

def box5620_7_gram87 : Tree 12 := .close 27 0x923132109184816298328291984193212130321081949184816298329132932121303210819491848293816298329321213032968293
private theorem box5620_7_gram87_checked : box5620_7_gram87.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram57_right = true :=
  Tree.checkToFrom_close_eq box5620_7_gram87_run (by decide +kernel)

def box5620_7_gram57 : Tree 12 := .split 0 0x0 3 9 (-128022280355604) box5620_7_gram58 box5620_7_gram87
private theorem box5620_7_gram57_checked : box5620_7_gram57.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram56_left = true :=
  Tree.checkToFrom_split_eq box5620_7_gram57_run box5620_7_gram57_left_eq box5620_7_gram57_right_eq box5620_7_gram58_checked box5620_7_gram87_checked

private def box5620_7_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_7_gram56_right.bind (run row5620Orientation.signs 5 0x21868194829398329321))).map Grid.toRows)
private def box5620_7_gram88_run0 : Option (Grid 12) := box5620_7_gram88_run0Rows.map Grid.ofRows
private theorem box5620_7_gram88_run0_eq : (box5620_7_gram56_right.bind (run row5620Orientation.signs 5 0x21868194829398329321)) = box5620_7_gram88_run0 := by decide +kernel

private theorem box5620_7_gram88_run : box5620_7_gram56_right.bind (run row5620Orientation.signs 5 0x21868194829398329321) = box5620_7_gram88_run0 :=
  box5620_7_gram88_run0_eq

def box5620_7_gram88 : Tree 12 := .close 5 0x21868194829398329321
private theorem box5620_7_gram88_checked : box5620_7_gram88.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram56_right = true :=
  Tree.checkToFrom_close_eq box5620_7_gram88_run (by decide +kernel)

def box5620_7_gram56 : Tree 12 := .split 19 0x2130321082639362916250623261213032106032326121303210326121303210326121303210 1 9 (106738709684075) box5620_7_gram57 box5620_7_gram88
theorem box5620_7_gram56_checked : box5620_7_gram56.checkToFrom row5620Orientation.signs (fun _ => false) box5620_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box5620_7_gram56_run box5620_7_gram56_left_eq box5620_7_gram56_right_eq box5620_7_gram57_checked box5620_7_gram88_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
