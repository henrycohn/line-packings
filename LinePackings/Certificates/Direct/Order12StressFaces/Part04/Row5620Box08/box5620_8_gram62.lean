module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box08.Bounds

/-! # Gram checks for row 5620 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram61_left.bind (run row5620Orientation.signs 3 0x726390739843))).map Grid.toRows)
private def box5620_8_gram62_run0 : Option (Grid 12) := box5620_8_gram62_run0Rows.map Grid.ofRows
private theorem box5620_8_gram62_run0_eq : (box5620_8_gram61_left.bind (run row5620Orientation.signs 3 0x726390739843)) = box5620_8_gram62_run0 := by decide +kernel

private theorem box5620_8_gram62_run : box5620_8_gram61_left.bind (run row5620Orientation.signs 3 0x726390739843) = box5620_8_gram62_run0 :=
  box5620_8_gram62_run0_eq

private def box5620_8_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram62_run0 0 0 7 9 (-68451477373796) false).map Grid.toRows)
private def box5620_8_gram62_left : Option (Grid 12) := box5620_8_gram62_leftRows.map Grid.ofRows
private theorem box5620_8_gram62_left_eq : splitChild? row5620Orientation.signs box5620_8_gram62_run0 0 0 7 9 (-68451477373796) false = box5620_8_gram62_left := by decide +kernel

private def box5620_8_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram62_run0 0 0 7 9 (-68451477373796) true).map Grid.toRows)
private def box5620_8_gram62_right : Option (Grid 12) := box5620_8_gram62_rightRows.map Grid.ofRows
private theorem box5620_8_gram62_right_eq : splitChild? row5620Orientation.signs box5620_8_gram62_run0 0 0 7 9 (-68451477373796) true = box5620_8_gram62_right := by decide +kernel

private theorem box5620_8_gram63_run : box5620_8_gram62_left.bind (run row5620Orientation.signs 0 0x0) = box5620_8_gram62_left :=
  run_from_zero row5620Orientation.signs 0 box5620_8_gram62_left

private def box5620_8_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram62_left 0 0 1 9 (64666156701617) false).map Grid.toRows)
private def box5620_8_gram63_left : Option (Grid 12) := box5620_8_gram63_leftRows.map Grid.ofRows
private theorem box5620_8_gram63_left_eq : splitChild? row5620Orientation.signs box5620_8_gram62_left 0 0 1 9 (64666156701617) false = box5620_8_gram63_left := by decide +kernel

private def box5620_8_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram62_left 0 0 1 9 (64666156701617) true).map Grid.toRows)
private def box5620_8_gram63_right : Option (Grid 12) := box5620_8_gram63_rightRows.map Grid.ofRows
private theorem box5620_8_gram63_right_eq : splitChild? row5620Orientation.signs box5620_8_gram62_left 0 0 1 9 (64666156701617) true = box5620_8_gram63_right := by decide +kernel

private theorem box5620_8_gram64_run : box5620_8_gram63_left.bind (run row5620Orientation.signs 0 0x0) = box5620_8_gram63_left :=
  run_from_zero row5620Orientation.signs 0 box5620_8_gram63_left

private def box5620_8_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram63_left 0 0 3 9 (-167719813483758) false).map Grid.toRows)
private def box5620_8_gram64_left : Option (Grid 12) := box5620_8_gram64_leftRows.map Grid.ofRows
private theorem box5620_8_gram64_left_eq : splitChild? row5620Orientation.signs box5620_8_gram63_left 0 0 3 9 (-167719813483758) false = box5620_8_gram64_left := by decide +kernel

private def box5620_8_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram63_left 0 0 3 9 (-167719813483758) true).map Grid.toRows)
private def box5620_8_gram64_right : Option (Grid 12) := box5620_8_gram64_rightRows.map Grid.ofRows
private theorem box5620_8_gram64_right_eq : splitChild? row5620Orientation.signs box5620_8_gram63_left 0 0 3 9 (-167719813483758) true = box5620_8_gram64_right := by decide +kernel

private def box5620_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram64_left.bind (run row5620Orientation.signs 2 0x90739063))).map Grid.toRows)
private def box5620_8_gram65_run0 : Option (Grid 12) := box5620_8_gram65_run0Rows.map Grid.ofRows
private theorem box5620_8_gram65_run0_eq : (box5620_8_gram64_left.bind (run row5620Orientation.signs 2 0x90739063)) = box5620_8_gram65_run0 := by decide +kernel

private theorem box5620_8_gram65_run : box5620_8_gram64_left.bind (run row5620Orientation.signs 2 0x90739063) = box5620_8_gram65_run0 :=
  box5620_8_gram65_run0_eq

private def box5620_8_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram65_run0 0 0 7 9 (-91561698861648) false).map Grid.toRows)
private def box5620_8_gram65_left : Option (Grid 12) := box5620_8_gram65_leftRows.map Grid.ofRows
private theorem box5620_8_gram65_left_eq : splitChild? row5620Orientation.signs box5620_8_gram65_run0 0 0 7 9 (-91561698861648) false = box5620_8_gram65_left := by decide +kernel

private def box5620_8_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram65_run0 0 0 7 9 (-91561698861648) true).map Grid.toRows)
private def box5620_8_gram65_right : Option (Grid 12) := box5620_8_gram65_rightRows.map Grid.ofRows
private theorem box5620_8_gram65_right_eq : splitChild? row5620Orientation.signs box5620_8_gram65_run0 0 0 7 9 (-91561698861648) true = box5620_8_gram65_right := by decide +kernel

private def box5620_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram65_left.bind (run row5620Orientation.signs 8 0xa29595a2a297a1737290a697a397719690767693))).map Grid.toRows)
private def box5620_8_gram66_run0 : Option (Grid 12) := box5620_8_gram66_run0Rows.map Grid.ofRows
private theorem box5620_8_gram66_run0_eq : (box5620_8_gram65_left.bind (run row5620Orientation.signs 8 0xa29595a2a297a1737290a697a397719690767693)) = box5620_8_gram66_run0 := by decide +kernel

private def box5620_8_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram66_run0.bind (run row5620Orientation.signs 2 0xa29595a2))).map Grid.toRows)
private def box5620_8_gram66_run8 : Option (Grid 12) := box5620_8_gram66_run8Rows.map Grid.ofRows
private theorem box5620_8_gram66_run8_eq : (box5620_8_gram66_run0.bind (run row5620Orientation.signs 2 0xa29595a2)) = box5620_8_gram66_run8 := by decide +kernel

private theorem box5620_8_gram66_run : box5620_8_gram65_left.bind (run row5620Orientation.signs 10 0xa29595a2a297a1737290a697a397719690767693) = box5620_8_gram66_run8 :=
  run_from_eq row5620Orientation.signs 8 2 0xa29595a2a297a1737290a697a397719690767693 box5620_8_gram66_run0_eq (box5620_8_gram66_run8_eq)

private def box5620_8_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram66_run8 0 0 3 9 (-187416309892333) false).map Grid.toRows)
private def box5620_8_gram66_left : Option (Grid 12) := box5620_8_gram66_leftRows.map Grid.ofRows
private theorem box5620_8_gram66_left_eq : splitChild? row5620Orientation.signs box5620_8_gram66_run8 0 0 3 9 (-187416309892333) false = box5620_8_gram66_left := by decide +kernel

private def box5620_8_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram66_run8 0 0 3 9 (-187416309892333) true).map Grid.toRows)
private def box5620_8_gram66_right : Option (Grid 12) := box5620_8_gram66_rightRows.map Grid.ofRows
private theorem box5620_8_gram66_right_eq : splitChild? row5620Orientation.signs box5620_8_gram66_run8 0 0 3 9 (-187416309892333) true = box5620_8_gram66_right := by decide +kernel

private def box5620_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram66_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_8_gram67_run0 : Option (Grid 12) := box5620_8_gram67_run0Rows.map Grid.ofRows
private theorem box5620_8_gram67_run0_eq : (box5620_8_gram66_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_8_gram67_run0 := by decide +kernel

private theorem box5620_8_gram67_run : box5620_8_gram66_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_8_gram67_run0 :=
  box5620_8_gram67_run0_eq

def box5620_8_gram67 : Tree 12 := .close 1 0x9031
private theorem box5620_8_gram67_checked : box5620_8_gram67.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram66_left = true :=
  Tree.checkToFrom_close_eq box5620_8_gram67_run (by decide +kernel)

private def box5620_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram66_right.bind (run row5620Orientation.signs 8 0x70327290327032a7329672a5a29595a27092907275909270a29772a595a275907290a29595a25062a29192612190a176a295716395a26592a29192612190a6976097a176769391739063))).map Grid.toRows)
private def box5620_8_gram68_run0 : Option (Grid 12) := box5620_8_gram68_run0Rows.map Grid.ofRows
private theorem box5620_8_gram68_run0_eq : (box5620_8_gram66_right.bind (run row5620Orientation.signs 8 0x70327290327032a7329672a5a29595a27092907275909270a29772a595a275907290a29595a25062a29192612190a176a295716395a26592a29192612190a6976097a176769391739063)) = box5620_8_gram68_run0 := by decide +kernel

private def box5620_8_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram68_run0.bind (run row5620Orientation.signs 8 0x70327290327032a7329672a5a29595a27092907275909270a29772a595a275907290a29595a25062a29192612190a176a295716395a26592a291))).map Grid.toRows)
private def box5620_8_gram68_run8 : Option (Grid 12) := box5620_8_gram68_run8Rows.map Grid.ofRows
private theorem box5620_8_gram68_run8_eq : (box5620_8_gram68_run0.bind (run row5620Orientation.signs 8 0x70327290327032a7329672a5a29595a27092907275909270a29772a595a275907290a29595a25062a29192612190a176a295716395a26592a291)) = box5620_8_gram68_run8 := by decide +kernel

private def box5620_8_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram68_run8.bind (run row5620Orientation.signs 8 0x70327290327032a7329672a5a29595a27092907275909270a29772a595a275907290a29595a25062a291))).map Grid.toRows)
private def box5620_8_gram68_run16 : Option (Grid 12) := box5620_8_gram68_run16Rows.map Grid.ofRows
private theorem box5620_8_gram68_run16_eq : (box5620_8_gram68_run8.bind (run row5620Orientation.signs 8 0x70327290327032a7329672a5a29595a27092907275909270a29772a595a275907290a29595a25062a291)) = box5620_8_gram68_run16 := by decide +kernel

private def box5620_8_gram68_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram68_run16.bind (run row5620Orientation.signs 8 0x70327290327032a7329672a5a29595a27092907275909270a297))).map Grid.toRows)
private def box5620_8_gram68_run24 : Option (Grid 12) := box5620_8_gram68_run24Rows.map Grid.ofRows
private theorem box5620_8_gram68_run24_eq : (box5620_8_gram68_run16.bind (run row5620Orientation.signs 8 0x70327290327032a7329672a5a29595a27092907275909270a297)) = box5620_8_gram68_run24 := by decide +kernel

private def box5620_8_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram68_run24.bind (run row5620Orientation.signs 5 0x70327290327032a73296))).map Grid.toRows)
private def box5620_8_gram68_run32 : Option (Grid 12) := box5620_8_gram68_run32Rows.map Grid.ofRows
private theorem box5620_8_gram68_run32_eq : (box5620_8_gram68_run24.bind (run row5620Orientation.signs 5 0x70327290327032a73296)) = box5620_8_gram68_run32 := by decide +kernel

private theorem box5620_8_gram68_run : box5620_8_gram66_right.bind (run row5620Orientation.signs 37 0x70327290327032a7329672a5a29595a27092907275909270a29772a595a275907290a29595a25062a29192612190a176a295716395a26592a29192612190a6976097a176769391739063) = box5620_8_gram68_run32 :=
  run_from_eq row5620Orientation.signs 8 29 0x70327290327032a7329672a5a29595a27092907275909270a29772a595a275907290a29595a25062a29192612190a176a295716395a26592a29192612190a6976097a176769391739063 box5620_8_gram68_run0_eq (run_from_eq row5620Orientation.signs 8 21 0x70327290327032a7329672a5a29595a27092907275909270a29772a595a275907290a29595a25062a29192612190a176a295716395a26592a291 box5620_8_gram68_run8_eq (run_from_eq row5620Orientation.signs 8 13 0x70327290327032a7329672a5a29595a27092907275909270a29772a595a275907290a29595a25062a291 box5620_8_gram68_run16_eq (run_from_eq row5620Orientation.signs 8 5 0x70327290327032a7329672a5a29595a27092907275909270a297 box5620_8_gram68_run24_eq (box5620_8_gram68_run32_eq))))

def box5620_8_gram68 : Tree 12 := .close 37 0x70327290327032a7329672a5a29595a27092907275909270a29772a595a275907290a29595a25062a29192612190a176a295716395a26592a29192612190a6976097a176769391739063
private theorem box5620_8_gram68_checked : box5620_8_gram68.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram66_right = true :=
  Tree.checkToFrom_close_eq box5620_8_gram68_run (by decide +kernel)

def box5620_8_gram66 : Tree 12 := .split 10 0xa29595a2a297a1737290a697a397719690767693 3 9 (-187416309892333) box5620_8_gram67 box5620_8_gram68
private theorem box5620_8_gram66_checked : box5620_8_gram66.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram65_left = true :=
  Tree.checkToFrom_split_eq box5620_8_gram66_run box5620_8_gram66_left_eq box5620_8_gram66_right_eq box5620_8_gram67_checked box5620_8_gram68_checked

private def box5620_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram65_right.bind (run row5620Orientation.signs 8 0x72a57590729095a250a2a297a097907672a5a295769395a2a0919261729021909310a29790767693a1739163729061309310a39760979076769371939073))).map Grid.toRows)
private def box5620_8_gram69_run0 : Option (Grid 12) := box5620_8_gram69_run0Rows.map Grid.ofRows
private theorem box5620_8_gram69_run0_eq : (box5620_8_gram65_right.bind (run row5620Orientation.signs 8 0x72a57590729095a250a2a297a097907672a5a295769395a2a0919261729021909310a29790767693a1739163729061309310a39760979076769371939073)) = box5620_8_gram69_run0 := by decide +kernel

private def box5620_8_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram69_run0.bind (run row5620Orientation.signs 8 0x72a57590729095a250a2a297a097907672a5a295769395a2a0919261729021909310a29790767693a17391637290))).map Grid.toRows)
private def box5620_8_gram69_run8 : Option (Grid 12) := box5620_8_gram69_run8Rows.map Grid.ofRows
private theorem box5620_8_gram69_run8_eq : (box5620_8_gram69_run0.bind (run row5620Orientation.signs 8 0x72a57590729095a250a2a297a097907672a5a295769395a2a0919261729021909310a29790767693a17391637290)) = box5620_8_gram69_run8 := by decide +kernel

private def box5620_8_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram69_run8.bind (run row5620Orientation.signs 8 0x72a57590729095a250a2a297a097907672a5a295769395a2a09192617290))).map Grid.toRows)
private def box5620_8_gram69_run16 : Option (Grid 12) := box5620_8_gram69_run16Rows.map Grid.ofRows
private theorem box5620_8_gram69_run16_eq : (box5620_8_gram69_run8.bind (run row5620Orientation.signs 8 0x72a57590729095a250a2a297a097907672a5a295769395a2a09192617290)) = box5620_8_gram69_run16 := by decide +kernel

private def box5620_8_gram69_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram69_run16.bind (run row5620Orientation.signs 7 0x72a57590729095a250a2a297a097))).map Grid.toRows)
private def box5620_8_gram69_run24 : Option (Grid 12) := box5620_8_gram69_run24Rows.map Grid.ofRows
private theorem box5620_8_gram69_run24_eq : (box5620_8_gram69_run16.bind (run row5620Orientation.signs 7 0x72a57590729095a250a2a297a097)) = box5620_8_gram69_run24 := by decide +kernel

private theorem box5620_8_gram69_run : box5620_8_gram65_right.bind (run row5620Orientation.signs 31 0x72a57590729095a250a2a297a097907672a5a295769395a2a0919261729021909310a29790767693a1739163729061309310a39760979076769371939073) = box5620_8_gram69_run24 :=
  run_from_eq row5620Orientation.signs 8 23 0x72a57590729095a250a2a297a097907672a5a295769395a2a0919261729021909310a29790767693a1739163729061309310a39760979076769371939073 box5620_8_gram69_run0_eq (run_from_eq row5620Orientation.signs 8 15 0x72a57590729095a250a2a297a097907672a5a295769395a2a0919261729021909310a29790767693a17391637290 box5620_8_gram69_run8_eq (run_from_eq row5620Orientation.signs 8 7 0x72a57590729095a250a2a297a097907672a5a295769395a2a09192617290 box5620_8_gram69_run16_eq (box5620_8_gram69_run24_eq)))

def box5620_8_gram69 : Tree 12 := .close 31 0x72a57590729095a250a2a297a097907672a5a295769395a2a0919261729021909310a29790767693a1739163729061309310a39760979076769371939073
private theorem box5620_8_gram69_checked : box5620_8_gram69.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram65_right = true :=
  Tree.checkToFrom_close_eq box5620_8_gram69_run (by decide +kernel)

def box5620_8_gram65 : Tree 12 := .split 2 0x90739063 7 9 (-91561698861648) box5620_8_gram66 box5620_8_gram69
private theorem box5620_8_gram65_checked : box5620_8_gram65.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram64_left = true :=
  Tree.checkToFrom_split_eq box5620_8_gram65_run box5620_8_gram65_left_eq box5620_8_gram65_right_eq box5620_8_gram66_checked box5620_8_gram69_checked

private def box5620_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram64_right.bind (run row5620Orientation.signs 1 0x9063))).map Grid.toRows)
private def box5620_8_gram70_run0 : Option (Grid 12) := box5620_8_gram70_run0Rows.map Grid.ofRows
private theorem box5620_8_gram70_run0_eq : (box5620_8_gram64_right.bind (run row5620Orientation.signs 1 0x9063)) = box5620_8_gram70_run0 := by decide +kernel

private theorem box5620_8_gram70_run : box5620_8_gram64_right.bind (run row5620Orientation.signs 1 0x9063) = box5620_8_gram70_run0 :=
  box5620_8_gram70_run0_eq

private def box5620_8_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram70_run0 0 0 7 9 (-91561698861648) false).map Grid.toRows)
private def box5620_8_gram70_left : Option (Grid 12) := box5620_8_gram70_leftRows.map Grid.ofRows
private theorem box5620_8_gram70_left_eq : splitChild? row5620Orientation.signs box5620_8_gram70_run0 0 0 7 9 (-91561698861648) false = box5620_8_gram70_left := by decide +kernel

private def box5620_8_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram70_run0 0 0 7 9 (-91561698861648) true).map Grid.toRows)
private def box5620_8_gram70_right : Option (Grid 12) := box5620_8_gram70_rightRows.map Grid.ofRows
private theorem box5620_8_gram70_right_eq : splitChild? row5620Orientation.signs box5620_8_gram70_run0 0 0 7 9 (-91561698861648) true = box5620_8_gram70_right := by decide +kernel

private def box5620_8_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram70_left.bind (run row5620Orientation.signs 4 0xa063a697a3977693))).map Grid.toRows)
private def box5620_8_gram71_run0 : Option (Grid 12) := box5620_8_gram71_run0Rows.map Grid.ofRows
private theorem box5620_8_gram71_run0_eq : (box5620_8_gram70_left.bind (run row5620Orientation.signs 4 0xa063a697a3977693)) = box5620_8_gram71_run0 := by decide +kernel

private theorem box5620_8_gram71_run : box5620_8_gram70_left.bind (run row5620Orientation.signs 4 0xa063a697a3977693) = box5620_8_gram71_run0 :=
  box5620_8_gram71_run0_eq

private def box5620_8_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram71_run0 0 0 1 9 (43448595549854) false).map Grid.toRows)
private def box5620_8_gram71_left : Option (Grid 12) := box5620_8_gram71_leftRows.map Grid.ofRows
private theorem box5620_8_gram71_left_eq : splitChild? row5620Orientation.signs box5620_8_gram71_run0 0 0 1 9 (43448595549854) false = box5620_8_gram71_left := by decide +kernel

private def box5620_8_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram71_run0 0 0 1 9 (43448595549854) true).map Grid.toRows)
private def box5620_8_gram71_right : Option (Grid 12) := box5620_8_gram71_rightRows.map Grid.ofRows
private theorem box5620_8_gram71_right_eq : splitChild? row5620Orientation.signs box5620_8_gram71_run0 0 0 1 9 (43448595549854) true = box5620_8_gram71_right := by decide +kernel

private def box5620_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram71_left.bind (run row5620Orientation.signs 8 0x3210a29595a26592a29192612190a17392617190))).map Grid.toRows)
private def box5620_8_gram72_run0 : Option (Grid 12) := box5620_8_gram72_run0Rows.map Grid.ofRows
private theorem box5620_8_gram72_run0_eq : (box5620_8_gram71_left.bind (run row5620Orientation.signs 8 0x3210a29595a26592a29192612190a17392617190)) = box5620_8_gram72_run0 := by decide +kernel

private def box5620_8_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram72_run0.bind (run row5620Orientation.signs 2 0x3210a295))).map Grid.toRows)
private def box5620_8_gram72_run8 : Option (Grid 12) := box5620_8_gram72_run8Rows.map Grid.ofRows
private theorem box5620_8_gram72_run8_eq : (box5620_8_gram72_run0.bind (run row5620Orientation.signs 2 0x3210a295)) = box5620_8_gram72_run8 := by decide +kernel

private theorem box5620_8_gram72_run : box5620_8_gram71_left.bind (run row5620Orientation.signs 10 0x3210a29595a26592a29192612190a17392617190) = box5620_8_gram72_run8 :=
  run_from_eq row5620Orientation.signs 8 2 0x3210a29595a26592a29192612190a17392617190 box5620_8_gram72_run0_eq (box5620_8_gram72_run8_eq)

private def box5620_8_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram72_run8 0 0 3 9 (-148023317075183) false).map Grid.toRows)
private def box5620_8_gram72_left : Option (Grid 12) := box5620_8_gram72_leftRows.map Grid.ofRows
private theorem box5620_8_gram72_left_eq : splitChild? row5620Orientation.signs box5620_8_gram72_run8 0 0 3 9 (-148023317075183) false = box5620_8_gram72_left := by decide +kernel

private def box5620_8_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram72_run8 0 0 3 9 (-148023317075183) true).map Grid.toRows)
private def box5620_8_gram72_right : Option (Grid 12) := box5620_8_gram72_rightRows.map Grid.ofRows
private theorem box5620_8_gram72_right_eq : splitChild? row5620Orientation.signs box5620_8_gram72_run8 0 0 3 9 (-148023317075183) true = box5620_8_gram72_right := by decide +kernel

private def box5620_8_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram72_left.bind (run row5620Orientation.signs 8 0x72a5a295a29175907290a17395a250a2a092a29192612190a397a097a176a693769390739063))).map Grid.toRows)
private def box5620_8_gram73_run0 : Option (Grid 12) := box5620_8_gram73_run0Rows.map Grid.ofRows
private theorem box5620_8_gram73_run0_eq : (box5620_8_gram72_left.bind (run row5620Orientation.signs 8 0x72a5a295a29175907290a17395a250a2a092a29192612190a397a097a176a693769390739063)) = box5620_8_gram73_run0 := by decide +kernel

private def box5620_8_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram73_run0.bind (run row5620Orientation.signs 8 0x72a5a295a29175907290a17395a250a2a092a2919261))).map Grid.toRows)
private def box5620_8_gram73_run8 : Option (Grid 12) := box5620_8_gram73_run8Rows.map Grid.ofRows
private theorem box5620_8_gram73_run8_eq : (box5620_8_gram73_run0.bind (run row5620Orientation.signs 8 0x72a5a295a29175907290a17395a250a2a092a2919261)) = box5620_8_gram73_run8 := by decide +kernel

private def box5620_8_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram73_run8.bind (run row5620Orientation.signs 3 0x72a5a295a291))).map Grid.toRows)
private def box5620_8_gram73_run16 : Option (Grid 12) := box5620_8_gram73_run16Rows.map Grid.ofRows
private theorem box5620_8_gram73_run16_eq : (box5620_8_gram73_run8.bind (run row5620Orientation.signs 3 0x72a5a295a291)) = box5620_8_gram73_run16 := by decide +kernel

private theorem box5620_8_gram73_run : box5620_8_gram72_left.bind (run row5620Orientation.signs 19 0x72a5a295a29175907290a17395a250a2a092a29192612190a397a097a176a693769390739063) = box5620_8_gram73_run16 :=
  run_from_eq row5620Orientation.signs 8 11 0x72a5a295a29175907290a17395a250a2a092a29192612190a397a097a176a693769390739063 box5620_8_gram73_run0_eq (run_from_eq row5620Orientation.signs 8 3 0x72a5a295a29175907290a17395a250a2a092a2919261 box5620_8_gram73_run8_eq (box5620_8_gram73_run16_eq))

def box5620_8_gram73 : Tree 12 := .close 19 0x72a5a295a29175907290a17395a250a2a092a29192612190a397a097a176a693769390739063
private theorem box5620_8_gram73_checked : box5620_8_gram73.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram72_left = true :=
  Tree.checkToFrom_close_eq box5620_8_gram73_run (by decide +kernel)

private def box5620_8_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram72_right.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a291926175902130321021939173906395a25062603232919031))).map Grid.toRows)
private def box5620_8_gram74_run0 : Option (Grid 12) := box5620_8_gram74_run0Rows.map Grid.ofRows
private theorem box5620_8_gram74_run0_eq : (box5620_8_gram72_right.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a291926175902130321021939173906395a25062603232919031)) = box5620_8_gram74_run0 := by decide +kernel

private def box5620_8_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram74_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a2919261759021303210))).map Grid.toRows)
private def box5620_8_gram74_run8 : Option (Grid 12) := box5620_8_gram74_run8Rows.map Grid.ofRows
private theorem box5620_8_gram74_run8_eq : (box5620_8_gram74_run0.bind (run row5620Orientation.signs 8 0x72a5a295729395a2a2919261759021303210)) = box5620_8_gram74_run8 := by decide +kernel

private def box5620_8_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram74_run8.bind (run row5620Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5620_8_gram74_run16 : Option (Grid 12) := box5620_8_gram74_run16Rows.map Grid.ofRows
private theorem box5620_8_gram74_run16_eq : (box5620_8_gram74_run8.bind (run row5620Orientation.signs 1 0x72a5)) = box5620_8_gram74_run16 := by decide +kernel

private theorem box5620_8_gram74_run : box5620_8_gram72_right.bind (run row5620Orientation.signs 17 0x72a5a295729395a2a291926175902130321021939173906395a25062603232919031) = box5620_8_gram74_run16 :=
  run_from_eq row5620Orientation.signs 8 9 0x72a5a295729395a2a291926175902130321021939173906395a25062603232919031 box5620_8_gram74_run0_eq (run_from_eq row5620Orientation.signs 8 1 0x72a5a295729395a2a2919261759021303210 box5620_8_gram74_run8_eq (box5620_8_gram74_run16_eq))

def box5620_8_gram74 : Tree 12 := .close 17 0x72a5a295729395a2a291926175902130321021939173906395a25062603232919031
private theorem box5620_8_gram74_checked : box5620_8_gram74.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram72_right = true :=
  Tree.checkToFrom_close_eq box5620_8_gram74_run (by decide +kernel)

def box5620_8_gram72 : Tree 12 := .split 10 0x3210a29595a26592a29192612190a17392617190 3 9 (-148023317075183) box5620_8_gram73 box5620_8_gram74
private theorem box5620_8_gram72_checked : box5620_8_gram72.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram71_left = true :=
  Tree.checkToFrom_split_eq box5620_8_gram72_run box5620_8_gram72_left_eq box5620_8_gram72_right_eq box5620_8_gram73_checked box5620_8_gram74_checked

private def box5620_8_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram71_right.bind (run row5620Orientation.signs 4 0x8291403181944391))).map Grid.toRows)
private def box5620_8_gram75_run0 : Option (Grid 12) := box5620_8_gram75_run0Rows.map Grid.ofRows
private theorem box5620_8_gram75_run0_eq : (box5620_8_gram71_right.bind (run row5620Orientation.signs 4 0x8291403181944391)) = box5620_8_gram75_run0 := by decide +kernel

private theorem box5620_8_gram75_run : box5620_8_gram71_right.bind (run row5620Orientation.signs 4 0x8291403181944391) = box5620_8_gram75_run0 :=
  box5620_8_gram75_run0_eq

private def box5620_8_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram75_run0 0 0 3 9 (-148023317075183) false).map Grid.toRows)
private def box5620_8_gram75_left : Option (Grid 12) := box5620_8_gram75_leftRows.map Grid.ofRows
private theorem box5620_8_gram75_left_eq : splitChild? row5620Orientation.signs box5620_8_gram75_run0 0 0 3 9 (-148023317075183) false = box5620_8_gram75_left := by decide +kernel

private def box5620_8_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram75_run0 0 0 3 9 (-148023317075183) true).map Grid.toRows)
private def box5620_8_gram75_right : Option (Grid 12) := box5620_8_gram75_rightRows.map Grid.ofRows
private theorem box5620_8_gram75_right_eq : splitChild? row5620Orientation.signs box5620_8_gram75_run0 0 0 3 9 (-148023317075183) true = box5620_8_gram75_right := by decide +kernel

private def box5620_8_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram75_left.bind (run row5620Orientation.signs 8 0x312032969286219442838291429198414290219081308396329692868194806282919841803181303210804380628291409180312190839681949063984343919031))).map Grid.toRows)
private def box5620_8_gram76_run0 : Option (Grid 12) := box5620_8_gram76_run0Rows.map Grid.ofRows
private theorem box5620_8_gram76_run0_eq : (box5620_8_gram75_left.bind (run row5620Orientation.signs 8 0x312032969286219442838291429198414290219081308396329692868194806282919841803181303210804380628291409180312190839681949063984343919031)) = box5620_8_gram76_run0 := by decide +kernel

private def box5620_8_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram76_run0.bind (run row5620Orientation.signs 8 0x3120329692862194428382914291984142902190813083963296928681948062829198418031813032108043806282914091))).map Grid.toRows)
private def box5620_8_gram76_run8 : Option (Grid 12) := box5620_8_gram76_run8Rows.map Grid.ofRows
private theorem box5620_8_gram76_run8_eq : (box5620_8_gram76_run0.bind (run row5620Orientation.signs 8 0x3120329692862194428382914291984142902190813083963296928681948062829198418031813032108043806282914091)) = box5620_8_gram76_run8 := by decide +kernel

private def box5620_8_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram76_run8.bind (run row5620Orientation.signs 8 0x31203296928621944283829142919841429021908130839632969286819480628291))).map Grid.toRows)
private def box5620_8_gram76_run16 : Option (Grid 12) := box5620_8_gram76_run16Rows.map Grid.ofRows
private theorem box5620_8_gram76_run16_eq : (box5620_8_gram76_run8.bind (run row5620Orientation.signs 8 0x31203296928621944283829142919841429021908130839632969286819480628291)) = box5620_8_gram76_run16 := by decide +kernel

private def box5620_8_gram76_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram76_run16.bind (run row5620Orientation.signs 8 0x312032969286219442838291429198414290))).map Grid.toRows)
private def box5620_8_gram76_run24 : Option (Grid 12) := box5620_8_gram76_run24Rows.map Grid.ofRows
private theorem box5620_8_gram76_run24_eq : (box5620_8_gram76_run16.bind (run row5620Orientation.signs 8 0x312032969286219442838291429198414290)) = box5620_8_gram76_run24 := by decide +kernel

private def box5620_8_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram76_run24.bind (run row5620Orientation.signs 1 0x3120))).map Grid.toRows)
private def box5620_8_gram76_run32 : Option (Grid 12) := box5620_8_gram76_run32Rows.map Grid.ofRows
private theorem box5620_8_gram76_run32_eq : (box5620_8_gram76_run24.bind (run row5620Orientation.signs 1 0x3120)) = box5620_8_gram76_run32 := by decide +kernel

private theorem box5620_8_gram76_run : box5620_8_gram75_left.bind (run row5620Orientation.signs 33 0x312032969286219442838291429198414290219081308396329692868194806282919841803181303210804380628291409180312190839681949063984343919031) = box5620_8_gram76_run32 :=
  run_from_eq row5620Orientation.signs 8 25 0x312032969286219442838291429198414290219081308396329692868194806282919841803181303210804380628291409180312190839681949063984343919031 box5620_8_gram76_run0_eq (run_from_eq row5620Orientation.signs 8 17 0x3120329692862194428382914291984142902190813083963296928681948062829198418031813032108043806282914091 box5620_8_gram76_run8_eq (run_from_eq row5620Orientation.signs 8 9 0x31203296928621944283829142919841429021908130839632969286819480628291 box5620_8_gram76_run16_eq (run_from_eq row5620Orientation.signs 8 1 0x312032969286219442838291429198414290 box5620_8_gram76_run24_eq (box5620_8_gram76_run32_eq))))

def box5620_8_gram76 : Tree 12 := .close 33 0x312032969286219442838291429198414290219081308396329692868194806282919841803181303210804380628291409180312190839681949063984343919031
private theorem box5620_8_gram76_checked : box5620_8_gram76.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram75_left = true :=
  Tree.checkToFrom_close_eq box5620_8_gram76_run (by decide +kernel)

private def box5620_8_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram75_right.bind (run row5620Orientation.signs 8 0x9842829142919281984198214230813021303210839632969286819442838062983282914291438198418031813021303210839632969286819480629832829198418031813021303210839632969286819480629832829198418031213032108396819481629832829198412130321081948162983282912130329681949832))).map Grid.toRows)
private def box5620_8_gram77_run0 : Option (Grid 12) := box5620_8_gram77_run0Rows.map Grid.ofRows
private theorem box5620_8_gram77_run0_eq : (box5620_8_gram75_right.bind (run row5620Orientation.signs 8 0x9842829142919281984198214230813021303210839632969286819442838062983282914291438198418031813021303210839632969286819480629832829198418031813021303210839632969286819480629832829198418031213032108396819481629832829198412130321081948162983282912130329681949832)) = box5620_8_gram77_run0 := by decide +kernel

private def box5620_8_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram77_run0.bind (run row5620Orientation.signs 8 0x98428291429192819841982142308130213032108396329692868194428380629832829142914381984180318130213032108396329692868194806298328291984180318130213032108396329692868194806298328291984180312130321083968194816298328291984121303210))).map Grid.toRows)
private def box5620_8_gram77_run8 : Option (Grid 12) := box5620_8_gram77_run8Rows.map Grid.ofRows
private theorem box5620_8_gram77_run8_eq : (box5620_8_gram77_run0.bind (run row5620Orientation.signs 8 0x98428291429192819841982142308130213032108396329692868194428380629832829142914381984180318130213032108396329692868194806298328291984180318130213032108396329692868194806298328291984180312130321083968194816298328291984121303210)) = box5620_8_gram77_run8 := by decide +kernel

private def box5620_8_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram77_run8.bind (run row5620Orientation.signs 8 0x984282914291928198419821423081302130321083963296928681944283806298328291429143819841803181302130321083963296928681948062983282919841803181302130321083963296928681948062983282919841803121303210))).map Grid.toRows)
private def box5620_8_gram77_run16 : Option (Grid 12) := box5620_8_gram77_run16Rows.map Grid.ofRows
private theorem box5620_8_gram77_run16_eq : (box5620_8_gram77_run8.bind (run row5620Orientation.signs 8 0x984282914291928198419821423081302130321083963296928681944283806298328291429143819841803181302130321083963296928681948062983282919841803181302130321083963296928681948062983282919841803121303210)) = box5620_8_gram77_run16 := by decide +kernel

private def box5620_8_gram77_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram77_run16.bind (run row5620Orientation.signs 8 0x9842829142919281984198214230813021303210839632969286819442838062983282914291438198418031813021303210839632969286819480629832829198418031813021303210839632969286))).map Grid.toRows)
private def box5620_8_gram77_run24 : Option (Grid 12) := box5620_8_gram77_run24Rows.map Grid.ofRows
private theorem box5620_8_gram77_run24_eq : (box5620_8_gram77_run16.bind (run row5620Orientation.signs 8 0x9842829142919281984198214230813021303210839632969286819442838062983282914291438198418031813021303210839632969286819480629832829198418031813021303210839632969286)) = box5620_8_gram77_run24 := by decide +kernel

private def box5620_8_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram77_run24.bind (run row5620Orientation.signs 8 0x98428291429192819841982142308130213032108396329692868194428380629832829142914381984180318130213032108396329692868194806298328291))).map Grid.toRows)
private def box5620_8_gram77_run32 : Option (Grid 12) := box5620_8_gram77_run32Rows.map Grid.ofRows
private theorem box5620_8_gram77_run32_eq : (box5620_8_gram77_run24.bind (run row5620Orientation.signs 8 0x98428291429192819841982142308130213032108396329692868194428380629832829142914381984180318130213032108396329692868194806298328291)) = box5620_8_gram77_run32 := by decide +kernel

private def box5620_8_gram77_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram77_run32.bind (run row5620Orientation.signs 8 0x984282914291928198419821423081302130321083963296928681944283806298328291429143819841803181302130))).map Grid.toRows)
private def box5620_8_gram77_run40 : Option (Grid 12) := box5620_8_gram77_run40Rows.map Grid.ofRows
private theorem box5620_8_gram77_run40_eq : (box5620_8_gram77_run32.bind (run row5620Orientation.signs 8 0x984282914291928198419821423081302130321083963296928681944283806298328291429143819841803181302130)) = box5620_8_gram77_run40 := by decide +kernel

private def box5620_8_gram77_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram77_run40.bind (run row5620Orientation.signs 8 0x9842829142919281984198214230813021303210839632969286819442838062))).map Grid.toRows)
private def box5620_8_gram77_run48 : Option (Grid 12) := box5620_8_gram77_run48Rows.map Grid.ofRows
private theorem box5620_8_gram77_run48_eq : (box5620_8_gram77_run40.bind (run row5620Orientation.signs 8 0x9842829142919281984198214230813021303210839632969286819442838062)) = box5620_8_gram77_run48 := by decide +kernel

private def box5620_8_gram77_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram77_run48.bind (run row5620Orientation.signs 8 0x98428291429192819841982142308130))).map Grid.toRows)
private def box5620_8_gram77_run56 : Option (Grid 12) := box5620_8_gram77_run56Rows.map Grid.ofRows
private theorem box5620_8_gram77_run56_eq : (box5620_8_gram77_run48.bind (run row5620Orientation.signs 8 0x98428291429192819841982142308130)) = box5620_8_gram77_run56 := by decide +kernel

private theorem box5620_8_gram77_run : box5620_8_gram75_right.bind (run row5620Orientation.signs 64 0x9842829142919281984198214230813021303210839632969286819442838062983282914291438198418031813021303210839632969286819480629832829198418031813021303210839632969286819480629832829198418031213032108396819481629832829198412130321081948162983282912130329681949832) = box5620_8_gram77_run56 :=
  run_from_eq row5620Orientation.signs 8 56 0x9842829142919281984198214230813021303210839632969286819442838062983282914291438198418031813021303210839632969286819480629832829198418031813021303210839632969286819480629832829198418031213032108396819481629832829198412130321081948162983282912130329681949832 box5620_8_gram77_run0_eq (run_from_eq row5620Orientation.signs 8 48 0x98428291429192819841982142308130213032108396329692868194428380629832829142914381984180318130213032108396329692868194806298328291984180318130213032108396329692868194806298328291984180312130321083968194816298328291984121303210 box5620_8_gram77_run8_eq (run_from_eq row5620Orientation.signs 8 40 0x984282914291928198419821423081302130321083963296928681944283806298328291429143819841803181302130321083963296928681948062983282919841803181302130321083963296928681948062983282919841803121303210 box5620_8_gram77_run16_eq (run_from_eq row5620Orientation.signs 8 32 0x9842829142919281984198214230813021303210839632969286819442838062983282914291438198418031813021303210839632969286819480629832829198418031813021303210839632969286 box5620_8_gram77_run24_eq (run_from_eq row5620Orientation.signs 8 24 0x98428291429192819841982142308130213032108396329692868194428380629832829142914381984180318130213032108396329692868194806298328291 box5620_8_gram77_run32_eq (run_from_eq row5620Orientation.signs 8 16 0x984282914291928198419821423081302130321083963296928681944283806298328291429143819841803181302130 box5620_8_gram77_run40_eq (run_from_eq row5620Orientation.signs 8 8 0x9842829142919281984198214230813021303210839632969286819442838062 box5620_8_gram77_run48_eq (box5620_8_gram77_run56_eq)))))))

def box5620_8_gram77 : Tree 12 := .close 64 0x9842829142919281984198214230813021303210839632969286819442838062983282914291438198418031813021303210839632969286819480629832829198418031813021303210839632969286819480629832829198418031213032108396819481629832829198412130321081948162983282912130329681949832
private theorem box5620_8_gram77_checked : box5620_8_gram77.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram75_right = true :=
  Tree.checkToFrom_close_eq box5620_8_gram77_run (by decide +kernel)

def box5620_8_gram75 : Tree 12 := .split 4 0x8291403181944391 3 9 (-148023317075183) box5620_8_gram76 box5620_8_gram77
private theorem box5620_8_gram75_checked : box5620_8_gram75.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram71_right = true :=
  Tree.checkToFrom_split_eq box5620_8_gram75_run box5620_8_gram75_left_eq box5620_8_gram75_right_eq box5620_8_gram76_checked box5620_8_gram77_checked

def box5620_8_gram71 : Tree 12 := .split 4 0xa063a697a3977693 1 9 (43448595549854) box5620_8_gram72 box5620_8_gram75
private theorem box5620_8_gram71_checked : box5620_8_gram71.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram70_left = true :=
  Tree.checkToFrom_split_eq box5620_8_gram71_run box5620_8_gram71_left_eq box5620_8_gram71_right_eq box5620_8_gram72_checked box5620_8_gram75_checked

private def box5620_8_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram70_right.bind (run row5620Orientation.signs 5 0xa173a397719676939073))).map Grid.toRows)
private def box5620_8_gram78_run0 : Option (Grid 12) := box5620_8_gram78_run0Rows.map Grid.ofRows
private theorem box5620_8_gram78_run0_eq : (box5620_8_gram70_right.bind (run row5620Orientation.signs 5 0xa173a397719676939073)) = box5620_8_gram78_run0 := by decide +kernel

private theorem box5620_8_gram78_run : box5620_8_gram70_right.bind (run row5620Orientation.signs 5 0xa173a397719676939073) = box5620_8_gram78_run0 :=
  box5620_8_gram78_run0_eq

private def box5620_8_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram78_run0 0 0 1 9 (43448595549854) false).map Grid.toRows)
private def box5620_8_gram78_left : Option (Grid 12) := box5620_8_gram78_leftRows.map Grid.ofRows
private theorem box5620_8_gram78_left_eq : splitChild? row5620Orientation.signs box5620_8_gram78_run0 0 0 1 9 (43448595549854) false = box5620_8_gram78_left := by decide +kernel

private def box5620_8_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram78_run0 0 0 1 9 (43448595549854) true).map Grid.toRows)
private def box5620_8_gram78_right : Option (Grid 12) := box5620_8_gram78_rightRows.map Grid.ofRows
private theorem box5620_8_gram78_right_eq : splitChild? row5620Orientation.signs box5620_8_gram78_run0 0 0 1 9 (43448595549854) true = box5620_8_gram78_right := by decide +kernel

private def box5620_8_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram78_left.bind (run row5620Orientation.signs 8 0x32103297219772a57590729095a25062a2919261a19761977196a295607395a27691a29192612190))).map Grid.toRows)
private def box5620_8_gram79_run0 : Option (Grid 12) := box5620_8_gram79_run0Rows.map Grid.ofRows
private theorem box5620_8_gram79_run0_eq : (box5620_8_gram78_left.bind (run row5620Orientation.signs 8 0x32103297219772a57590729095a25062a2919261a19761977196a295607395a27691a29192612190)) = box5620_8_gram79_run0 := by decide +kernel

private def box5620_8_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram79_run0.bind (run row5620Orientation.signs 8 0x32103297219772a57590729095a25062a2919261a1976197))).map Grid.toRows)
private def box5620_8_gram79_run8 : Option (Grid 12) := box5620_8_gram79_run8Rows.map Grid.ofRows
private theorem box5620_8_gram79_run8_eq : (box5620_8_gram79_run0.bind (run row5620Orientation.signs 8 0x32103297219772a57590729095a25062a2919261a1976197)) = box5620_8_gram79_run8 := by decide +kernel

private def box5620_8_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram79_run8.bind (run row5620Orientation.signs 4 0x32103297219772a5))).map Grid.toRows)
private def box5620_8_gram79_run16 : Option (Grid 12) := box5620_8_gram79_run16Rows.map Grid.ofRows
private theorem box5620_8_gram79_run16_eq : (box5620_8_gram79_run8.bind (run row5620Orientation.signs 4 0x32103297219772a5)) = box5620_8_gram79_run16 := by decide +kernel

private theorem box5620_8_gram79_run : box5620_8_gram78_left.bind (run row5620Orientation.signs 20 0x32103297219772a57590729095a25062a2919261a19761977196a295607395a27691a29192612190) = box5620_8_gram79_run16 :=
  run_from_eq row5620Orientation.signs 8 12 0x32103297219772a57590729095a25062a2919261a19761977196a295607395a27691a29192612190 box5620_8_gram79_run0_eq (run_from_eq row5620Orientation.signs 8 4 0x32103297219772a57590729095a25062a2919261a1976197 box5620_8_gram79_run8_eq (box5620_8_gram79_run16_eq))

def box5620_8_gram79 : Tree 12 := .close 20 0x32103297219772a57590729095a25062a2919261a19761977196a295607395a27691a29192612190
private theorem box5620_8_gram79_checked : box5620_8_gram79.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram78_left = true :=
  Tree.checkToFrom_close_eq box5620_8_gram79_run (by decide +kernel)

private def box5620_8_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram78_right.bind (run row5620Orientation.signs 3 0x829181944391))).map Grid.toRows)
private def box5620_8_gram80_run0 : Option (Grid 12) := box5620_8_gram80_run0Rows.map Grid.ofRows
private theorem box5620_8_gram80_run0_eq : (box5620_8_gram78_right.bind (run row5620Orientation.signs 3 0x829181944391)) = box5620_8_gram80_run0 := by decide +kernel

private theorem box5620_8_gram80_run : box5620_8_gram78_right.bind (run row5620Orientation.signs 3 0x829181944391) = box5620_8_gram80_run0 :=
  box5620_8_gram80_run0_eq

private def box5620_8_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram80_run0 0 0 3 9 (-148023317075183) false).map Grid.toRows)
private def box5620_8_gram80_left : Option (Grid 12) := box5620_8_gram80_leftRows.map Grid.ofRows
private theorem box5620_8_gram80_left_eq : splitChild? row5620Orientation.signs box5620_8_gram80_run0 0 0 3 9 (-148023317075183) false = box5620_8_gram80_left := by decide +kernel

private def box5620_8_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram80_run0 0 0 3 9 (-148023317075183) true).map Grid.toRows)
private def box5620_8_gram80_right : Option (Grid 12) := box5620_8_gram80_rightRows.map Grid.ofRows
private theorem box5620_8_gram80_right_eq : splitChild? row5620Orientation.signs box5620_8_gram80_run0 0 0 3 9 (-148023317075183) true = box5620_8_gram80_right := by decide +kernel

private def box5620_8_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram80_left.bind (run row5620Orientation.signs 8 0xb984b483b492b972b2914291b9819841432172902190813072b8b38787968396928682948194b98487b34283b183b973b2438291429198414290813042103210b483408380438062829140912190b38787968396819480947693907390639843439140919031))).map Grid.toRows)
private def box5620_8_gram81_run0 : Option (Grid 12) := box5620_8_gram81_run0Rows.map Grid.ofRows
private theorem box5620_8_gram81_run0_eq : (box5620_8_gram80_left.bind (run row5620Orientation.signs 8 0xb984b483b492b972b2914291b9819841432172902190813072b8b38787968396928682948194b98487b34283b183b973b2438291429198414290813042103210b483408380438062829140912190b38787968396819480947693907390639843439140919031)) = box5620_8_gram81_run0 := by decide +kernel

private def box5620_8_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram81_run0.bind (run row5620Orientation.signs 8 0xb984b483b492b972b2914291b9819841432172902190813072b8b38787968396928682948194b98487b34283b183b973b2438291429198414290813042103210b483408380438062829140912190b387879683968194))).map Grid.toRows)
private def box5620_8_gram81_run8 : Option (Grid 12) := box5620_8_gram81_run8Rows.map Grid.ofRows
private theorem box5620_8_gram81_run8_eq : (box5620_8_gram81_run0.bind (run row5620Orientation.signs 8 0xb984b483b492b972b2914291b9819841432172902190813072b8b38787968396928682948194b98487b34283b183b973b2438291429198414290813042103210b483408380438062829140912190b387879683968194)) = box5620_8_gram81_run8 := by decide +kernel

private def box5620_8_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram81_run8.bind (run row5620Orientation.signs 8 0xb984b483b492b972b2914291b9819841432172902190813072b8b38787968396928682948194b98487b34283b183b973b2438291429198414290813042103210b48340838043))).map Grid.toRows)
private def box5620_8_gram81_run16 : Option (Grid 12) := box5620_8_gram81_run16Rows.map Grid.ofRows
private theorem box5620_8_gram81_run16_eq : (box5620_8_gram81_run8.bind (run row5620Orientation.signs 8 0xb984b483b492b972b2914291b9819841432172902190813072b8b38787968396928682948194b98487b34283b183b973b2438291429198414290813042103210b48340838043)) = box5620_8_gram81_run16 := by decide +kernel

private def box5620_8_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram81_run16.bind (run row5620Orientation.signs 8 0xb984b483b492b972b2914291b9819841432172902190813072b8b38787968396928682948194b98487b34283b183b973b24382914291))).map Grid.toRows)
private def box5620_8_gram81_run24 : Option (Grid 12) := box5620_8_gram81_run24Rows.map Grid.ofRows
private theorem box5620_8_gram81_run24_eq : (box5620_8_gram81_run16.bind (run row5620Orientation.signs 8 0xb984b483b492b972b2914291b9819841432172902190813072b8b38787968396928682948194b98487b34283b183b973b24382914291)) = box5620_8_gram81_run24 := by decide +kernel

private def box5620_8_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram81_run24.bind (run row5620Orientation.signs 8 0xb984b483b492b972b2914291b9819841432172902190813072b8b38787968396928682948194))).map Grid.toRows)
private def box5620_8_gram81_run32 : Option (Grid 12) := box5620_8_gram81_run32Rows.map Grid.ofRows
private theorem box5620_8_gram81_run32_eq : (box5620_8_gram81_run24.bind (run row5620Orientation.signs 8 0xb984b483b492b972b2914291b9819841432172902190813072b8b38787968396928682948194)) = box5620_8_gram81_run32 := by decide +kernel

private def box5620_8_gram81_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram81_run32.bind (run row5620Orientation.signs 8 0xb984b483b492b972b2914291b9819841432172902190))).map Grid.toRows)
private def box5620_8_gram81_run40 : Option (Grid 12) := box5620_8_gram81_run40Rows.map Grid.ofRows
private theorem box5620_8_gram81_run40_eq : (box5620_8_gram81_run32.bind (run row5620Orientation.signs 8 0xb984b483b492b972b2914291b9819841432172902190)) = box5620_8_gram81_run40 := by decide +kernel

private def box5620_8_gram81_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram81_run40.bind (run row5620Orientation.signs 3 0xb984b483b492))).map Grid.toRows)
private def box5620_8_gram81_run48 : Option (Grid 12) := box5620_8_gram81_run48Rows.map Grid.ofRows
private theorem box5620_8_gram81_run48_eq : (box5620_8_gram81_run40.bind (run row5620Orientation.signs 3 0xb984b483b492)) = box5620_8_gram81_run48 := by decide +kernel

private theorem box5620_8_gram81_run : box5620_8_gram80_left.bind (run row5620Orientation.signs 51 0xb984b483b492b972b2914291b9819841432172902190813072b8b38787968396928682948194b98487b34283b183b973b2438291429198414290813042103210b483408380438062829140912190b38787968396819480947693907390639843439140919031) = box5620_8_gram81_run48 :=
  run_from_eq row5620Orientation.signs 8 43 0xb984b483b492b972b2914291b9819841432172902190813072b8b38787968396928682948194b98487b34283b183b973b2438291429198414290813042103210b483408380438062829140912190b38787968396819480947693907390639843439140919031 box5620_8_gram81_run0_eq (run_from_eq row5620Orientation.signs 8 35 0xb984b483b492b972b2914291b9819841432172902190813072b8b38787968396928682948194b98487b34283b183b973b2438291429198414290813042103210b483408380438062829140912190b387879683968194 box5620_8_gram81_run8_eq (run_from_eq row5620Orientation.signs 8 27 0xb984b483b492b972b2914291b9819841432172902190813072b8b38787968396928682948194b98487b34283b183b973b2438291429198414290813042103210b48340838043 box5620_8_gram81_run16_eq (run_from_eq row5620Orientation.signs 8 19 0xb984b483b492b972b2914291b9819841432172902190813072b8b38787968396928682948194b98487b34283b183b973b24382914291 box5620_8_gram81_run24_eq (run_from_eq row5620Orientation.signs 8 11 0xb984b483b492b972b2914291b9819841432172902190813072b8b38787968396928682948194 box5620_8_gram81_run32_eq (run_from_eq row5620Orientation.signs 8 3 0xb984b483b492b972b2914291b9819841432172902190 box5620_8_gram81_run40_eq (box5620_8_gram81_run48_eq))))))

def box5620_8_gram81 : Tree 12 := .close 51 0xb984b483b492b972b2914291b9819841432172902190813072b8b38787968396928682948194b98487b34283b183b973b2438291429198414290813042103210b483408380438062829140912190b38787968396819480947693907390639843439140919031
private theorem box5620_8_gram81_checked : box5620_8_gram81.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram80_left = true :=
  Tree.checkToFrom_close_eq box5620_8_gram81_run (by decide +kernel)

private def box5620_8_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram80_right.bind (run row5620Orientation.signs 8 0x2194928442834291984198214321813021303210839632969286829481944283983282914291438198418031423081302130321083963296928681944083806298328291984180314290213083963296928681948162983282919841213032108194816298328291409121903296819490639832))).map Grid.toRows)
private def box5620_8_gram82_run0 : Option (Grid 12) := box5620_8_gram82_run0Rows.map Grid.ofRows
private theorem box5620_8_gram82_run0_eq : (box5620_8_gram80_right.bind (run row5620Orientation.signs 8 0x2194928442834291984198214321813021303210839632969286829481944283983282914291438198418031423081302130321083963296928681944083806298328291984180314290213083963296928681948162983282919841213032108194816298328291409121903296819490639832)) = box5620_8_gram82_run0 := by decide +kernel

private def box5620_8_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram82_run0.bind (run row5620Orientation.signs 8 0x21949284428342919841982143218130213032108396329692868294819442839832829142914381984180314230813021303210839632969286819440838062983282919841803142902130839632969286819481629832829198412130321081948162))).map Grid.toRows)
private def box5620_8_gram82_run8 : Option (Grid 12) := box5620_8_gram82_run8Rows.map Grid.ofRows
private theorem box5620_8_gram82_run8_eq : (box5620_8_gram82_run0.bind (run row5620Orientation.signs 8 0x21949284428342919841982143218130213032108396329692868294819442839832829142914381984180314230813021303210839632969286819440838062983282919841803142902130839632969286819481629832829198412130321081948162)) = box5620_8_gram82_run8 := by decide +kernel

private def box5620_8_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram82_run8.bind (run row5620Orientation.signs 8 0x219492844283429198419821432181302130321083963296928682948194428398328291429143819841803142308130213032108396329692868194408380629832829198418031429021308396329692868194))).map Grid.toRows)
private def box5620_8_gram82_run16 : Option (Grid 12) := box5620_8_gram82_run16Rows.map Grid.ofRows
private theorem box5620_8_gram82_run16_eq : (box5620_8_gram82_run8.bind (run row5620Orientation.signs 8 0x219492844283429198419821432181302130321083963296928682948194428398328291429143819841803142308130213032108396329692868194408380629832829198418031429021308396329692868194)) = box5620_8_gram82_run16 := by decide +kernel

private def box5620_8_gram82_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram82_run16.bind (run row5620Orientation.signs 8 0x2194928442834291984198214321813021303210839632969286829481944283983282914291438198418031423081302130321083963296928681944083806298328291))).map Grid.toRows)
private def box5620_8_gram82_run24 : Option (Grid 12) := box5620_8_gram82_run24Rows.map Grid.ofRows
private theorem box5620_8_gram82_run24_eq : (box5620_8_gram82_run16.bind (run row5620Orientation.signs 8 0x2194928442834291984198214321813021303210839632969286829481944283983282914291438198418031423081302130321083963296928681944083806298328291)) = box5620_8_gram82_run24 := by decide +kernel

private def box5620_8_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram82_run24.bind (run row5620Orientation.signs 8 0x21949284428342919841982143218130213032108396329692868294819442839832829142914381984180314230813021303210))).map Grid.toRows)
private def box5620_8_gram82_run32 : Option (Grid 12) := box5620_8_gram82_run32Rows.map Grid.ofRows
private theorem box5620_8_gram82_run32_eq : (box5620_8_gram82_run24.bind (run row5620Orientation.signs 8 0x21949284428342919841982143218130213032108396329692868294819442839832829142914381984180314230813021303210)) = box5620_8_gram82_run32 := by decide +kernel

private def box5620_8_gram82_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram82_run32.bind (run row5620Orientation.signs 8 0x219492844283429198419821432181302130321083963296928682948194428398328291))).map Grid.toRows)
private def box5620_8_gram82_run40 : Option (Grid 12) := box5620_8_gram82_run40Rows.map Grid.ofRows
private theorem box5620_8_gram82_run40_eq : (box5620_8_gram82_run32.bind (run row5620Orientation.signs 8 0x219492844283429198419821432181302130321083963296928682948194428398328291)) = box5620_8_gram82_run40 := by decide +kernel

private def box5620_8_gram82_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram82_run40.bind (run row5620Orientation.signs 8 0x2194928442834291984198214321813021303210))).map Grid.toRows)
private def box5620_8_gram82_run48 : Option (Grid 12) := box5620_8_gram82_run48Rows.map Grid.ofRows
private theorem box5620_8_gram82_run48_eq : (box5620_8_gram82_run40.bind (run row5620Orientation.signs 8 0x2194928442834291984198214321813021303210)) = box5620_8_gram82_run48 := by decide +kernel

private def box5620_8_gram82_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram82_run48.bind (run row5620Orientation.signs 2 0x21949284))).map Grid.toRows)
private def box5620_8_gram82_run56 : Option (Grid 12) := box5620_8_gram82_run56Rows.map Grid.ofRows
private theorem box5620_8_gram82_run56_eq : (box5620_8_gram82_run48.bind (run row5620Orientation.signs 2 0x21949284)) = box5620_8_gram82_run56 := by decide +kernel

private theorem box5620_8_gram82_run : box5620_8_gram80_right.bind (run row5620Orientation.signs 58 0x2194928442834291984198214321813021303210839632969286829481944283983282914291438198418031423081302130321083963296928681944083806298328291984180314290213083963296928681948162983282919841213032108194816298328291409121903296819490639832) = box5620_8_gram82_run56 :=
  run_from_eq row5620Orientation.signs 8 50 0x2194928442834291984198214321813021303210839632969286829481944283983282914291438198418031423081302130321083963296928681944083806298328291984180314290213083963296928681948162983282919841213032108194816298328291409121903296819490639832 box5620_8_gram82_run0_eq (run_from_eq row5620Orientation.signs 8 42 0x21949284428342919841982143218130213032108396329692868294819442839832829142914381984180314230813021303210839632969286819440838062983282919841803142902130839632969286819481629832829198412130321081948162 box5620_8_gram82_run8_eq (run_from_eq row5620Orientation.signs 8 34 0x219492844283429198419821432181302130321083963296928682948194428398328291429143819841803142308130213032108396329692868194408380629832829198418031429021308396329692868194 box5620_8_gram82_run16_eq (run_from_eq row5620Orientation.signs 8 26 0x2194928442834291984198214321813021303210839632969286829481944283983282914291438198418031423081302130321083963296928681944083806298328291 box5620_8_gram82_run24_eq (run_from_eq row5620Orientation.signs 8 18 0x21949284428342919841982143218130213032108396329692868294819442839832829142914381984180314230813021303210 box5620_8_gram82_run32_eq (run_from_eq row5620Orientation.signs 8 10 0x219492844283429198419821432181302130321083963296928682948194428398328291 box5620_8_gram82_run40_eq (run_from_eq row5620Orientation.signs 8 2 0x2194928442834291984198214321813021303210 box5620_8_gram82_run48_eq (box5620_8_gram82_run56_eq)))))))

def box5620_8_gram82 : Tree 12 := .close 58 0x2194928442834291984198214321813021303210839632969286829481944283983282914291438198418031423081302130321083963296928681944083806298328291984180314290213083963296928681948162983282919841213032108194816298328291409121903296819490639832
private theorem box5620_8_gram82_checked : box5620_8_gram82.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram80_right = true :=
  Tree.checkToFrom_close_eq box5620_8_gram82_run (by decide +kernel)

def box5620_8_gram80 : Tree 12 := .split 3 0x829181944391 3 9 (-148023317075183) box5620_8_gram81 box5620_8_gram82
private theorem box5620_8_gram80_checked : box5620_8_gram80.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram78_right = true :=
  Tree.checkToFrom_split_eq box5620_8_gram80_run box5620_8_gram80_left_eq box5620_8_gram80_right_eq box5620_8_gram81_checked box5620_8_gram82_checked

def box5620_8_gram78 : Tree 12 := .split 5 0xa173a397719676939073 1 9 (43448595549854) box5620_8_gram79 box5620_8_gram80
private theorem box5620_8_gram78_checked : box5620_8_gram78.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram70_right = true :=
  Tree.checkToFrom_split_eq box5620_8_gram78_run box5620_8_gram78_left_eq box5620_8_gram78_right_eq box5620_8_gram79_checked box5620_8_gram80_checked

def box5620_8_gram70 : Tree 12 := .split 1 0x9063 7 9 (-91561698861648) box5620_8_gram71 box5620_8_gram78
private theorem box5620_8_gram70_checked : box5620_8_gram70.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram64_right = true :=
  Tree.checkToFrom_split_eq box5620_8_gram70_run box5620_8_gram70_left_eq box5620_8_gram70_right_eq box5620_8_gram71_checked box5620_8_gram78_checked

def box5620_8_gram64 : Tree 12 := .split 0 0x0 3 9 (-167719813483758) box5620_8_gram65 box5620_8_gram70
private theorem box5620_8_gram64_checked : box5620_8_gram64.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram63_left = true :=
  Tree.checkToFrom_split_eq box5620_8_gram64_run box5620_8_gram64_left_eq box5620_8_gram64_right_eq box5620_8_gram65_checked box5620_8_gram70_checked

private def box5620_8_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram63_right.bind (run row5620Orientation.signs 8 0x21868194982181302130321083969286218681948062829198418031982181308062829180318396819491739321))).map Grid.toRows)
private def box5620_8_gram83_run0 : Option (Grid 12) := box5620_8_gram83_run0Rows.map Grid.ofRows
private theorem box5620_8_gram83_run0_eq : (box5620_8_gram63_right.bind (run row5620Orientation.signs 8 0x21868194982181302130321083969286218681948062829198418031982181308062829180318396819491739321)) = box5620_8_gram83_run0 := by decide +kernel

private def box5620_8_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram83_run0.bind (run row5620Orientation.signs 8 0x218681949821813021303210839692862186819480628291984180319821))).map Grid.toRows)
private def box5620_8_gram83_run8 : Option (Grid 12) := box5620_8_gram83_run8Rows.map Grid.ofRows
private theorem box5620_8_gram83_run8_eq : (box5620_8_gram83_run0.bind (run row5620Orientation.signs 8 0x218681949821813021303210839692862186819480628291984180319821)) = box5620_8_gram83_run8 := by decide +kernel

private def box5620_8_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram83_run8.bind (run row5620Orientation.signs 7 0x2186819498218130213032108396))).map Grid.toRows)
private def box5620_8_gram83_run16 : Option (Grid 12) := box5620_8_gram83_run16Rows.map Grid.ofRows
private theorem box5620_8_gram83_run16_eq : (box5620_8_gram83_run8.bind (run row5620Orientation.signs 7 0x2186819498218130213032108396)) = box5620_8_gram83_run16 := by decide +kernel

private theorem box5620_8_gram83_run : box5620_8_gram63_right.bind (run row5620Orientation.signs 23 0x21868194982181302130321083969286218681948062829198418031982181308062829180318396819491739321) = box5620_8_gram83_run16 :=
  run_from_eq row5620Orientation.signs 8 15 0x21868194982181302130321083969286218681948062829198418031982181308062829180318396819491739321 box5620_8_gram83_run0_eq (run_from_eq row5620Orientation.signs 8 7 0x218681949821813021303210839692862186819480628291984180319821 box5620_8_gram83_run8_eq (box5620_8_gram83_run16_eq))

def box5620_8_gram83 : Tree 12 := .close 23 0x21868194982181302130321083969286218681948062829198418031982181308062829180318396819491739321
private theorem box5620_8_gram83_checked : box5620_8_gram83.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram63_right = true :=
  Tree.checkToFrom_close_eq box5620_8_gram83_run (by decide +kernel)

def box5620_8_gram63 : Tree 12 := .split 0 0x0 1 9 (64666156701617) box5620_8_gram64 box5620_8_gram83
private theorem box5620_8_gram63_checked : box5620_8_gram63.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram62_left = true :=
  Tree.checkToFrom_split_eq box5620_8_gram63_run box5620_8_gram63_left_eq box5620_8_gram63_right_eq box5620_8_gram64_checked box5620_8_gram83_checked

private def box5620_8_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram62_right.bind (run row5620Orientation.signs 8 0x90767693937676939063a397937676939073))).map Grid.toRows)
private def box5620_8_gram84_run0 : Option (Grid 12) := box5620_8_gram84_run0Rows.map Grid.ofRows
private theorem box5620_8_gram84_run0_eq : (box5620_8_gram62_right.bind (run row5620Orientation.signs 8 0x90767693937676939063a397937676939073)) = box5620_8_gram84_run0 := by decide +kernel

private def box5620_8_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram84_run0.bind (run row5620Orientation.signs 1 0x9076))).map Grid.toRows)
private def box5620_8_gram84_run8 : Option (Grid 12) := box5620_8_gram84_run8Rows.map Grid.ofRows
private theorem box5620_8_gram84_run8_eq : (box5620_8_gram84_run0.bind (run row5620Orientation.signs 1 0x9076)) = box5620_8_gram84_run8 := by decide +kernel

private theorem box5620_8_gram84_run : box5620_8_gram62_right.bind (run row5620Orientation.signs 9 0x90767693937676939063a397937676939073) = box5620_8_gram84_run8 :=
  run_from_eq row5620Orientation.signs 8 1 0x90767693937676939063a397937676939073 box5620_8_gram84_run0_eq (box5620_8_gram84_run8_eq)

private def box5620_8_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram84_run8 0 0 1 9 (64666156701617) false).map Grid.toRows)
private def box5620_8_gram84_left : Option (Grid 12) := box5620_8_gram84_leftRows.map Grid.ofRows
private theorem box5620_8_gram84_left_eq : splitChild? row5620Orientation.signs box5620_8_gram84_run8 0 0 1 9 (64666156701617) false = box5620_8_gram84_left := by decide +kernel

private def box5620_8_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram84_run8 0 0 1 9 (64666156701617) true).map Grid.toRows)
private def box5620_8_gram84_right : Option (Grid 12) := box5620_8_gram84_rightRows.map Grid.ofRows
private theorem box5620_8_gram84_right_eq : splitChild? row5620Orientation.signs box5620_8_gram84_run8 0 0 1 9 (64666156701617) true = box5620_8_gram84_right := by decide +kernel

private def box5620_8_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram84_left.bind (run row5620Orientation.signs 3 0xa091a1737192))).map Grid.toRows)
private def box5620_8_gram85_run0 : Option (Grid 12) := box5620_8_gram85_run0Rows.map Grid.ofRows
private theorem box5620_8_gram85_run0_eq : (box5620_8_gram84_left.bind (run row5620Orientation.signs 3 0xa091a1737192)) = box5620_8_gram85_run0 := by decide +kernel

private theorem box5620_8_gram85_run : box5620_8_gram84_left.bind (run row5620Orientation.signs 3 0xa091a1737192) = box5620_8_gram85_run0 :=
  box5620_8_gram85_run0_eq

private def box5620_8_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram85_run0 0 0 3 9 (-160168878804980) false).map Grid.toRows)
private def box5620_8_gram85_left : Option (Grid 12) := box5620_8_gram85_leftRows.map Grid.ofRows
private theorem box5620_8_gram85_left_eq : splitChild? row5620Orientation.signs box5620_8_gram85_run0 0 0 3 9 (-160168878804980) false = box5620_8_gram85_left := by decide +kernel

private def box5620_8_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram85_run0 0 0 3 9 (-160168878804980) true).map Grid.toRows)
private def box5620_8_gram85_right : Option (Grid 12) := box5620_8_gram85_rightRows.map Grid.ofRows
private theorem box5620_8_gram85_right_eq : splitChild? row5620Orientation.signs box5620_8_gram85_run0 0 0 3 9 (-160168878804980) true = box5620_8_gram85_right := by decide +kernel

private def box5620_8_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram85_left.bind (run row5620Orientation.signs 8 0x975295a075a075907096907650a295a07690a2907290a0976097709690767693609390739763))).map Grid.toRows)
private def box5620_8_gram86_run0 : Option (Grid 12) := box5620_8_gram86_run0Rows.map Grid.ofRows
private theorem box5620_8_gram86_run0_eq : (box5620_8_gram85_left.bind (run row5620Orientation.signs 8 0x975295a075a075907096907650a295a07690a2907290a0976097709690767693609390739763)) = box5620_8_gram86_run0 := by decide +kernel

private def box5620_8_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram86_run0.bind (run row5620Orientation.signs 8 0x975295a075a075907096907650a295a07690a2907290))).map Grid.toRows)
private def box5620_8_gram86_run8 : Option (Grid 12) := box5620_8_gram86_run8Rows.map Grid.ofRows
private theorem box5620_8_gram86_run8_eq : (box5620_8_gram86_run0.bind (run row5620Orientation.signs 8 0x975295a075a075907096907650a295a07690a2907290)) = box5620_8_gram86_run8 := by decide +kernel

private def box5620_8_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram86_run8.bind (run row5620Orientation.signs 3 0x975295a075a0))).map Grid.toRows)
private def box5620_8_gram86_run16 : Option (Grid 12) := box5620_8_gram86_run16Rows.map Grid.ofRows
private theorem box5620_8_gram86_run16_eq : (box5620_8_gram86_run8.bind (run row5620Orientation.signs 3 0x975295a075a0)) = box5620_8_gram86_run16 := by decide +kernel

private theorem box5620_8_gram86_run : box5620_8_gram85_left.bind (run row5620Orientation.signs 19 0x975295a075a075907096907650a295a07690a2907290a0976097709690767693609390739763) = box5620_8_gram86_run16 :=
  run_from_eq row5620Orientation.signs 8 11 0x975295a075a075907096907650a295a07690a2907290a0976097709690767693609390739763 box5620_8_gram86_run0_eq (run_from_eq row5620Orientation.signs 8 3 0x975295a075a075907096907650a295a07690a2907290 box5620_8_gram86_run8_eq (box5620_8_gram86_run16_eq))

def box5620_8_gram86 : Tree 12 := .close 19 0x975295a075a075907096907650a295a07690a2907290a0976097709690767693609390739763
private theorem box5620_8_gram86_checked : box5620_8_gram86.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram85_left = true :=
  Tree.checkToFrom_close_eq box5620_8_gram86_run (by decide +kernel)

private def box5620_8_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram85_right.bind (run row5620Orientation.signs 8 0x983240313210827687969832439197613261729021903210917690768293769121906097719676939063))).map Grid.toRows)
private def box5620_8_gram87_run0 : Option (Grid 12) := box5620_8_gram87_run0Rows.map Grid.ofRows
private theorem box5620_8_gram87_run0_eq : (box5620_8_gram85_right.bind (run row5620Orientation.signs 8 0x983240313210827687969832439197613261729021903210917690768293769121906097719676939063)) = box5620_8_gram87_run0 := by decide +kernel

private def box5620_8_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram87_run0.bind (run row5620Orientation.signs 8 0x9832403132108276879698324391976132617290219032109176))).map Grid.toRows)
private def box5620_8_gram87_run8 : Option (Grid 12) := box5620_8_gram87_run8Rows.map Grid.ofRows
private theorem box5620_8_gram87_run8_eq : (box5620_8_gram87_run0.bind (run row5620Orientation.signs 8 0x9832403132108276879698324391976132617290219032109176)) = box5620_8_gram87_run8 := by decide +kernel

private def box5620_8_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram87_run8.bind (run row5620Orientation.signs 5 0x98324031321082768796))).map Grid.toRows)
private def box5620_8_gram87_run16 : Option (Grid 12) := box5620_8_gram87_run16Rows.map Grid.ofRows
private theorem box5620_8_gram87_run16_eq : (box5620_8_gram87_run8.bind (run row5620Orientation.signs 5 0x98324031321082768796)) = box5620_8_gram87_run16 := by decide +kernel

private theorem box5620_8_gram87_run : box5620_8_gram85_right.bind (run row5620Orientation.signs 21 0x983240313210827687969832439197613261729021903210917690768293769121906097719676939063) = box5620_8_gram87_run16 :=
  run_from_eq row5620Orientation.signs 8 13 0x983240313210827687969832439197613261729021903210917690768293769121906097719676939063 box5620_8_gram87_run0_eq (run_from_eq row5620Orientation.signs 8 5 0x9832403132108276879698324391976132617290219032109176 box5620_8_gram87_run8_eq (box5620_8_gram87_run16_eq))

private def box5620_8_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram87_run16 0 0 7 9 (-45607399955715) false).map Grid.toRows)
private def box5620_8_gram87_left : Option (Grid 12) := box5620_8_gram87_leftRows.map Grid.ofRows
private theorem box5620_8_gram87_left_eq : splitChild? row5620Orientation.signs box5620_8_gram87_run16 0 0 7 9 (-45607399955715) false = box5620_8_gram87_left := by decide +kernel

private def box5620_8_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram87_run16 0 0 7 9 (-45607399955715) true).map Grid.toRows)
private def box5620_8_gram87_right : Option (Grid 12) := box5620_8_gram87_rightRows.map Grid.ofRows
private theorem box5620_8_gram87_right_eq : splitChild? row5620Orientation.signs box5620_8_gram87_run16 0 0 7 9 (-45607399955715) true = box5620_8_gram87_right := by decide +kernel

private def box5620_8_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram87_left.bind (run row5620Orientation.signs 8 0x81628276879698323210619771968276a17332617290219061978796719690765062a39761976097))).map Grid.toRows)
private def box5620_8_gram88_run0 : Option (Grid 12) := box5620_8_gram88_run0Rows.map Grid.ofRows
private theorem box5620_8_gram88_run0_eq : (box5620_8_gram87_left.bind (run row5620Orientation.signs 8 0x81628276879698323210619771968276a17332617290219061978796719690765062a39761976097)) = box5620_8_gram88_run0 := by decide +kernel

private def box5620_8_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram88_run0.bind (run row5620Orientation.signs 8 0x81628276879698323210619771968276a173326172902190))).map Grid.toRows)
private def box5620_8_gram88_run8 : Option (Grid 12) := box5620_8_gram88_run8Rows.map Grid.ofRows
private theorem box5620_8_gram88_run8_eq : (box5620_8_gram88_run0.bind (run row5620Orientation.signs 8 0x81628276879698323210619771968276a173326172902190)) = box5620_8_gram88_run8 := by decide +kernel

private def box5620_8_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram88_run8.bind (run row5620Orientation.signs 4 0x8162827687969832))).map Grid.toRows)
private def box5620_8_gram88_run16 : Option (Grid 12) := box5620_8_gram88_run16Rows.map Grid.ofRows
private theorem box5620_8_gram88_run16_eq : (box5620_8_gram88_run8.bind (run row5620Orientation.signs 4 0x8162827687969832)) = box5620_8_gram88_run16 := by decide +kernel

private theorem box5620_8_gram88_run : box5620_8_gram87_left.bind (run row5620Orientation.signs 20 0x81628276879698323210619771968276a17332617290219061978796719690765062a39761976097) = box5620_8_gram88_run16 :=
  run_from_eq row5620Orientation.signs 8 12 0x81628276879698323210619771968276a17332617290219061978796719690765062a39761976097 box5620_8_gram88_run0_eq (run_from_eq row5620Orientation.signs 8 4 0x81628276879698323210619771968276a173326172902190 box5620_8_gram88_run8_eq (box5620_8_gram88_run16_eq))

private def box5620_8_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram88_run16 0 0 1 9 (44952375363327) false).map Grid.toRows)
private def box5620_8_gram88_left : Option (Grid 12) := box5620_8_gram88_leftRows.map Grid.ofRows
private theorem box5620_8_gram88_left_eq : splitChild? row5620Orientation.signs box5620_8_gram88_run16 0 0 1 9 (44952375363327) false = box5620_8_gram88_left := by decide +kernel

private def box5620_8_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_8_gram88_run16 0 0 1 9 (44952375363327) true).map Grid.toRows)
private def box5620_8_gram88_right : Option (Grid 12) := box5620_8_gram88_rightRows.map Grid.ofRows
private theorem box5620_8_gram88_right_eq : splitChild? row5620Orientation.signs box5620_8_gram88_run16 0 0 1 9 (44952375363327) true = box5620_8_gram88_right := by decide +kernel

private def box5620_8_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram88_left.bind (run row5620Orientation.signs 8 0x72a5a29595a2a291729192617590219061977196a17691769076a2956073716395a2a6917691a29192612190))).map Grid.toRows)
private def box5620_8_gram89_run0 : Option (Grid 12) := box5620_8_gram89_run0Rows.map Grid.ofRows
private theorem box5620_8_gram89_run0_eq : (box5620_8_gram88_left.bind (run row5620Orientation.signs 8 0x72a5a29595a2a291729192617590219061977196a17691769076a2956073716395a2a6917691a29192612190)) = box5620_8_gram89_run0 := by decide +kernel

private def box5620_8_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram89_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a2a291729192617590219061977196a17691769076a295))).map Grid.toRows)
private def box5620_8_gram89_run8 : Option (Grid 12) := box5620_8_gram89_run8Rows.map Grid.ofRows
private theorem box5620_8_gram89_run8_eq : (box5620_8_gram89_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a2a291729192617590219061977196a17691769076a295)) = box5620_8_gram89_run8 := by decide +kernel

private def box5620_8_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram89_run8.bind (run row5620Orientation.signs 6 0x72a5a29595a2a29172919261))).map Grid.toRows)
private def box5620_8_gram89_run16 : Option (Grid 12) := box5620_8_gram89_run16Rows.map Grid.ofRows
private theorem box5620_8_gram89_run16_eq : (box5620_8_gram89_run8.bind (run row5620Orientation.signs 6 0x72a5a29595a2a29172919261)) = box5620_8_gram89_run16 := by decide +kernel

private theorem box5620_8_gram89_run : box5620_8_gram88_left.bind (run row5620Orientation.signs 22 0x72a5a29595a2a291729192617590219061977196a17691769076a2956073716395a2a6917691a29192612190) = box5620_8_gram89_run16 :=
  run_from_eq row5620Orientation.signs 8 14 0x72a5a29595a2a291729192617590219061977196a17691769076a2956073716395a2a6917691a29192612190 box5620_8_gram89_run0_eq (run_from_eq row5620Orientation.signs 8 6 0x72a5a29595a2a291729192617590219061977196a17691769076a295 box5620_8_gram89_run8_eq (box5620_8_gram89_run16_eq))

def box5620_8_gram89 : Tree 12 := .close 22 0x72a5a29595a2a291729192617590219061977196a17691769076a2956073716395a2a6917691a29192612190
private theorem box5620_8_gram89_checked : box5620_8_gram89.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram88_left = true :=
  Tree.checkToFrom_close_eq box5620_8_gram89_run (by decide +kernel)

private def box5620_8_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram88_right.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a280629832829132619841219081303210b387879683969286819487b3804380629832a291829132619841803121903210b387879683969286819487b38162983282913261984121903210b387879683969286819487b3816298328291326198412190b38787968396928681948162983282919841819481629832829198414290819443914091))).map Grid.toRows)
private def box5620_8_gram90_run0 : Option (Grid 12) := box5620_8_gram90_run0Rows.map Grid.ofRows
private theorem box5620_8_gram90_run0_eq : (box5620_8_gram88_right.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a280629832829132619841219081303210b387879683969286819487b3804380629832a291829132619841803121903210b387879683969286819487b38162983282913261984121903210b387879683969286819487b3816298328291326198412190b38787968396928681948162983282919841819481629832829198414290819443914091)) = box5620_8_gram90_run0 := by decide +kernel

private def box5620_8_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram90_run0.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a280629832829132619841219081303210b387879683969286819487b3804380629832a291829132619841803121903210b387879683969286819487b38162983282913261984121903210b387879683969286819487b3816298328291326198412190b387879683969286819481629832829198418194))).map Grid.toRows)
private def box5620_8_gram90_run8 : Option (Grid 12) := box5620_8_gram90_run8Rows.map Grid.ofRows
private theorem box5620_8_gram90_run8_eq : (box5620_8_gram90_run0.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a280629832829132619841219081303210b387879683969286819487b3804380629832a291829132619841803121903210b387879683969286819487b38162983282913261984121903210b387879683969286819487b3816298328291326198412190b387879683969286819481629832829198418194)) = box5620_8_gram90_run8 := by decide +kernel

private def box5620_8_gram90_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram90_run8.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a280629832829132619841219081303210b387879683969286819487b3804380629832a291829132619841803121903210b387879683969286819487b38162983282913261984121903210b387879683969286819487b3816298328291326198412190b3878796))).map Grid.toRows)
private def box5620_8_gram90_run16 : Option (Grid 12) := box5620_8_gram90_run16Rows.map Grid.ofRows
private theorem box5620_8_gram90_run16_eq : (box5620_8_gram90_run8.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a280629832829132619841219081303210b387879683969286819487b3804380629832a291829132619841803121903210b387879683969286819487b38162983282913261984121903210b387879683969286819487b3816298328291326198412190b3878796)) = box5620_8_gram90_run16 := by decide +kernel

private def box5620_8_gram90_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram90_run16.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a280629832829132619841219081303210b387879683969286819487b3804380629832a291829132619841803121903210b387879683969286819487b38162983282913261984121903210b387879683969286819487b3))).map Grid.toRows)
private def box5620_8_gram90_run24 : Option (Grid 12) := box5620_8_gram90_run24Rows.map Grid.ofRows
private theorem box5620_8_gram90_run24_eq : (box5620_8_gram90_run16.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a280629832829132619841219081303210b387879683969286819487b3804380629832a291829132619841803121903210b387879683969286819487b38162983282913261984121903210b387879683969286819487b3)) = box5620_8_gram90_run24 := by decide +kernel

private def box5620_8_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram90_run24.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a280629832829132619841219081303210b387879683969286819487b3804380629832a291829132619841803121903210b387879683969286819487b381629832829132619841))).map Grid.toRows)
private def box5620_8_gram90_run32 : Option (Grid 12) := box5620_8_gram90_run32Rows.map Grid.ofRows
private theorem box5620_8_gram90_run32_eq : (box5620_8_gram90_run24.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a280629832829132619841219081303210b387879683969286819487b3804380629832a291829132619841803121903210b387879683969286819487b381629832829132619841)) = box5620_8_gram90_run32 := by decide +kernel

private def box5620_8_gram90_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram90_run32.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a280629832829132619841219081303210b387879683969286819487b3804380629832a291829132619841803121903210b38787968396))).map Grid.toRows)
private def box5620_8_gram90_run40 : Option (Grid 12) := box5620_8_gram90_run40Rows.map Grid.ofRows
private theorem box5620_8_gram90_run40_eq : (box5620_8_gram90_run32.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a280629832829132619841219081303210b387879683969286819487b3804380629832a291829132619841803121903210b38787968396)) = box5620_8_gram90_run40 := by decide +kernel

private def box5620_8_gram90_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram90_run40.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a280629832829132619841219081303210b387879683969286819487b3804380629832a2918291))).map Grid.toRows)
private def box5620_8_gram90_run48 : Option (Grid 12) := box5620_8_gram90_run48Rows.map Grid.ofRows
private theorem box5620_8_gram90_run48_eq : (box5620_8_gram90_run40.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a280629832829132619841219081303210b387879683969286819487b3804380629832a2918291)) = box5620_8_gram90_run48 := by decide +kernel

private def box5620_8_gram90_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram90_run48.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a280629832829132619841219081303210b38787968396))).map Grid.toRows)
private def box5620_8_gram90_run56 : Option (Grid 12) := box5620_8_gram90_run56Rows.map Grid.ofRows
private theorem box5620_8_gram90_run56_eq : (box5620_8_gram90_run48.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a280629832829132619841219081303210b38787968396)) = box5620_8_gram90_run56 := by decide +kernel

private def box5620_8_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram90_run56.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2806298328291))).map Grid.toRows)
private def box5620_8_gram90_run64 : Option (Grid 12) := box5620_8_gram90_run64Rows.map Grid.ofRows
private theorem box5620_8_gram90_run64_eq : (box5620_8_gram90_run56.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2806298328291)) = box5620_8_gram90_run64 := by decide +kernel

private def box5620_8_gram90_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram90_run64.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3))).map Grid.toRows)
private def box5620_8_gram90_run72 : Option (Grid 12) := box5620_8_gram90_run72Rows.map Grid.ofRows
private theorem box5620_8_gram90_run72_eq : (box5620_8_gram90_run64.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3)) = box5620_8_gram90_run72 := by decide +kernel

private def box5620_8_gram90_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram90_run72.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b387))).map Grid.toRows)
private def box5620_8_gram90_run80 : Option (Grid 12) := box5620_8_gram90_run80Rows.map Grid.ofRows
private theorem box5620_8_gram90_run80_eq : (box5620_8_gram90_run72.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b387)) = box5620_8_gram90_run80 := by decide +kernel

private def box5620_8_gram90_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram90_run80.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832))).map Grid.toRows)
private def box5620_8_gram90_run88 : Option (Grid 12) := box5620_8_gram90_run88Rows.map Grid.ofRows
private theorem box5620_8_gram90_run88_eq : (box5620_8_gram90_run80.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832)) = box5620_8_gram90_run88 := by decide +kernel

private def box5620_8_gram90_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram90_run88.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3))).map Grid.toRows)
private def box5620_8_gram90_run96 : Option (Grid 12) := box5620_8_gram90_run96Rows.map Grid.ofRows
private theorem box5620_8_gram90_run96_eq : (box5620_8_gram90_run88.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3)) = box5620_8_gram90_run96 := by decide +kernel

private def box5620_8_gram90_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram90_run96.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b387))).map Grid.toRows)
private def box5620_8_gram90_run104 : Option (Grid 12) := box5620_8_gram90_run104Rows.map Grid.ofRows
private theorem box5620_8_gram90_run104_eq : (box5620_8_gram90_run96.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b387)) = box5620_8_gram90_run104 := by decide +kernel

private def box5620_8_gram90_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram90_run104.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832))).map Grid.toRows)
private def box5620_8_gram90_run112 : Option (Grid 12) := box5620_8_gram90_run112Rows.map Grid.ofRows
private theorem box5620_8_gram90_run112_eq : (box5620_8_gram90_run104.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832)) = box5620_8_gram90_run112 := by decide +kernel

private def box5620_8_gram90_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram90_run112.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3))).map Grid.toRows)
private def box5620_8_gram90_run120 : Option (Grid 12) := box5620_8_gram90_run120Rows.map Grid.ofRows
private theorem box5620_8_gram90_run120_eq : (box5620_8_gram90_run112.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3)) = box5620_8_gram90_run120 := by decide +kernel

private def box5620_8_gram90_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram90_run120.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b387))).map Grid.toRows)
private def box5620_8_gram90_run128 : Option (Grid 12) := box5620_8_gram90_run128Rows.map Grid.ofRows
private theorem box5620_8_gram90_run128_eq : (box5620_8_gram90_run120.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b387)) = box5620_8_gram90_run128 := by decide +kernel

private def box5620_8_gram90_run136Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram90_run128.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291))).map Grid.toRows)
private def box5620_8_gram90_run136 : Option (Grid 12) := box5620_8_gram90_run136Rows.map Grid.ofRows
private theorem box5620_8_gram90_run136_eq : (box5620_8_gram90_run128.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291)) = box5620_8_gram90_run136 := by decide +kernel

private def box5620_8_gram90_run144Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram90_run136.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3))).map Grid.toRows)
private def box5620_8_gram90_run144 : Option (Grid 12) := box5620_8_gram90_run144Rows.map Grid.ofRows
private theorem box5620_8_gram90_run144_eq : (box5620_8_gram90_run136.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3)) = box5620_8_gram90_run144 := by decide +kernel

private def box5620_8_gram90_run152Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram90_run144.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b3878796))).map Grid.toRows)
private def box5620_8_gram90_run152 : Option (Grid 12) := box5620_8_gram90_run152Rows.map Grid.ofRows
private theorem box5620_8_gram90_run152_eq : (box5620_8_gram90_run144.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b3878796)) = box5620_8_gram90_run152 := by decide +kernel

private def box5620_8_gram90_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram90_run152.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971))).map Grid.toRows)
private def box5620_8_gram90_run160 : Option (Grid 12) := box5620_8_gram90_run160Rows.map Grid.ofRows
private theorem box5620_8_gram90_run160_eq : (box5620_8_gram90_run152.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971)) = box5620_8_gram90_run160 := by decide +kernel

private def box5620_8_gram90_run168Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram90_run160.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192))).map Grid.toRows)
private def box5620_8_gram90_run168 : Option (Grid 12) := box5620_8_gram90_run168Rows.map Grid.ofRows
private theorem box5620_8_gram90_run168_eq : (box5620_8_gram90_run160.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192)) = box5620_8_gram90_run168 := by decide +kernel

private def box5620_8_gram90_run176Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram90_run168.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796))).map Grid.toRows)
private def box5620_8_gram90_run176 : Option (Grid 12) := box5620_8_gram90_run176Rows.map Grid.ofRows
private theorem box5620_8_gram90_run176_eq : (box5620_8_gram90_run168.bind (run row5620Orientation.signs 8 0xb972b291b981b9719841729098702130321072b871b8b19881b78796)) = box5620_8_gram90_run176 := by decide +kernel

private def box5620_8_gram90_run184Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram90_run176.bind (run row5620Orientation.signs 6 0xb972b291b981b97198417290))).map Grid.toRows)
private def box5620_8_gram90_run184 : Option (Grid 12) := box5620_8_gram90_run184Rows.map Grid.ofRows
private theorem box5620_8_gram90_run184_eq : (box5620_8_gram90_run176.bind (run row5620Orientation.signs 6 0xb972b291b981b97198417290)) = box5620_8_gram90_run184 := by decide +kernel

private theorem box5620_8_gram90_run : box5620_8_gram88_right.bind (run row5620Orientation.signs 190 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a280629832829132619841219081303210b387879683969286819487b3804380629832a291829132619841803121903210b387879683969286819487b38162983282913261984121903210b387879683969286819487b3816298328291326198412190b38787968396928681948162983282919841819481629832829198414290819443914091) = box5620_8_gram90_run184 :=
  run_from_eq row5620Orientation.signs 8 182 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a280629832829132619841219081303210b387879683969286819487b3804380629832a291829132619841803121903210b387879683969286819487b38162983282913261984121903210b387879683969286819487b3816298328291326198412190b38787968396928681948162983282919841819481629832829198414290819443914091 box5620_8_gram90_run0_eq (run_from_eq row5620Orientation.signs 8 174 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a280629832829132619841219081303210b387879683969286819487b3804380629832a291829132619841803121903210b387879683969286819487b38162983282913261984121903210b387879683969286819487b3816298328291326198412190b387879683969286819481629832829198418194 box5620_8_gram90_run8_eq (run_from_eq row5620Orientation.signs 8 166 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a280629832829132619841219081303210b387879683969286819487b3804380629832a291829132619841803121903210b387879683969286819487b38162983282913261984121903210b387879683969286819487b3816298328291326198412190b3878796 box5620_8_gram90_run16_eq (run_from_eq row5620Orientation.signs 8 158 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a280629832829132619841219081303210b387879683969286819487b3804380629832a291829132619841803121903210b387879683969286819487b38162983282913261984121903210b387879683969286819487b3 box5620_8_gram90_run24_eq (run_from_eq row5620Orientation.signs 8 150 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a280629832829132619841219081303210b387879683969286819487b3804380629832a291829132619841803121903210b387879683969286819487b381629832829132619841 box5620_8_gram90_run32_eq (run_from_eq row5620Orientation.signs 8 142 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a280629832829132619841219081303210b387879683969286819487b3804380629832a291829132619841803121903210b38787968396 box5620_8_gram90_run40_eq (run_from_eq row5620Orientation.signs 8 134 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a280629832829132619841219081303210b387879683969286819487b3804380629832a2918291 box5620_8_gram90_run48_eq (run_from_eq row5620Orientation.signs 8 126 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a280629832829132619841219081303210b38787968396 box5620_8_gram90_run56_eq (run_from_eq row5620Orientation.signs 8 118 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2806298328291 box5620_8_gram90_run64_eq (run_from_eq row5620Orientation.signs 8 110 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3 box5620_8_gram90_run72_eq (run_from_eq row5620Orientation.signs 8 102 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b387 box5620_8_gram90_run80_eq (run_from_eq row5620Orientation.signs 8 94 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832 box5620_8_gram90_run88_eq (run_from_eq row5620Orientation.signs 8 86 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3 box5620_8_gram90_run96_eq (run_from_eq row5620Orientation.signs 8 78 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b387 box5620_8_gram90_run104_eq (run_from_eq row5620Orientation.signs 8 70 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832 box5620_8_gram90_run112_eq (run_from_eq row5620Orientation.signs 8 62 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3 box5620_8_gram90_run120_eq (run_from_eq row5620Orientation.signs 8 54 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b387 box5620_8_gram90_run128_eq (run_from_eq row5620Orientation.signs 8 46 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291 box5620_8_gram90_run136_eq (run_from_eq row5620Orientation.signs 8 38 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3 box5620_8_gram90_run144_eq (run_from_eq row5620Orientation.signs 8 30 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b3878796 box5620_8_gram90_run152_eq (run_from_eq row5620Orientation.signs 8 22 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971 box5620_8_gram90_run160_eq (run_from_eq row5620Orientation.signs 8 14 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192 box5620_8_gram90_run168_eq (run_from_eq row5620Orientation.signs 8 6 0xb972b291b981b9719841729098702130321072b871b8b19881b78796 box5620_8_gram90_run176_eq (box5620_8_gram90_run184_eq)))))))))))))))))))))))

def box5620_8_gram90 : Tree 12 := .close 190 0xb972b291b981b9719841729098702130321072b871b8b19881b78796329692868294819487b34283b183b192b97280629832b291829142914381b971984172902190987081303210b387879683963296928672a5a2958194b98487b3b483b183804395a2b19280629832b291a291829143819841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a2b19280629832b291a29182919841219081303210b3878796839632969286a2958194b98487b3b483b183b973804395a280629832829132619841219081303210b387879683969286819487b3804380629832a291829132619841803121903210b387879683969286819487b38162983282913261984121903210b387879683969286819487b3816298328291326198412190b38787968396928681948162983282919841819481629832829198414290819443914091
private theorem box5620_8_gram90_checked : box5620_8_gram90.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram88_right = true :=
  Tree.checkToFrom_close_eq box5620_8_gram90_run (by decide +kernel)

def box5620_8_gram88 : Tree 12 := .split 20 0x81628276879698323210619771968276a17332617290219061978796719690765062a39761976097 1 9 (44952375363327) box5620_8_gram89 box5620_8_gram90
private theorem box5620_8_gram88_checked : box5620_8_gram88.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram87_left = true :=
  Tree.checkToFrom_split_eq box5620_8_gram88_run box5620_8_gram88_left_eq box5620_8_gram88_right_eq box5620_8_gram89_checked box5620_8_gram90_checked

private def box5620_8_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram87_right.bind (run row5620Orientation.signs 8 0x6210619771962194428382634391429197619261326160314290219083b7619787967196927691769076617390736073716376917290))).map Grid.toRows)
private def box5620_8_gram91_run0 : Option (Grid 12) := box5620_8_gram91_run0Rows.map Grid.ofRows
private theorem box5620_8_gram91_run0_eq : (box5620_8_gram87_right.bind (run row5620Orientation.signs 8 0x6210619771962194428382634391429197619261326160314290219083b7619787967196927691769076617390736073716376917290)) = box5620_8_gram91_run0 := by decide +kernel

private def box5620_8_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram91_run0.bind (run row5620Orientation.signs 8 0x6210619771962194428382634391429197619261326160314290219083b76197879671969276))).map Grid.toRows)
private def box5620_8_gram91_run8 : Option (Grid 12) := box5620_8_gram91_run8Rows.map Grid.ofRows
private theorem box5620_8_gram91_run8_eq : (box5620_8_gram91_run0.bind (run row5620Orientation.signs 8 0x6210619771962194428382634391429197619261326160314290219083b76197879671969276)) = box5620_8_gram91_run8 := by decide +kernel

private def box5620_8_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram91_run8.bind (run row5620Orientation.signs 8 0x62106197719621944283826343914291976192613261))).map Grid.toRows)
private def box5620_8_gram91_run16 : Option (Grid 12) := box5620_8_gram91_run16Rows.map Grid.ofRows
private theorem box5620_8_gram91_run16_eq : (box5620_8_gram91_run8.bind (run row5620Orientation.signs 8 0x62106197719621944283826343914291976192613261)) = box5620_8_gram91_run16 := by decide +kernel

private def box5620_8_gram91_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram91_run16.bind (run row5620Orientation.signs 3 0x621061977196))).map Grid.toRows)
private def box5620_8_gram91_run24 : Option (Grid 12) := box5620_8_gram91_run24Rows.map Grid.ofRows
private theorem box5620_8_gram91_run24_eq : (box5620_8_gram91_run16.bind (run row5620Orientation.signs 3 0x621061977196)) = box5620_8_gram91_run24 := by decide +kernel

private theorem box5620_8_gram91_run : box5620_8_gram87_right.bind (run row5620Orientation.signs 27 0x6210619771962194428382634391429197619261326160314290219083b7619787967196927691769076617390736073716376917290) = box5620_8_gram91_run24 :=
  run_from_eq row5620Orientation.signs 8 19 0x6210619771962194428382634391429197619261326160314290219083b7619787967196927691769076617390736073716376917290 box5620_8_gram91_run0_eq (run_from_eq row5620Orientation.signs 8 11 0x6210619771962194428382634391429197619261326160314290219083b76197879671969276 box5620_8_gram91_run8_eq (run_from_eq row5620Orientation.signs 8 3 0x62106197719621944283826343914291976192613261 box5620_8_gram91_run16_eq (box5620_8_gram91_run24_eq)))

def box5620_8_gram91 : Tree 12 := .close 27 0x6210619771962194428382634391429197619261326160314290219083b7619787967196927691769076617390736073716376917290
private theorem box5620_8_gram91_checked : box5620_8_gram91.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram87_right = true :=
  Tree.checkToFrom_close_eq box5620_8_gram91_run (by decide +kernel)

def box5620_8_gram87 : Tree 12 := .split 21 0x983240313210827687969832439197613261729021903210917690768293769121906097719676939063 7 9 (-45607399955715) box5620_8_gram88 box5620_8_gram91
private theorem box5620_8_gram87_checked : box5620_8_gram87.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram85_right = true :=
  Tree.checkToFrom_split_eq box5620_8_gram87_run box5620_8_gram87_left_eq box5620_8_gram87_right_eq box5620_8_gram88_checked box5620_8_gram91_checked

def box5620_8_gram85 : Tree 12 := .split 3 0xa091a1737192 3 9 (-160168878804980) box5620_8_gram86 box5620_8_gram87
private theorem box5620_8_gram85_checked : box5620_8_gram85.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram84_left = true :=
  Tree.checkToFrom_split_eq box5620_8_gram85_run box5620_8_gram85_left_eq box5620_8_gram85_right_eq box5620_8_gram86_checked box5620_8_gram87_checked

private def box5620_8_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram84_right.bind (run row5620Orientation.signs 8 0x321021868194982121303210218681948291984198218130806282918031839681949321))).map Grid.toRows)
private def box5620_8_gram92_run0 : Option (Grid 12) := box5620_8_gram92_run0Rows.map Grid.ofRows
private theorem box5620_8_gram92_run0_eq : (box5620_8_gram84_right.bind (run row5620Orientation.signs 8 0x321021868194982121303210218681948291984198218130806282918031839681949321)) = box5620_8_gram92_run0 := by decide +kernel

private def box5620_8_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram92_run0.bind (run row5620Orientation.signs 8 0x3210218681949821213032102186819482919841))).map Grid.toRows)
private def box5620_8_gram92_run8 : Option (Grid 12) := box5620_8_gram92_run8Rows.map Grid.ofRows
private theorem box5620_8_gram92_run8_eq : (box5620_8_gram92_run0.bind (run row5620Orientation.signs 8 0x3210218681949821213032102186819482919841)) = box5620_8_gram92_run8 := by decide +kernel

private def box5620_8_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_8_gram92_run8.bind (run row5620Orientation.signs 2 0x32102186))).map Grid.toRows)
private def box5620_8_gram92_run16 : Option (Grid 12) := box5620_8_gram92_run16Rows.map Grid.ofRows
private theorem box5620_8_gram92_run16_eq : (box5620_8_gram92_run8.bind (run row5620Orientation.signs 2 0x32102186)) = box5620_8_gram92_run16 := by decide +kernel

private theorem box5620_8_gram92_run : box5620_8_gram84_right.bind (run row5620Orientation.signs 18 0x321021868194982121303210218681948291984198218130806282918031839681949321) = box5620_8_gram92_run16 :=
  run_from_eq row5620Orientation.signs 8 10 0x321021868194982121303210218681948291984198218130806282918031839681949321 box5620_8_gram92_run0_eq (run_from_eq row5620Orientation.signs 8 2 0x3210218681949821213032102186819482919841 box5620_8_gram92_run8_eq (box5620_8_gram92_run16_eq))

def box5620_8_gram92 : Tree 12 := .close 18 0x321021868194982121303210218681948291984198218130806282918031839681949321
private theorem box5620_8_gram92_checked : box5620_8_gram92.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram84_right = true :=
  Tree.checkToFrom_close_eq box5620_8_gram92_run (by decide +kernel)

def box5620_8_gram84 : Tree 12 := .split 9 0x90767693937676939063a397937676939073 1 9 (64666156701617) box5620_8_gram85 box5620_8_gram92
private theorem box5620_8_gram84_checked : box5620_8_gram84.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram62_right = true :=
  Tree.checkToFrom_split_eq box5620_8_gram84_run box5620_8_gram84_left_eq box5620_8_gram84_right_eq box5620_8_gram85_checked box5620_8_gram92_checked

def box5620_8_gram62 : Tree 12 := .split 3 0x726390739843 7 9 (-68451477373796) box5620_8_gram63 box5620_8_gram84
theorem box5620_8_gram62_checked : box5620_8_gram62.checkToFrom row5620Orientation.signs (fun _ => false) box5620_8_gram61_left = true :=
  Tree.checkToFrom_split_eq box5620_8_gram62_run box5620_8_gram62_left_eq box5620_8_gram62_right_eq box5620_8_gram63_checked box5620_8_gram84_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
