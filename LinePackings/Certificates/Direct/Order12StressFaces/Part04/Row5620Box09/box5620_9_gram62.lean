module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5620Box09.Bounds

/-! # Gram checks for row 5620 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5620_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram61_left.bind (run row5620Orientation.signs 3 0x726390739843))).map Grid.toRows)
private def box5620_9_gram62_run0 : Option (Grid 12) := box5620_9_gram62_run0Rows.map Grid.ofRows
private theorem box5620_9_gram62_run0_eq : (box5620_9_gram61_left.bind (run row5620Orientation.signs 3 0x726390739843)) = box5620_9_gram62_run0 := by decide +kernel

private theorem box5620_9_gram62_run : box5620_9_gram61_left.bind (run row5620Orientation.signs 3 0x726390739843) = box5620_9_gram62_run0 :=
  box5620_9_gram62_run0_eq

private def box5620_9_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram62_run0 0 0 7 9 (-69358615698396) false).map Grid.toRows)
private def box5620_9_gram62_left : Option (Grid 12) := box5620_9_gram62_leftRows.map Grid.ofRows
private theorem box5620_9_gram62_left_eq : splitChild? row5620Orientation.signs box5620_9_gram62_run0 0 0 7 9 (-69358615698396) false = box5620_9_gram62_left := by decide +kernel

private def box5620_9_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram62_run0 0 0 7 9 (-69358615698396) true).map Grid.toRows)
private def box5620_9_gram62_right : Option (Grid 12) := box5620_9_gram62_rightRows.map Grid.ofRows
private theorem box5620_9_gram62_right_eq : splitChild? row5620Orientation.signs box5620_9_gram62_run0 0 0 7 9 (-69358615698396) true = box5620_9_gram62_right := by decide +kernel

private theorem box5620_9_gram63_run : box5620_9_gram62_left.bind (run row5620Orientation.signs 0 0x0) = box5620_9_gram62_left :=
  run_from_zero row5620Orientation.signs 0 box5620_9_gram62_left

private def box5620_9_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram62_left 0 0 1 9 (65390315839521) false).map Grid.toRows)
private def box5620_9_gram63_left : Option (Grid 12) := box5620_9_gram63_leftRows.map Grid.ofRows
private theorem box5620_9_gram63_left_eq : splitChild? row5620Orientation.signs box5620_9_gram62_left 0 0 1 9 (65390315839521) false = box5620_9_gram63_left := by decide +kernel

private def box5620_9_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram62_left 0 0 1 9 (65390315839521) true).map Grid.toRows)
private def box5620_9_gram63_right : Option (Grid 12) := box5620_9_gram63_rightRows.map Grid.ofRows
private theorem box5620_9_gram63_right_eq : splitChild? row5620Orientation.signs box5620_9_gram62_left 0 0 1 9 (65390315839521) true = box5620_9_gram63_right := by decide +kernel

private theorem box5620_9_gram64_run : box5620_9_gram63_left.bind (run row5620Orientation.signs 0 0x0) = box5620_9_gram63_left :=
  run_from_zero row5620Orientation.signs 0 box5620_9_gram63_left

private def box5620_9_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram63_left 0 0 3 9 (-168056585588213) false).map Grid.toRows)
private def box5620_9_gram64_left : Option (Grid 12) := box5620_9_gram64_leftRows.map Grid.ofRows
private theorem box5620_9_gram64_left_eq : splitChild? row5620Orientation.signs box5620_9_gram63_left 0 0 3 9 (-168056585588213) false = box5620_9_gram64_left := by decide +kernel

private def box5620_9_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram63_left 0 0 3 9 (-168056585588213) true).map Grid.toRows)
private def box5620_9_gram64_right : Option (Grid 12) := box5620_9_gram64_rightRows.map Grid.ofRows
private theorem box5620_9_gram64_right_eq : splitChild? row5620Orientation.signs box5620_9_gram63_left 0 0 3 9 (-168056585588213) true = box5620_9_gram64_right := by decide +kernel

private def box5620_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram64_left.bind (run row5620Orientation.signs 2 0x90739063))).map Grid.toRows)
private def box5620_9_gram65_run0 : Option (Grid 12) := box5620_9_gram65_run0Rows.map Grid.ofRows
private theorem box5620_9_gram65_run0_eq : (box5620_9_gram64_left.bind (run row5620Orientation.signs 2 0x90739063)) = box5620_9_gram65_run0 := by decide +kernel

private theorem box5620_9_gram65_run : box5620_9_gram64_left.bind (run row5620Orientation.signs 2 0x90739063) = box5620_9_gram65_run0 :=
  box5620_9_gram65_run0_eq

private def box5620_9_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram65_run0 0 0 7 9 (-92379220116637) false).map Grid.toRows)
private def box5620_9_gram65_left : Option (Grid 12) := box5620_9_gram65_leftRows.map Grid.ofRows
private theorem box5620_9_gram65_left_eq : splitChild? row5620Orientation.signs box5620_9_gram65_run0 0 0 7 9 (-92379220116637) false = box5620_9_gram65_left := by decide +kernel

private def box5620_9_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram65_run0 0 0 7 9 (-92379220116637) true).map Grid.toRows)
private def box5620_9_gram65_right : Option (Grid 12) := box5620_9_gram65_rightRows.map Grid.ofRows
private theorem box5620_9_gram65_right_eq : splitChild? row5620Orientation.signs box5620_9_gram65_run0 0 0 7 9 (-92379220116637) true = box5620_9_gram65_right := by decide +kernel

private def box5620_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram65_left.bind (run row5620Orientation.signs 6 0xa173a063a697a39771967693))).map Grid.toRows)
private def box5620_9_gram66_run0 : Option (Grid 12) := box5620_9_gram66_run0Rows.map Grid.ofRows
private theorem box5620_9_gram66_run0_eq : (box5620_9_gram65_left.bind (run row5620Orientation.signs 6 0xa173a063a697a39771967693)) = box5620_9_gram66_run0 := by decide +kernel

private theorem box5620_9_gram66_run : box5620_9_gram65_left.bind (run row5620Orientation.signs 6 0xa173a063a697a39771967693) = box5620_9_gram66_run0 :=
  box5620_9_gram66_run0_eq

private def box5620_9_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram66_run0 0 0 3 9 (-187769413898027) false).map Grid.toRows)
private def box5620_9_gram66_left : Option (Grid 12) := box5620_9_gram66_leftRows.map Grid.ofRows
private theorem box5620_9_gram66_left_eq : splitChild? row5620Orientation.signs box5620_9_gram66_run0 0 0 3 9 (-187769413898027) false = box5620_9_gram66_left := by decide +kernel

private def box5620_9_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram66_run0 0 0 3 9 (-187769413898027) true).map Grid.toRows)
private def box5620_9_gram66_right : Option (Grid 12) := box5620_9_gram66_rightRows.map Grid.ofRows
private theorem box5620_9_gram66_right_eq : splitChild? row5620Orientation.signs box5620_9_gram66_run0 0 0 3 9 (-187769413898027) true = box5620_9_gram66_right := by decide +kernel

private def box5620_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram66_left.bind (run row5620Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5620_9_gram67_run0 : Option (Grid 12) := box5620_9_gram67_run0Rows.map Grid.ofRows
private theorem box5620_9_gram67_run0_eq : (box5620_9_gram66_left.bind (run row5620Orientation.signs 1 0x9031)) = box5620_9_gram67_run0 := by decide +kernel

private theorem box5620_9_gram67_run : box5620_9_gram66_left.bind (run row5620Orientation.signs 1 0x9031) = box5620_9_gram67_run0 :=
  box5620_9_gram67_run0_eq

def box5620_9_gram67 : Tree 12 := .close 1 0x9031
private theorem box5620_9_gram67_checked : box5620_9_gram67.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram66_left = true :=
  Tree.checkToFrom_close_eq box5620_9_gram67_run (by decide +kernel)

private def box5620_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram66_right.bind (run row5620Orientation.signs 8 0x72a57590a29772a5a29595a250a2a092a29772a575907290a29772a5a29595a27590a295904395a25062a2919261403172902190a176a295716395a265924391a29192612190a697a0976097a1767693409391739063))).map Grid.toRows)
private def box5620_9_gram68_run0 : Option (Grid 12) := box5620_9_gram68_run0Rows.map Grid.ofRows
private theorem box5620_9_gram68_run0_eq : (box5620_9_gram66_right.bind (run row5620Orientation.signs 8 0x72a57590a29772a5a29595a250a2a092a29772a575907290a29772a5a29595a27590a295904395a25062a2919261403172902190a176a295716395a265924391a29192612190a697a0976097a1767693409391739063)) = box5620_9_gram68_run0 := by decide +kernel

private def box5620_9_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram68_run0.bind (run row5620Orientation.signs 8 0x72a57590a29772a5a29595a250a2a092a29772a575907290a29772a5a29595a27590a295904395a25062a2919261403172902190a176a295716395a265924391a29192612190))).map Grid.toRows)
private def box5620_9_gram68_run8 : Option (Grid 12) := box5620_9_gram68_run8Rows.map Grid.ofRows
private theorem box5620_9_gram68_run8_eq : (box5620_9_gram68_run0.bind (run row5620Orientation.signs 8 0x72a57590a29772a5a29595a250a2a092a29772a575907290a29772a5a29595a27590a295904395a25062a2919261403172902190a176a295716395a265924391a29192612190)) = box5620_9_gram68_run8 := by decide +kernel

private def box5620_9_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram68_run8.bind (run row5620Orientation.signs 8 0x72a57590a29772a5a29595a250a2a092a29772a575907290a29772a5a29595a27590a295904395a25062a2919261403172902190a176))).map Grid.toRows)
private def box5620_9_gram68_run16 : Option (Grid 12) := box5620_9_gram68_run16Rows.map Grid.ofRows
private theorem box5620_9_gram68_run16_eq : (box5620_9_gram68_run8.bind (run row5620Orientation.signs 8 0x72a57590a29772a5a29595a250a2a092a29772a575907290a29772a5a29595a27590a295904395a25062a2919261403172902190a176)) = box5620_9_gram68_run16 := by decide +kernel

private def box5620_9_gram68_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram68_run16.bind (run row5620Orientation.signs 8 0x72a57590a29772a5a29595a250a2a092a29772a575907290a29772a5a29595a27590a2959043))).map Grid.toRows)
private def box5620_9_gram68_run24 : Option (Grid 12) := box5620_9_gram68_run24Rows.map Grid.ofRows
private theorem box5620_9_gram68_run24_eq : (box5620_9_gram68_run16.bind (run row5620Orientation.signs 8 0x72a57590a29772a5a29595a250a2a092a29772a575907290a29772a5a29595a27590a2959043)) = box5620_9_gram68_run24 := by decide +kernel

private def box5620_9_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram68_run24.bind (run row5620Orientation.signs 8 0x72a57590a29772a5a29595a250a2a092a29772a57590))).map Grid.toRows)
private def box5620_9_gram68_run32 : Option (Grid 12) := box5620_9_gram68_run32Rows.map Grid.ofRows
private theorem box5620_9_gram68_run32_eq : (box5620_9_gram68_run24.bind (run row5620Orientation.signs 8 0x72a57590a29772a5a29595a250a2a092a29772a57590)) = box5620_9_gram68_run32 := by decide +kernel

private def box5620_9_gram68_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram68_run32.bind (run row5620Orientation.signs 3 0x72a57590a297))).map Grid.toRows)
private def box5620_9_gram68_run40 : Option (Grid 12) := box5620_9_gram68_run40Rows.map Grid.ofRows
private theorem box5620_9_gram68_run40_eq : (box5620_9_gram68_run32.bind (run row5620Orientation.signs 3 0x72a57590a297)) = box5620_9_gram68_run40 := by decide +kernel

private theorem box5620_9_gram68_run : box5620_9_gram66_right.bind (run row5620Orientation.signs 43 0x72a57590a29772a5a29595a250a2a092a29772a575907290a29772a5a29595a27590a295904395a25062a2919261403172902190a176a295716395a265924391a29192612190a697a0976097a1767693409391739063) = box5620_9_gram68_run40 :=
  run_from_eq row5620Orientation.signs 8 35 0x72a57590a29772a5a29595a250a2a092a29772a575907290a29772a5a29595a27590a295904395a25062a2919261403172902190a176a295716395a265924391a29192612190a697a0976097a1767693409391739063 box5620_9_gram68_run0_eq (run_from_eq row5620Orientation.signs 8 27 0x72a57590a29772a5a29595a250a2a092a29772a575907290a29772a5a29595a27590a295904395a25062a2919261403172902190a176a295716395a265924391a29192612190 box5620_9_gram68_run8_eq (run_from_eq row5620Orientation.signs 8 19 0x72a57590a29772a5a29595a250a2a092a29772a575907290a29772a5a29595a27590a295904395a25062a2919261403172902190a176 box5620_9_gram68_run16_eq (run_from_eq row5620Orientation.signs 8 11 0x72a57590a29772a5a29595a250a2a092a29772a575907290a29772a5a29595a27590a2959043 box5620_9_gram68_run24_eq (run_from_eq row5620Orientation.signs 8 3 0x72a57590a29772a5a29595a250a2a092a29772a57590 box5620_9_gram68_run32_eq (box5620_9_gram68_run40_eq)))))

def box5620_9_gram68 : Tree 12 := .close 43 0x72a57590a29772a5a29595a250a2a092a29772a575907290a29772a5a29595a27590a295904395a25062a2919261403172902190a176a295716395a265924391a29192612190a697a0976097a1767693409391739063
private theorem box5620_9_gram68_checked : box5620_9_gram68.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram66_right = true :=
  Tree.checkToFrom_close_eq box5620_9_gram68_run (by decide +kernel)

def box5620_9_gram66 : Tree 12 := .split 6 0xa173a063a697a39771967693 3 9 (-187769413898027) box5620_9_gram67 box5620_9_gram68
private theorem box5620_9_gram66_checked : box5620_9_gram66.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram65_left = true :=
  Tree.checkToFrom_split_eq box5620_9_gram66_run box5620_9_gram66_left_eq box5620_9_gram66_right_eq box5620_9_gram67_checked box5620_9_gram68_checked

private def box5620_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram65_right.bind (run row5620Orientation.signs 8 0x9720907672a5a295769395a27092926175909310a29772a5916395a2509292617590729021906130a2976097907672a5a295769395a25092926172909310a297907672a5a2957693916395a292617290219061309310a29760979076769391637290613093106097907676939073))).map Grid.toRows)
private def box5620_9_gram69_run0 : Option (Grid 12) := box5620_9_gram69_run0Rows.map Grid.ofRows
private theorem box5620_9_gram69_run0_eq : (box5620_9_gram65_right.bind (run row5620Orientation.signs 8 0x9720907672a5a295769395a27092926175909310a29772a5916395a2509292617590729021906130a2976097907672a5a295769395a25092926172909310a297907672a5a2957693916395a292617290219061309310a29760979076769391637290613093106097907676939073)) = box5620_9_gram69_run0 := by decide +kernel

private def box5620_9_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram69_run0.bind (run row5620Orientation.signs 8 0x9720907672a5a295769395a27092926175909310a29772a5916395a2509292617590729021906130a2976097907672a5a295769395a25092926172909310a297907672a5a2957693916395a292617290219061309310a297609790767693))).map Grid.toRows)
private def box5620_9_gram69_run8 : Option (Grid 12) := box5620_9_gram69_run8Rows.map Grid.ofRows
private theorem box5620_9_gram69_run8_eq : (box5620_9_gram69_run0.bind (run row5620Orientation.signs 8 0x9720907672a5a295769395a27092926175909310a29772a5916395a2509292617590729021906130a2976097907672a5a295769395a25092926172909310a297907672a5a2957693916395a292617290219061309310a297609790767693)) = box5620_9_gram69_run8 := by decide +kernel

private def box5620_9_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram69_run8.bind (run row5620Orientation.signs 8 0x9720907672a5a295769395a27092926175909310a29772a5916395a2509292617590729021906130a2976097907672a5a295769395a25092926172909310a297907672a5a2957693916395a29261))).map Grid.toRows)
private def box5620_9_gram69_run16 : Option (Grid 12) := box5620_9_gram69_run16Rows.map Grid.ofRows
private theorem box5620_9_gram69_run16_eq : (box5620_9_gram69_run8.bind (run row5620Orientation.signs 8 0x9720907672a5a295769395a27092926175909310a29772a5916395a2509292617590729021906130a2976097907672a5a295769395a25092926172909310a297907672a5a2957693916395a29261)) = box5620_9_gram69_run16 := by decide +kernel

private def box5620_9_gram69_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram69_run16.bind (run row5620Orientation.signs 8 0x9720907672a5a295769395a27092926175909310a29772a5916395a2509292617590729021906130a2976097907672a5a295769395a25092926172909310))).map Grid.toRows)
private def box5620_9_gram69_run24 : Option (Grid 12) := box5620_9_gram69_run24Rows.map Grid.ofRows
private theorem box5620_9_gram69_run24_eq : (box5620_9_gram69_run16.bind (run row5620Orientation.signs 8 0x9720907672a5a295769395a27092926175909310a29772a5916395a2509292617590729021906130a2976097907672a5a295769395a25092926172909310)) = box5620_9_gram69_run24 := by decide +kernel

private def box5620_9_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram69_run24.bind (run row5620Orientation.signs 8 0x9720907672a5a295769395a27092926175909310a29772a5916395a2509292617590729021906130a29760979076))).map Grid.toRows)
private def box5620_9_gram69_run32 : Option (Grid 12) := box5620_9_gram69_run32Rows.map Grid.ofRows
private theorem box5620_9_gram69_run32_eq : (box5620_9_gram69_run24.bind (run row5620Orientation.signs 8 0x9720907672a5a295769395a27092926175909310a29772a5916395a2509292617590729021906130a29760979076)) = box5620_9_gram69_run32 := by decide +kernel

private def box5620_9_gram69_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram69_run32.bind (run row5620Orientation.signs 8 0x9720907672a5a295769395a27092926175909310a29772a5916395a25092))).map Grid.toRows)
private def box5620_9_gram69_run40 : Option (Grid 12) := box5620_9_gram69_run40Rows.map Grid.ofRows
private theorem box5620_9_gram69_run40_eq : (box5620_9_gram69_run32.bind (run row5620Orientation.signs 8 0x9720907672a5a295769395a27092926175909310a29772a5916395a25092)) = box5620_9_gram69_run40 := by decide +kernel

private def box5620_9_gram69_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram69_run40.bind (run row5620Orientation.signs 7 0x9720907672a5a295769395a27092))).map Grid.toRows)
private def box5620_9_gram69_run48 : Option (Grid 12) := box5620_9_gram69_run48Rows.map Grid.ofRows
private theorem box5620_9_gram69_run48_eq : (box5620_9_gram69_run40.bind (run row5620Orientation.signs 7 0x9720907672a5a295769395a27092)) = box5620_9_gram69_run48 := by decide +kernel

private theorem box5620_9_gram69_run : box5620_9_gram65_right.bind (run row5620Orientation.signs 55 0x9720907672a5a295769395a27092926175909310a29772a5916395a2509292617590729021906130a2976097907672a5a295769395a25092926172909310a297907672a5a2957693916395a292617290219061309310a29760979076769391637290613093106097907676939073) = box5620_9_gram69_run48 :=
  run_from_eq row5620Orientation.signs 8 47 0x9720907672a5a295769395a27092926175909310a29772a5916395a2509292617590729021906130a2976097907672a5a295769395a25092926172909310a297907672a5a2957693916395a292617290219061309310a29760979076769391637290613093106097907676939073 box5620_9_gram69_run0_eq (run_from_eq row5620Orientation.signs 8 39 0x9720907672a5a295769395a27092926175909310a29772a5916395a2509292617590729021906130a2976097907672a5a295769395a25092926172909310a297907672a5a2957693916395a292617290219061309310a297609790767693 box5620_9_gram69_run8_eq (run_from_eq row5620Orientation.signs 8 31 0x9720907672a5a295769395a27092926175909310a29772a5916395a2509292617590729021906130a2976097907672a5a295769395a25092926172909310a297907672a5a2957693916395a29261 box5620_9_gram69_run16_eq (run_from_eq row5620Orientation.signs 8 23 0x9720907672a5a295769395a27092926175909310a29772a5916395a2509292617590729021906130a2976097907672a5a295769395a25092926172909310 box5620_9_gram69_run24_eq (run_from_eq row5620Orientation.signs 8 15 0x9720907672a5a295769395a27092926175909310a29772a5916395a2509292617590729021906130a29760979076 box5620_9_gram69_run32_eq (run_from_eq row5620Orientation.signs 8 7 0x9720907672a5a295769395a27092926175909310a29772a5916395a25092 box5620_9_gram69_run40_eq (box5620_9_gram69_run48_eq))))))

def box5620_9_gram69 : Tree 12 := .close 55 0x9720907672a5a295769395a27092926175909310a29772a5916395a2509292617590729021906130a2976097907672a5a295769395a25092926172909310a297907672a5a2957693916395a292617290219061309310a29760979076769391637290613093106097907676939073
private theorem box5620_9_gram69_checked : box5620_9_gram69.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram65_right = true :=
  Tree.checkToFrom_close_eq box5620_9_gram69_run (by decide +kernel)

def box5620_9_gram65 : Tree 12 := .split 2 0x90739063 7 9 (-92379220116637) box5620_9_gram66 box5620_9_gram69
private theorem box5620_9_gram65_checked : box5620_9_gram65.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram64_left = true :=
  Tree.checkToFrom_split_eq box5620_9_gram65_run box5620_9_gram65_left_eq box5620_9_gram65_right_eq box5620_9_gram66_checked box5620_9_gram69_checked

private def box5620_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram64_right.bind (run row5620Orientation.signs 1 0x9063))).map Grid.toRows)
private def box5620_9_gram70_run0 : Option (Grid 12) := box5620_9_gram70_run0Rows.map Grid.ofRows
private theorem box5620_9_gram70_run0_eq : (box5620_9_gram64_right.bind (run row5620Orientation.signs 1 0x9063)) = box5620_9_gram70_run0 := by decide +kernel

private theorem box5620_9_gram70_run : box5620_9_gram64_right.bind (run row5620Orientation.signs 1 0x9063) = box5620_9_gram70_run0 :=
  box5620_9_gram70_run0_eq

private def box5620_9_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram70_run0 0 0 7 9 (-92379220116637) false).map Grid.toRows)
private def box5620_9_gram70_left : Option (Grid 12) := box5620_9_gram70_leftRows.map Grid.ofRows
private theorem box5620_9_gram70_left_eq : splitChild? row5620Orientation.signs box5620_9_gram70_run0 0 0 7 9 (-92379220116637) false = box5620_9_gram70_left := by decide +kernel

private def box5620_9_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram70_run0 0 0 7 9 (-92379220116637) true).map Grid.toRows)
private def box5620_9_gram70_right : Option (Grid 12) := box5620_9_gram70_rightRows.map Grid.ofRows
private theorem box5620_9_gram70_right_eq : splitChild? row5620Orientation.signs box5620_9_gram70_run0 0 0 7 9 (-92379220116637) true = box5620_9_gram70_right := by decide +kernel

private def box5620_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram70_left.bind (run row5620Orientation.signs 2 0xa3977693))).map Grid.toRows)
private def box5620_9_gram71_run0 : Option (Grid 12) := box5620_9_gram71_run0Rows.map Grid.ofRows
private theorem box5620_9_gram71_run0_eq : (box5620_9_gram70_left.bind (run row5620Orientation.signs 2 0xa3977693)) = box5620_9_gram71_run0 := by decide +kernel

private theorem box5620_9_gram71_run : box5620_9_gram70_left.bind (run row5620Orientation.signs 2 0xa3977693) = box5620_9_gram71_run0 :=
  box5620_9_gram71_run0_eq

private def box5620_9_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram71_run0 0 0 1 9 (44353861350717) false).map Grid.toRows)
private def box5620_9_gram71_left : Option (Grid 12) := box5620_9_gram71_leftRows.map Grid.ofRows
private theorem box5620_9_gram71_left_eq : splitChild? row5620Orientation.signs box5620_9_gram71_run0 0 0 1 9 (44353861350717) false = box5620_9_gram71_left := by decide +kernel

private def box5620_9_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram71_run0 0 0 1 9 (44353861350717) true).map Grid.toRows)
private def box5620_9_gram71_right : Option (Grid 12) := box5620_9_gram71_rightRows.map Grid.ofRows
private theorem box5620_9_gram71_right_eq : splitChild? row5620Orientation.signs box5620_9_gram71_run0 0 0 1 9 (44353861350717) true = box5620_9_gram71_right := by decide +kernel

private def box5620_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram71_left.bind (run row5620Orientation.signs 8 0x3210a29595a2a29121907196a17392617190))).map Grid.toRows)
private def box5620_9_gram72_run0 : Option (Grid 12) := box5620_9_gram72_run0Rows.map Grid.ofRows
private theorem box5620_9_gram72_run0_eq : (box5620_9_gram71_left.bind (run row5620Orientation.signs 8 0x3210a29595a2a29121907196a17392617190)) = box5620_9_gram72_run0 := by decide +kernel

private def box5620_9_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram72_run0.bind (run row5620Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5620_9_gram72_run8 : Option (Grid 12) := box5620_9_gram72_run8Rows.map Grid.ofRows
private theorem box5620_9_gram72_run8_eq : (box5620_9_gram72_run0.bind (run row5620Orientation.signs 1 0x3210)) = box5620_9_gram72_run8 := by decide +kernel

private theorem box5620_9_gram72_run : box5620_9_gram71_left.bind (run row5620Orientation.signs 9 0x3210a29595a2a29121907196a17392617190) = box5620_9_gram72_run8 :=
  run_from_eq row5620Orientation.signs 8 1 0x3210a29595a2a29121907196a17392617190 box5620_9_gram72_run0_eq (box5620_9_gram72_run8_eq)

private def box5620_9_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram72_run8 0 0 3 9 (-148343757278399) false).map Grid.toRows)
private def box5620_9_gram72_left : Option (Grid 12) := box5620_9_gram72_leftRows.map Grid.ofRows
private theorem box5620_9_gram72_left_eq : splitChild? row5620Orientation.signs box5620_9_gram72_run8 0 0 3 9 (-148343757278399) false = box5620_9_gram72_left := by decide +kernel

private def box5620_9_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram72_run8 0 0 3 9 (-148343757278399) true).map Grid.toRows)
private def box5620_9_gram72_right : Option (Grid 12) := box5620_9_gram72_rightRows.map Grid.ofRows
private theorem box5620_9_gram72_right_eq : splitChild? row5620Orientation.signs box5620_9_gram72_run8 0 0 3 9 (-148343757278399) true = box5620_9_gram72_right := by decide +kernel

private def box5620_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram72_left.bind (run row5620Orientation.signs 8 0x71323210329772a57192759072a5a295729395a250626032a29192613261759021903210a295a17395a2659250626032a29192612190a397a176a693769390739063))).map Grid.toRows)
private def box5620_9_gram73_run0 : Option (Grid 12) := box5620_9_gram73_run0Rows.map Grid.ofRows
private theorem box5620_9_gram73_run0_eq : (box5620_9_gram72_left.bind (run row5620Orientation.signs 8 0x71323210329772a57192759072a5a295729395a250626032a29192613261759021903210a295a17395a2659250626032a29192612190a397a176a693769390739063)) = box5620_9_gram73_run0 := by decide +kernel

private def box5620_9_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram73_run0.bind (run row5620Orientation.signs 8 0x71323210329772a57192759072a5a295729395a250626032a29192613261759021903210a295a17395a2659250626032a291))).map Grid.toRows)
private def box5620_9_gram73_run8 : Option (Grid 12) := box5620_9_gram73_run8Rows.map Grid.ofRows
private theorem box5620_9_gram73_run8_eq : (box5620_9_gram73_run0.bind (run row5620Orientation.signs 8 0x71323210329772a57192759072a5a295729395a250626032a29192613261759021903210a295a17395a2659250626032a291)) = box5620_9_gram73_run8 := by decide +kernel

private def box5620_9_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram73_run8.bind (run row5620Orientation.signs 8 0x71323210329772a57192759072a5a295729395a250626032a2919261326175902190))).map Grid.toRows)
private def box5620_9_gram73_run16 : Option (Grid 12) := box5620_9_gram73_run16Rows.map Grid.ofRows
private theorem box5620_9_gram73_run16_eq : (box5620_9_gram73_run8.bind (run row5620Orientation.signs 8 0x71323210329772a57192759072a5a295729395a250626032a2919261326175902190)) = box5620_9_gram73_run16 := by decide +kernel

private def box5620_9_gram73_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram73_run16.bind (run row5620Orientation.signs 8 0x71323210329772a57192759072a5a2957293))).map Grid.toRows)
private def box5620_9_gram73_run24 : Option (Grid 12) := box5620_9_gram73_run24Rows.map Grid.ofRows
private theorem box5620_9_gram73_run24_eq : (box5620_9_gram73_run16.bind (run row5620Orientation.signs 8 0x71323210329772a57192759072a5a2957293)) = box5620_9_gram73_run24 := by decide +kernel

private def box5620_9_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram73_run24.bind (run row5620Orientation.signs 1 0x7132))).map Grid.toRows)
private def box5620_9_gram73_run32 : Option (Grid 12) := box5620_9_gram73_run32Rows.map Grid.ofRows
private theorem box5620_9_gram73_run32_eq : (box5620_9_gram73_run24.bind (run row5620Orientation.signs 1 0x7132)) = box5620_9_gram73_run32 := by decide +kernel

private theorem box5620_9_gram73_run : box5620_9_gram72_left.bind (run row5620Orientation.signs 33 0x71323210329772a57192759072a5a295729395a250626032a29192613261759021903210a295a17395a2659250626032a29192612190a397a176a693769390739063) = box5620_9_gram73_run32 :=
  run_from_eq row5620Orientation.signs 8 25 0x71323210329772a57192759072a5a295729395a250626032a29192613261759021903210a295a17395a2659250626032a29192612190a397a176a693769390739063 box5620_9_gram73_run0_eq (run_from_eq row5620Orientation.signs 8 17 0x71323210329772a57192759072a5a295729395a250626032a29192613261759021903210a295a17395a2659250626032a291 box5620_9_gram73_run8_eq (run_from_eq row5620Orientation.signs 8 9 0x71323210329772a57192759072a5a295729395a250626032a2919261326175902190 box5620_9_gram73_run16_eq (run_from_eq row5620Orientation.signs 8 1 0x71323210329772a57192759072a5a2957293 box5620_9_gram73_run24_eq (box5620_9_gram73_run32_eq))))

def box5620_9_gram73 : Tree 12 := .close 33 0x71323210329772a57192759072a5a295729395a250626032a29192613261759021903210a295a17395a2659250626032a29192612190a397a176a693769390739063
private theorem box5620_9_gram73_checked : box5620_9_gram73.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram72_left = true :=
  Tree.checkToFrom_close_eq box5620_9_gram73_run (by decide +kernel)

private def box5620_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram72_right.bind (run row5620Orientation.signs 8 0x72a5a29572937590321095a250626032a2913291926190312130a19732967193))).map Grid.toRows)
private def box5620_9_gram74_run0 : Option (Grid 12) := box5620_9_gram74_run0Rows.map Grid.ofRows
private theorem box5620_9_gram74_run0_eq : (box5620_9_gram72_right.bind (run row5620Orientation.signs 8 0x72a5a29572937590321095a250626032a2913291926190312130a19732967193)) = box5620_9_gram74_run0 := by decide +kernel

private def box5620_9_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram74_run0.bind (run row5620Orientation.signs 8 0x72a5a29572937590321095a250626032))).map Grid.toRows)
private def box5620_9_gram74_run8 : Option (Grid 12) := box5620_9_gram74_run8Rows.map Grid.ofRows
private theorem box5620_9_gram74_run8_eq : (box5620_9_gram74_run0.bind (run row5620Orientation.signs 8 0x72a5a29572937590321095a250626032)) = box5620_9_gram74_run8 := by decide +kernel

private theorem box5620_9_gram74_run : box5620_9_gram72_right.bind (run row5620Orientation.signs 16 0x72a5a29572937590321095a250626032a2913291926190312130a19732967193) = box5620_9_gram74_run8 :=
  run_from_eq row5620Orientation.signs 8 8 0x72a5a29572937590321095a250626032a2913291926190312130a19732967193 box5620_9_gram74_run0_eq (box5620_9_gram74_run8_eq)

def box5620_9_gram74 : Tree 12 := .close 16 0x72a5a29572937590321095a250626032a2913291926190312130a19732967193
private theorem box5620_9_gram74_checked : box5620_9_gram74.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram72_right = true :=
  Tree.checkToFrom_close_eq box5620_9_gram74_run (by decide +kernel)

def box5620_9_gram72 : Tree 12 := .split 9 0x3210a29595a2a29121907196a17392617190 3 9 (-148343757278399) box5620_9_gram73 box5620_9_gram74
private theorem box5620_9_gram72_checked : box5620_9_gram72.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram71_left = true :=
  Tree.checkToFrom_split_eq box5620_9_gram72_run box5620_9_gram72_left_eq box5620_9_gram72_right_eq box5620_9_gram73_checked box5620_9_gram74_checked

private def box5620_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram71_right.bind (run row5620Orientation.signs 2 0x40314391))).map Grid.toRows)
private def box5620_9_gram75_run0 : Option (Grid 12) := box5620_9_gram75_run0Rows.map Grid.ofRows
private theorem box5620_9_gram75_run0_eq : (box5620_9_gram71_right.bind (run row5620Orientation.signs 2 0x40314391)) = box5620_9_gram75_run0 := by decide +kernel

private theorem box5620_9_gram75_run : box5620_9_gram71_right.bind (run row5620Orientation.signs 2 0x40314391) = box5620_9_gram75_run0 :=
  box5620_9_gram75_run0_eq

private def box5620_9_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram75_run0 0 0 3 9 (-148343757278399) false).map Grid.toRows)
private def box5620_9_gram75_left : Option (Grid 12) := box5620_9_gram75_leftRows.map Grid.ofRows
private theorem box5620_9_gram75_left_eq : splitChild? row5620Orientation.signs box5620_9_gram75_run0 0 0 3 9 (-148343757278399) false = box5620_9_gram75_left := by decide +kernel

private def box5620_9_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram75_run0 0 0 3 9 (-148343757278399) true).map Grid.toRows)
private def box5620_9_gram75_right : Option (Grid 12) := box5620_9_gram75_rightRows.map Grid.ofRows
private theorem box5620_9_gram75_right_eq : splitChild? row5620Orientation.signs box5620_9_gram75_run0 0 0 3 9 (-148343757278399) true = box5620_9_gram75_right := by decide +kernel

private def box5620_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram75_left.bind (run row5620Orientation.signs 8 0x92819841982181302130321083963296928621944283806282914291984180314290219081308396928681948062829198418130804380628291803121908396819490639843439140919031))).map Grid.toRows)
private def box5620_9_gram76_run0 : Option (Grid 12) := box5620_9_gram76_run0Rows.map Grid.ofRows
private theorem box5620_9_gram76_run0_eq : (box5620_9_gram75_left.bind (run row5620Orientation.signs 8 0x92819841982181302130321083963296928621944283806282914291984180314290219081308396928681948062829198418130804380628291803121908396819490639843439140919031)) = box5620_9_gram76_run0 := by decide +kernel

private def box5620_9_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram76_run0.bind (run row5620Orientation.signs 8 0x928198419821813021303210839632969286219442838062829142919841803142902190813083969286819480628291984181308043806282918031))).map Grid.toRows)
private def box5620_9_gram76_run8 : Option (Grid 12) := box5620_9_gram76_run8Rows.map Grid.ofRows
private theorem box5620_9_gram76_run8_eq : (box5620_9_gram76_run0.bind (run row5620Orientation.signs 8 0x928198419821813021303210839632969286219442838062829142919841803142902190813083969286819480628291984181308043806282918031)) = box5620_9_gram76_run8 := by decide +kernel

private def box5620_9_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram76_run8.bind (run row5620Orientation.signs 8 0x9281984198218130213032108396329692862194428380628291429198418031429021908130839692868194))).map Grid.toRows)
private def box5620_9_gram76_run16 : Option (Grid 12) := box5620_9_gram76_run16Rows.map Grid.ofRows
private theorem box5620_9_gram76_run16_eq : (box5620_9_gram76_run8.bind (run row5620Orientation.signs 8 0x9281984198218130213032108396329692862194428380628291429198418031429021908130839692868194)) = box5620_9_gram76_run16 := by decide +kernel

private def box5620_9_gram76_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram76_run16.bind (run row5620Orientation.signs 8 0x92819841982181302130321083963296928621944283806282914291))).map Grid.toRows)
private def box5620_9_gram76_run24 : Option (Grid 12) := box5620_9_gram76_run24Rows.map Grid.ofRows
private theorem box5620_9_gram76_run24_eq : (box5620_9_gram76_run16.bind (run row5620Orientation.signs 8 0x92819841982181302130321083963296928621944283806282914291)) = box5620_9_gram76_run24 := by decide +kernel

private def box5620_9_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram76_run24.bind (run row5620Orientation.signs 6 0x928198419821813021303210))).map Grid.toRows)
private def box5620_9_gram76_run32 : Option (Grid 12) := box5620_9_gram76_run32Rows.map Grid.ofRows
private theorem box5620_9_gram76_run32_eq : (box5620_9_gram76_run24.bind (run row5620Orientation.signs 6 0x928198419821813021303210)) = box5620_9_gram76_run32 := by decide +kernel

private theorem box5620_9_gram76_run : box5620_9_gram75_left.bind (run row5620Orientation.signs 38 0x92819841982181302130321083963296928621944283806282914291984180314290219081308396928681948062829198418130804380628291803121908396819490639843439140919031) = box5620_9_gram76_run32 :=
  run_from_eq row5620Orientation.signs 8 30 0x92819841982181302130321083963296928621944283806282914291984180314290219081308396928681948062829198418130804380628291803121908396819490639843439140919031 box5620_9_gram76_run0_eq (run_from_eq row5620Orientation.signs 8 22 0x928198419821813021303210839632969286219442838062829142919841803142902190813083969286819480628291984181308043806282918031 box5620_9_gram76_run8_eq (run_from_eq row5620Orientation.signs 8 14 0x9281984198218130213032108396329692862194428380628291429198418031429021908130839692868194 box5620_9_gram76_run16_eq (run_from_eq row5620Orientation.signs 8 6 0x92819841982181302130321083963296928621944283806282914291 box5620_9_gram76_run24_eq (box5620_9_gram76_run32_eq))))

def box5620_9_gram76 : Tree 12 := .close 38 0x92819841982181302130321083963296928621944283806282914291984180314290219081308396928681948062829198418130804380628291803121908396819490639843439140919031
private theorem box5620_9_gram76_checked : box5620_9_gram76.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram75_left = true :=
  Tree.checkToFrom_close_eq box5620_9_gram76_run (by decide +kernel)

private def box5620_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram75_right.bind (run row5620Orientation.signs 8 0x21949284428342918261984198214321423081302130321083963296928681944283806298328291984180312130321083963296928681948162983282914291984121303210329692868194816298328291984121303296928681948162829198418194816298328291984121303210819481629832829121303210819498324290213032968293))).map Grid.toRows)
private def box5620_9_gram77_run0 : Option (Grid 12) := box5620_9_gram77_run0Rows.map Grid.ofRows
private theorem box5620_9_gram77_run0_eq : (box5620_9_gram75_right.bind (run row5620Orientation.signs 8 0x21949284428342918261984198214321423081302130321083963296928681944283806298328291984180312130321083963296928681948162983282914291984121303210329692868194816298328291984121303296928681948162829198418194816298328291984121303210819481629832829121303210819498324290213032968293)) = box5620_9_gram77_run0 := by decide +kernel

private def box5620_9_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram77_run0.bind (run row5620Orientation.signs 8 0x219492844283429182619841982143214230813021303210839632969286819442838062983282919841803121303210839632969286819481629832829142919841213032103296928681948162983282919841213032969286819481628291984181948162983282919841213032108194816298328291))).map Grid.toRows)
private def box5620_9_gram77_run8 : Option (Grid 12) := box5620_9_gram77_run8Rows.map Grid.ofRows
private theorem box5620_9_gram77_run8_eq : (box5620_9_gram77_run0.bind (run row5620Orientation.signs 8 0x219492844283429182619841982143214230813021303210839632969286819442838062983282919841803121303210839632969286819481629832829142919841213032103296928681948162983282919841213032969286819481628291984181948162983282919841213032108194816298328291)) = box5620_9_gram77_run8 := by decide +kernel

private def box5620_9_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram77_run8.bind (run row5620Orientation.signs 8 0x2194928442834291826198419821432142308130213032108396329692868194428380629832829198418031213032108396329692868194816298328291429198412130321032969286819481629832829198412130329692868194816282919841819481629832))).map Grid.toRows)
private def box5620_9_gram77_run16 : Option (Grid 12) := box5620_9_gram77_run16Rows.map Grid.ofRows
private theorem box5620_9_gram77_run16_eq : (box5620_9_gram77_run8.bind (run row5620Orientation.signs 8 0x2194928442834291826198419821432142308130213032108396329692868194428380629832829198418031213032108396329692868194816298328291429198412130321032969286819481629832829198412130329692868194816282919841819481629832)) = box5620_9_gram77_run16 := by decide +kernel

private def box5620_9_gram77_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram77_run16.bind (run row5620Orientation.signs 8 0x21949284428342918261984198214321423081302130321083963296928681944283806298328291984180312130321083963296928681948162983282914291984121303210329692868194816298328291984121303296))).map Grid.toRows)
private def box5620_9_gram77_run24 : Option (Grid 12) := box5620_9_gram77_run24Rows.map Grid.ofRows
private theorem box5620_9_gram77_run24_eq : (box5620_9_gram77_run16.bind (run row5620Orientation.signs 8 0x21949284428342918261984198214321423081302130321083963296928681944283806298328291984180312130321083963296928681948162983282914291984121303210329692868194816298328291984121303296)) = box5620_9_gram77_run24 := by decide +kernel

private def box5620_9_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram77_run24.bind (run row5620Orientation.signs 8 0x219492844283429182619841982143214230813021303210839632969286819442838062983282919841803121303210839632969286819481629832829142919841213032103296))).map Grid.toRows)
private def box5620_9_gram77_run32 : Option (Grid 12) := box5620_9_gram77_run32Rows.map Grid.ofRows
private theorem box5620_9_gram77_run32_eq : (box5620_9_gram77_run24.bind (run row5620Orientation.signs 8 0x219492844283429182619841982143214230813021303210839632969286819442838062983282919841803121303210839632969286819481629832829142919841213032103296)) = box5620_9_gram77_run32 := by decide +kernel

private def box5620_9_gram77_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram77_run32.bind (run row5620Orientation.signs 8 0x2194928442834291826198419821432142308130213032108396329692868194428380629832829198418031213032108396329692868194))).map Grid.toRows)
private def box5620_9_gram77_run40 : Option (Grid 12) := box5620_9_gram77_run40Rows.map Grid.ofRows
private theorem box5620_9_gram77_run40_eq : (box5620_9_gram77_run32.bind (run row5620Orientation.signs 8 0x2194928442834291826198419821432142308130213032108396329692868194428380629832829198418031213032108396329692868194)) = box5620_9_gram77_run40 := by decide +kernel

private def box5620_9_gram77_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram77_run40.bind (run row5620Orientation.signs 8 0x21949284428342918261984198214321423081302130321083963296928681944283806298328291))).map Grid.toRows)
private def box5620_9_gram77_run48 : Option (Grid 12) := box5620_9_gram77_run48Rows.map Grid.ofRows
private theorem box5620_9_gram77_run48_eq : (box5620_9_gram77_run40.bind (run row5620Orientation.signs 8 0x21949284428342918261984198214321423081302130321083963296928681944283806298328291)) = box5620_9_gram77_run48 := by decide +kernel

private def box5620_9_gram77_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram77_run48.bind (run row5620Orientation.signs 8 0x219492844283429182619841982143214230813021303210))).map Grid.toRows)
private def box5620_9_gram77_run56 : Option (Grid 12) := box5620_9_gram77_run56Rows.map Grid.ofRows
private theorem box5620_9_gram77_run56_eq : (box5620_9_gram77_run48.bind (run row5620Orientation.signs 8 0x219492844283429182619841982143214230813021303210)) = box5620_9_gram77_run56 := by decide +kernel

private def box5620_9_gram77_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram77_run56.bind (run row5620Orientation.signs 4 0x2194928442834291))).map Grid.toRows)
private def box5620_9_gram77_run64 : Option (Grid 12) := box5620_9_gram77_run64Rows.map Grid.ofRows
private theorem box5620_9_gram77_run64_eq : (box5620_9_gram77_run56.bind (run row5620Orientation.signs 4 0x2194928442834291)) = box5620_9_gram77_run64 := by decide +kernel

private theorem box5620_9_gram77_run : box5620_9_gram75_right.bind (run row5620Orientation.signs 68 0x21949284428342918261984198214321423081302130321083963296928681944283806298328291984180312130321083963296928681948162983282914291984121303210329692868194816298328291984121303296928681948162829198418194816298328291984121303210819481629832829121303210819498324290213032968293) = box5620_9_gram77_run64 :=
  run_from_eq row5620Orientation.signs 8 60 0x21949284428342918261984198214321423081302130321083963296928681944283806298328291984180312130321083963296928681948162983282914291984121303210329692868194816298328291984121303296928681948162829198418194816298328291984121303210819481629832829121303210819498324290213032968293 box5620_9_gram77_run0_eq (run_from_eq row5620Orientation.signs 8 52 0x219492844283429182619841982143214230813021303210839632969286819442838062983282919841803121303210839632969286819481629832829142919841213032103296928681948162983282919841213032969286819481628291984181948162983282919841213032108194816298328291 box5620_9_gram77_run8_eq (run_from_eq row5620Orientation.signs 8 44 0x2194928442834291826198419821432142308130213032108396329692868194428380629832829198418031213032108396329692868194816298328291429198412130321032969286819481629832829198412130329692868194816282919841819481629832 box5620_9_gram77_run16_eq (run_from_eq row5620Orientation.signs 8 36 0x21949284428342918261984198214321423081302130321083963296928681944283806298328291984180312130321083963296928681948162983282914291984121303210329692868194816298328291984121303296 box5620_9_gram77_run24_eq (run_from_eq row5620Orientation.signs 8 28 0x219492844283429182619841982143214230813021303210839632969286819442838062983282919841803121303210839632969286819481629832829142919841213032103296 box5620_9_gram77_run32_eq (run_from_eq row5620Orientation.signs 8 20 0x2194928442834291826198419821432142308130213032108396329692868194428380629832829198418031213032108396329692868194 box5620_9_gram77_run40_eq (run_from_eq row5620Orientation.signs 8 12 0x21949284428342918261984198214321423081302130321083963296928681944283806298328291 box5620_9_gram77_run48_eq (run_from_eq row5620Orientation.signs 8 4 0x219492844283429182619841982143214230813021303210 box5620_9_gram77_run56_eq (box5620_9_gram77_run64_eq))))))))

def box5620_9_gram77 : Tree 12 := .close 68 0x21949284428342918261984198214321423081302130321083963296928681944283806298328291984180312130321083963296928681948162983282914291984121303210329692868194816298328291984121303296928681948162829198418194816298328291984121303210819481629832829121303210819498324290213032968293
private theorem box5620_9_gram77_checked : box5620_9_gram77.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram75_right = true :=
  Tree.checkToFrom_close_eq box5620_9_gram77_run (by decide +kernel)

def box5620_9_gram75 : Tree 12 := .split 2 0x40314391 3 9 (-148343757278399) box5620_9_gram76 box5620_9_gram77
private theorem box5620_9_gram75_checked : box5620_9_gram75.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram71_right = true :=
  Tree.checkToFrom_split_eq box5620_9_gram75_run box5620_9_gram75_left_eq box5620_9_gram75_right_eq box5620_9_gram76_checked box5620_9_gram77_checked

def box5620_9_gram71 : Tree 12 := .split 2 0xa3977693 1 9 (44353861350717) box5620_9_gram72 box5620_9_gram75
private theorem box5620_9_gram71_checked : box5620_9_gram71.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram70_left = true :=
  Tree.checkToFrom_split_eq box5620_9_gram71_run box5620_9_gram71_left_eq box5620_9_gram71_right_eq box5620_9_gram72_checked box5620_9_gram75_checked

private def box5620_9_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram70_right.bind (run row5620Orientation.signs 5 0xa173a397719676939073))).map Grid.toRows)
private def box5620_9_gram78_run0 : Option (Grid 12) := box5620_9_gram78_run0Rows.map Grid.ofRows
private theorem box5620_9_gram78_run0_eq : (box5620_9_gram70_right.bind (run row5620Orientation.signs 5 0xa173a397719676939073)) = box5620_9_gram78_run0 := by decide +kernel

private theorem box5620_9_gram78_run : box5620_9_gram70_right.bind (run row5620Orientation.signs 5 0xa173a397719676939073) = box5620_9_gram78_run0 :=
  box5620_9_gram78_run0_eq

private def box5620_9_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram78_run0 0 0 1 9 (44353861350717) false).map Grid.toRows)
private def box5620_9_gram78_left : Option (Grid 12) := box5620_9_gram78_leftRows.map Grid.ofRows
private theorem box5620_9_gram78_left_eq : splitChild? row5620Orientation.signs box5620_9_gram78_run0 0 0 1 9 (44353861350717) false = box5620_9_gram78_left := by decide +kernel

private def box5620_9_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram78_run0 0 0 1 9 (44353861350717) true).map Grid.toRows)
private def box5620_9_gram78_right : Option (Grid 12) := box5620_9_gram78_rightRows.map Grid.ofRows
private theorem box5620_9_gram78_right_eq : splitChild? row5620Orientation.signs box5620_9_gram78_run0 0 0 1 9 (44353861350717) true = box5620_9_gram78_right := by decide +kernel

private def box5620_9_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram78_left.bind (run row5620Orientation.signs 8 0x32103297219772a5a2919261759021909072729072a5759095a250626032a291926132613210a29595a2a2912190a1977196a29595a2a29192612190))).map Grid.toRows)
private def box5620_9_gram79_run0 : Option (Grid 12) := box5620_9_gram79_run0Rows.map Grid.ofRows
private theorem box5620_9_gram79_run0_eq : (box5620_9_gram78_left.bind (run row5620Orientation.signs 8 0x32103297219772a5a2919261759021909072729072a5759095a250626032a291926132613210a29595a2a2912190a1977196a29595a2a29192612190)) = box5620_9_gram79_run0 := by decide +kernel

private def box5620_9_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram79_run0.bind (run row5620Orientation.signs 8 0x32103297219772a5a2919261759021909072729072a5759095a250626032a291926132613210a29595a2a291))).map Grid.toRows)
private def box5620_9_gram79_run8 : Option (Grid 12) := box5620_9_gram79_run8Rows.map Grid.ofRows
private theorem box5620_9_gram79_run8_eq : (box5620_9_gram79_run0.bind (run row5620Orientation.signs 8 0x32103297219772a5a2919261759021909072729072a5759095a250626032a291926132613210a29595a2a291)) = box5620_9_gram79_run8 := by decide +kernel

private def box5620_9_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram79_run8.bind (run row5620Orientation.signs 8 0x32103297219772a5a2919261759021909072729072a5759095a25062))).map Grid.toRows)
private def box5620_9_gram79_run16 : Option (Grid 12) := box5620_9_gram79_run16Rows.map Grid.ofRows
private theorem box5620_9_gram79_run16_eq : (box5620_9_gram79_run8.bind (run row5620Orientation.signs 8 0x32103297219772a5a2919261759021909072729072a5759095a25062)) = box5620_9_gram79_run16 := by decide +kernel

private def box5620_9_gram79_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram79_run16.bind (run row5620Orientation.signs 6 0x32103297219772a5a2919261))).map Grid.toRows)
private def box5620_9_gram79_run24 : Option (Grid 12) := box5620_9_gram79_run24Rows.map Grid.ofRows
private theorem box5620_9_gram79_run24_eq : (box5620_9_gram79_run16.bind (run row5620Orientation.signs 6 0x32103297219772a5a2919261)) = box5620_9_gram79_run24 := by decide +kernel

private theorem box5620_9_gram79_run : box5620_9_gram78_left.bind (run row5620Orientation.signs 30 0x32103297219772a5a2919261759021909072729072a5759095a250626032a291926132613210a29595a2a2912190a1977196a29595a2a29192612190) = box5620_9_gram79_run24 :=
  run_from_eq row5620Orientation.signs 8 22 0x32103297219772a5a2919261759021909072729072a5759095a250626032a291926132613210a29595a2a2912190a1977196a29595a2a29192612190 box5620_9_gram79_run0_eq (run_from_eq row5620Orientation.signs 8 14 0x32103297219772a5a2919261759021909072729072a5759095a250626032a291926132613210a29595a2a291 box5620_9_gram79_run8_eq (run_from_eq row5620Orientation.signs 8 6 0x32103297219772a5a2919261759021909072729072a5759095a25062 box5620_9_gram79_run16_eq (box5620_9_gram79_run24_eq)))

def box5620_9_gram79 : Tree 12 := .close 30 0x32103297219772a5a2919261759021909072729072a5759095a250626032a291926132613210a29595a2a2912190a1977196a29595a2a29192612190
private theorem box5620_9_gram79_checked : box5620_9_gram79.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram78_left = true :=
  Tree.checkToFrom_close_eq box5620_9_gram79_run (by decide +kernel)

private def box5620_9_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram78_right.bind (run row5620Orientation.signs 1 0x4391))).map Grid.toRows)
private def box5620_9_gram80_run0 : Option (Grid 12) := box5620_9_gram80_run0Rows.map Grid.ofRows
private theorem box5620_9_gram80_run0_eq : (box5620_9_gram78_right.bind (run row5620Orientation.signs 1 0x4391)) = box5620_9_gram80_run0 := by decide +kernel

private theorem box5620_9_gram80_run : box5620_9_gram78_right.bind (run row5620Orientation.signs 1 0x4391) = box5620_9_gram80_run0 :=
  box5620_9_gram80_run0_eq

private def box5620_9_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram80_run0 0 0 3 9 (-148343757278399) false).map Grid.toRows)
private def box5620_9_gram80_left : Option (Grid 12) := box5620_9_gram80_leftRows.map Grid.ofRows
private theorem box5620_9_gram80_left_eq : splitChild? row5620Orientation.signs box5620_9_gram80_run0 0 0 3 9 (-148343757278399) false = box5620_9_gram80_left := by decide +kernel

private def box5620_9_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram80_run0 0 0 3 9 (-148343757278399) true).map Grid.toRows)
private def box5620_9_gram80_right : Option (Grid 12) := box5620_9_gram80_rightRows.map Grid.ofRows
private theorem box5620_9_gram80_right_eq : splitChild? row5620Orientation.signs box5620_9_gram80_run0 0 0 3 9 (-148343757278399) true = box5620_9_gram80_right := by decide +kernel

private def box5620_9_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram80_left.bind (run row5620Orientation.signs 8 0xb984b483b492b972b291b981438198417290813072b8b38787968396928682948194b9844283b183b973b2438062829142919841429081303210b38787b3b48380438062829140912190b38787968396819480947693907390639843439140919031))).map Grid.toRows)
private def box5620_9_gram81_run0 : Option (Grid 12) := box5620_9_gram81_run0Rows.map Grid.ofRows
private theorem box5620_9_gram81_run0_eq : (box5620_9_gram80_left.bind (run row5620Orientation.signs 8 0xb984b483b492b972b291b981438198417290813072b8b38787968396928682948194b9844283b183b973b2438062829142919841429081303210b38787b3b48380438062829140912190b38787968396819480947693907390639843439140919031)) = box5620_9_gram81_run0 := by decide +kernel

private def box5620_9_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram81_run0.bind (run row5620Orientation.signs 8 0xb984b483b492b972b291b981438198417290813072b8b38787968396928682948194b9844283b183b973b2438062829142919841429081303210b38787b3b48380438062829140912190b387879683968194))).map Grid.toRows)
private def box5620_9_gram81_run8 : Option (Grid 12) := box5620_9_gram81_run8Rows.map Grid.ofRows
private theorem box5620_9_gram81_run8_eq : (box5620_9_gram81_run0.bind (run row5620Orientation.signs 8 0xb984b483b492b972b291b981438198417290813072b8b38787968396928682948194b9844283b183b973b2438062829142919841429081303210b38787b3b48380438062829140912190b387879683968194)) = box5620_9_gram81_run8 := by decide +kernel

private def box5620_9_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram81_run8.bind (run row5620Orientation.signs 8 0xb984b483b492b972b291b981438198417290813072b8b38787968396928682948194b9844283b183b973b2438062829142919841429081303210b38787b3b4838043))).map Grid.toRows)
private def box5620_9_gram81_run16 : Option (Grid 12) := box5620_9_gram81_run16Rows.map Grid.ofRows
private theorem box5620_9_gram81_run16_eq : (box5620_9_gram81_run8.bind (run row5620Orientation.signs 8 0xb984b483b492b972b291b981438198417290813072b8b38787968396928682948194b9844283b183b973b2438062829142919841429081303210b38787b3b4838043)) = box5620_9_gram81_run16 := by decide +kernel

private def box5620_9_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram81_run16.bind (run row5620Orientation.signs 8 0xb984b483b492b972b291b981438198417290813072b8b38787968396928682948194b9844283b183b973b243806282914291))).map Grid.toRows)
private def box5620_9_gram81_run24 : Option (Grid 12) := box5620_9_gram81_run24Rows.map Grid.ofRows
private theorem box5620_9_gram81_run24_eq : (box5620_9_gram81_run16.bind (run row5620Orientation.signs 8 0xb984b483b492b972b291b981438198417290813072b8b38787968396928682948194b9844283b183b973b243806282914291)) = box5620_9_gram81_run24 := by decide +kernel

private def box5620_9_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram81_run24.bind (run row5620Orientation.signs 8 0xb984b483b492b972b291b981438198417290813072b8b38787968396928682948194))).map Grid.toRows)
private def box5620_9_gram81_run32 : Option (Grid 12) := box5620_9_gram81_run32Rows.map Grid.ofRows
private theorem box5620_9_gram81_run32_eq : (box5620_9_gram81_run24.bind (run row5620Orientation.signs 8 0xb984b483b492b972b291b981438198417290813072b8b38787968396928682948194)) = box5620_9_gram81_run32 := by decide +kernel

private def box5620_9_gram81_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram81_run32.bind (run row5620Orientation.signs 8 0xb984b483b492b972b291b981438198417290))).map Grid.toRows)
private def box5620_9_gram81_run40 : Option (Grid 12) := box5620_9_gram81_run40Rows.map Grid.ofRows
private theorem box5620_9_gram81_run40_eq : (box5620_9_gram81_run32.bind (run row5620Orientation.signs 8 0xb984b483b492b972b291b981438198417290)) = box5620_9_gram81_run40 := by decide +kernel

private def box5620_9_gram81_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram81_run40.bind (run row5620Orientation.signs 1 0xb984))).map Grid.toRows)
private def box5620_9_gram81_run48 : Option (Grid 12) := box5620_9_gram81_run48Rows.map Grid.ofRows
private theorem box5620_9_gram81_run48_eq : (box5620_9_gram81_run40.bind (run row5620Orientation.signs 1 0xb984)) = box5620_9_gram81_run48 := by decide +kernel

private theorem box5620_9_gram81_run : box5620_9_gram80_left.bind (run row5620Orientation.signs 49 0xb984b483b492b972b291b981438198417290813072b8b38787968396928682948194b9844283b183b973b2438062829142919841429081303210b38787b3b48380438062829140912190b38787968396819480947693907390639843439140919031) = box5620_9_gram81_run48 :=
  run_from_eq row5620Orientation.signs 8 41 0xb984b483b492b972b291b981438198417290813072b8b38787968396928682948194b9844283b183b973b2438062829142919841429081303210b38787b3b48380438062829140912190b38787968396819480947693907390639843439140919031 box5620_9_gram81_run0_eq (run_from_eq row5620Orientation.signs 8 33 0xb984b483b492b972b291b981438198417290813072b8b38787968396928682948194b9844283b183b973b2438062829142919841429081303210b38787b3b48380438062829140912190b387879683968194 box5620_9_gram81_run8_eq (run_from_eq row5620Orientation.signs 8 25 0xb984b483b492b972b291b981438198417290813072b8b38787968396928682948194b9844283b183b973b2438062829142919841429081303210b38787b3b4838043 box5620_9_gram81_run16_eq (run_from_eq row5620Orientation.signs 8 17 0xb984b483b492b972b291b981438198417290813072b8b38787968396928682948194b9844283b183b973b243806282914291 box5620_9_gram81_run24_eq (run_from_eq row5620Orientation.signs 8 9 0xb984b483b492b972b291b981438198417290813072b8b38787968396928682948194 box5620_9_gram81_run32_eq (run_from_eq row5620Orientation.signs 8 1 0xb984b483b492b972b291b981438198417290 box5620_9_gram81_run40_eq (box5620_9_gram81_run48_eq))))))

def box5620_9_gram81 : Tree 12 := .close 49 0xb984b483b492b972b291b981438198417290813072b8b38787968396928682948194b9844283b183b973b2438062829142919841429081303210b38787b3b48380438062829140912190b38787968396819480947693907390639843439140919031
private theorem box5620_9_gram81_checked : box5620_9_gram81.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram80_left = true :=
  Tree.checkToFrom_close_eq box5620_9_gram81_run (by decide +kernel)

private def box5620_9_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram80_right.bind (run row5620Orientation.signs 8 0x2184428381434382816242914321213032108396329692868294428398328291429143819841423021303210839632969286819481629832829198412130321032969286819481629832829198414290213032969286819481629832829198412130321081948162983282919841213032108194816298328291213032108194983282914091213032968194))).map Grid.toRows)
private def box5620_9_gram82_run0 : Option (Grid 12) := box5620_9_gram82_run0Rows.map Grid.ofRows
private theorem box5620_9_gram82_run0_eq : (box5620_9_gram80_right.bind (run row5620Orientation.signs 8 0x2184428381434382816242914321213032108396329692868294428398328291429143819841423021303210839632969286819481629832829198412130321032969286819481629832829198414290213032969286819481629832829198412130321081948162983282919841213032108194816298328291213032108194983282914091213032968194)) = box5620_9_gram82_run0 := by decide +kernel

private def box5620_9_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram82_run0.bind (run row5620Orientation.signs 8 0x21844283814343828162429143212130321083963296928682944283983282914291438198414230213032108396329692868194816298328291984121303210329692868194816298328291984142902130329692868194816298328291984121303210819481629832829198412130321081948162983282912130))).map Grid.toRows)
private def box5620_9_gram82_run8 : Option (Grid 12) := box5620_9_gram82_run8Rows.map Grid.ofRows
private theorem box5620_9_gram82_run8_eq : (box5620_9_gram82_run0.bind (run row5620Orientation.signs 8 0x21844283814343828162429143212130321083963296928682944283983282914291438198414230213032108396329692868194816298328291984121303210329692868194816298328291984142902130329692868194816298328291984121303210819481629832829198412130321081948162983282912130)) = box5620_9_gram82_run8 := by decide +kernel

private def box5620_9_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram82_run8.bind (run row5620Orientation.signs 8 0x218442838143438281624291432121303210839632969286829442839832829142914381984142302130321083963296928681948162983282919841213032103296928681948162983282919841429021303296928681948162983282919841213032108194816298328291))).map Grid.toRows)
private def box5620_9_gram82_run16 : Option (Grid 12) := box5620_9_gram82_run16Rows.map Grid.ofRows
private theorem box5620_9_gram82_run16_eq : (box5620_9_gram82_run8.bind (run row5620Orientation.signs 8 0x218442838143438281624291432121303210839632969286829442839832829142914381984142302130321083963296928681948162983282919841213032103296928681948162983282919841429021303296928681948162983282919841213032108194816298328291)) = box5620_9_gram82_run16 := by decide +kernel

private def box5620_9_gram82_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram82_run16.bind (run row5620Orientation.signs 8 0x2184428381434382816242914321213032108396329692868294428398328291429143819841423021303210839632969286819481629832829198412130321032969286819481629832829198414290213032969286819481629832))).map Grid.toRows)
private def box5620_9_gram82_run24 : Option (Grid 12) := box5620_9_gram82_run24Rows.map Grid.ofRows
private theorem box5620_9_gram82_run24_eq : (box5620_9_gram82_run16.bind (run row5620Orientation.signs 8 0x2184428381434382816242914321213032108396329692868294428398328291429143819841423021303210839632969286819481629832829198412130321032969286819481629832829198414290213032969286819481629832)) = box5620_9_gram82_run24 := by decide +kernel

private def box5620_9_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram82_run24.bind (run row5620Orientation.signs 8 0x21844283814343828162429143212130321083963296928682944283983282914291438198414230213032108396329692868194816298328291984121303210329692868194816298328291))).map Grid.toRows)
private def box5620_9_gram82_run32 : Option (Grid 12) := box5620_9_gram82_run32Rows.map Grid.ofRows
private theorem box5620_9_gram82_run32_eq : (box5620_9_gram82_run24.bind (run row5620Orientation.signs 8 0x21844283814343828162429143212130321083963296928682944283983282914291438198414230213032108396329692868194816298328291984121303210329692868194816298328291)) = box5620_9_gram82_run32 := by decide +kernel

private def box5620_9_gram82_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram82_run32.bind (run row5620Orientation.signs 8 0x218442838143438281624291432121303210839632969286829442839832829142914381984142302130321083963296928681948162983282919841))).map Grid.toRows)
private def box5620_9_gram82_run40 : Option (Grid 12) := box5620_9_gram82_run40Rows.map Grid.ofRows
private theorem box5620_9_gram82_run40_eq : (box5620_9_gram82_run32.bind (run row5620Orientation.signs 8 0x218442838143438281624291432121303210839632969286829442839832829142914381984142302130321083963296928681948162983282919841)) = box5620_9_gram82_run40 := by decide +kernel

private def box5620_9_gram82_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram82_run40.bind (run row5620Orientation.signs 8 0x2184428381434382816242914321213032108396329692868294428398328291429143819841423021303210))).map Grid.toRows)
private def box5620_9_gram82_run48 : Option (Grid 12) := box5620_9_gram82_run48Rows.map Grid.ofRows
private theorem box5620_9_gram82_run48_eq : (box5620_9_gram82_run40.bind (run row5620Orientation.signs 8 0x2184428381434382816242914321213032108396329692868294428398328291429143819841423021303210)) = box5620_9_gram82_run48 := by decide +kernel

private def box5620_9_gram82_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram82_run48.bind (run row5620Orientation.signs 8 0x21844283814343828162429143212130321083963296928682944283))).map Grid.toRows)
private def box5620_9_gram82_run56 : Option (Grid 12) := box5620_9_gram82_run56Rows.map Grid.ofRows
private theorem box5620_9_gram82_run56_eq : (box5620_9_gram82_run48.bind (run row5620Orientation.signs 8 0x21844283814343828162429143212130321083963296928682944283)) = box5620_9_gram82_run56 := by decide +kernel

private def box5620_9_gram82_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram82_run56.bind (run row5620Orientation.signs 6 0x218442838143438281624291))).map Grid.toRows)
private def box5620_9_gram82_run64 : Option (Grid 12) := box5620_9_gram82_run64Rows.map Grid.ofRows
private theorem box5620_9_gram82_run64_eq : (box5620_9_gram82_run56.bind (run row5620Orientation.signs 6 0x218442838143438281624291)) = box5620_9_gram82_run64 := by decide +kernel

private theorem box5620_9_gram82_run : box5620_9_gram80_right.bind (run row5620Orientation.signs 70 0x2184428381434382816242914321213032108396329692868294428398328291429143819841423021303210839632969286819481629832829198412130321032969286819481629832829198414290213032969286819481629832829198412130321081948162983282919841213032108194816298328291213032108194983282914091213032968194) = box5620_9_gram82_run64 :=
  run_from_eq row5620Orientation.signs 8 62 0x2184428381434382816242914321213032108396329692868294428398328291429143819841423021303210839632969286819481629832829198412130321032969286819481629832829198414290213032969286819481629832829198412130321081948162983282919841213032108194816298328291213032108194983282914091213032968194 box5620_9_gram82_run0_eq (run_from_eq row5620Orientation.signs 8 54 0x21844283814343828162429143212130321083963296928682944283983282914291438198414230213032108396329692868194816298328291984121303210329692868194816298328291984142902130329692868194816298328291984121303210819481629832829198412130321081948162983282912130 box5620_9_gram82_run8_eq (run_from_eq row5620Orientation.signs 8 46 0x218442838143438281624291432121303210839632969286829442839832829142914381984142302130321083963296928681948162983282919841213032103296928681948162983282919841429021303296928681948162983282919841213032108194816298328291 box5620_9_gram82_run16_eq (run_from_eq row5620Orientation.signs 8 38 0x2184428381434382816242914321213032108396329692868294428398328291429143819841423021303210839632969286819481629832829198412130321032969286819481629832829198414290213032969286819481629832 box5620_9_gram82_run24_eq (run_from_eq row5620Orientation.signs 8 30 0x21844283814343828162429143212130321083963296928682944283983282914291438198414230213032108396329692868194816298328291984121303210329692868194816298328291 box5620_9_gram82_run32_eq (run_from_eq row5620Orientation.signs 8 22 0x218442838143438281624291432121303210839632969286829442839832829142914381984142302130321083963296928681948162983282919841 box5620_9_gram82_run40_eq (run_from_eq row5620Orientation.signs 8 14 0x2184428381434382816242914321213032108396329692868294428398328291429143819841423021303210 box5620_9_gram82_run48_eq (run_from_eq row5620Orientation.signs 8 6 0x21844283814343828162429143212130321083963296928682944283 box5620_9_gram82_run56_eq (box5620_9_gram82_run64_eq))))))))

def box5620_9_gram82 : Tree 12 := .close 70 0x2184428381434382816242914321213032108396329692868294428398328291429143819841423021303210839632969286819481629832829198412130321032969286819481629832829198414290213032969286819481629832829198412130321081948162983282919841213032108194816298328291213032108194983282914091213032968194
private theorem box5620_9_gram82_checked : box5620_9_gram82.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram80_right = true :=
  Tree.checkToFrom_close_eq box5620_9_gram82_run (by decide +kernel)

def box5620_9_gram80 : Tree 12 := .split 1 0x4391 3 9 (-148343757278399) box5620_9_gram81 box5620_9_gram82
private theorem box5620_9_gram80_checked : box5620_9_gram80.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram78_right = true :=
  Tree.checkToFrom_split_eq box5620_9_gram80_run box5620_9_gram80_left_eq box5620_9_gram80_right_eq box5620_9_gram81_checked box5620_9_gram82_checked

def box5620_9_gram78 : Tree 12 := .split 5 0xa173a397719676939073 1 9 (44353861350717) box5620_9_gram79 box5620_9_gram80
private theorem box5620_9_gram78_checked : box5620_9_gram78.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram70_right = true :=
  Tree.checkToFrom_split_eq box5620_9_gram78_run box5620_9_gram78_left_eq box5620_9_gram78_right_eq box5620_9_gram79_checked box5620_9_gram80_checked

def box5620_9_gram70 : Tree 12 := .split 1 0x9063 7 9 (-92379220116637) box5620_9_gram71 box5620_9_gram78
private theorem box5620_9_gram70_checked : box5620_9_gram70.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram64_right = true :=
  Tree.checkToFrom_split_eq box5620_9_gram70_run box5620_9_gram70_left_eq box5620_9_gram70_right_eq box5620_9_gram71_checked box5620_9_gram78_checked

def box5620_9_gram64 : Tree 12 := .split 0 0x0 3 9 (-168056585588213) box5620_9_gram65 box5620_9_gram70
private theorem box5620_9_gram64_checked : box5620_9_gram64.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram63_left = true :=
  Tree.checkToFrom_split_eq box5620_9_gram64_run box5620_9_gram64_left_eq box5620_9_gram64_right_eq box5620_9_gram65_checked box5620_9_gram70_checked

private def box5620_9_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram63_right.bind (run row5620Orientation.signs 8 0x31203296928621868194938443818261984198218130839692862186806282919841803181308396917380628291803193218396819491739321))).map Grid.toRows)
private def box5620_9_gram83_run0 : Option (Grid 12) := box5620_9_gram83_run0Rows.map Grid.ofRows
private theorem box5620_9_gram83_run0_eq : (box5620_9_gram63_right.bind (run row5620Orientation.signs 8 0x31203296928621868194938443818261984198218130839692862186806282919841803181308396917380628291803193218396819491739321)) = box5620_9_gram83_run0 := by decide +kernel

private def box5620_9_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram83_run0.bind (run row5620Orientation.signs 8 0x312032969286218681949384438182619841982181308396928621868062829198418031813083969173))).map Grid.toRows)
private def box5620_9_gram83_run8 : Option (Grid 12) := box5620_9_gram83_run8Rows.map Grid.ofRows
private theorem box5620_9_gram83_run8_eq : (box5620_9_gram83_run0.bind (run row5620Orientation.signs 8 0x312032969286218681949384438182619841982181308396928621868062829198418031813083969173)) = box5620_9_gram83_run8 := by decide +kernel

private def box5620_9_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram83_run8.bind (run row5620Orientation.signs 8 0x3120329692862186819493844381826198419821813083969286))).map Grid.toRows)
private def box5620_9_gram83_run16 : Option (Grid 12) := box5620_9_gram83_run16Rows.map Grid.ofRows
private theorem box5620_9_gram83_run16_eq : (box5620_9_gram83_run8.bind (run row5620Orientation.signs 8 0x3120329692862186819493844381826198419821813083969286)) = box5620_9_gram83_run16 := by decide +kernel

private def box5620_9_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram83_run16.bind (run row5620Orientation.signs 5 0x31203296928621868194))).map Grid.toRows)
private def box5620_9_gram83_run24 : Option (Grid 12) := box5620_9_gram83_run24Rows.map Grid.ofRows
private theorem box5620_9_gram83_run24_eq : (box5620_9_gram83_run16.bind (run row5620Orientation.signs 5 0x31203296928621868194)) = box5620_9_gram83_run24 := by decide +kernel

private theorem box5620_9_gram83_run : box5620_9_gram63_right.bind (run row5620Orientation.signs 29 0x31203296928621868194938443818261984198218130839692862186806282919841803181308396917380628291803193218396819491739321) = box5620_9_gram83_run24 :=
  run_from_eq row5620Orientation.signs 8 21 0x31203296928621868194938443818261984198218130839692862186806282919841803181308396917380628291803193218396819491739321 box5620_9_gram83_run0_eq (run_from_eq row5620Orientation.signs 8 13 0x312032969286218681949384438182619841982181308396928621868062829198418031813083969173 box5620_9_gram83_run8_eq (run_from_eq row5620Orientation.signs 8 5 0x3120329692862186819493844381826198419821813083969286 box5620_9_gram83_run16_eq (box5620_9_gram83_run24_eq)))

def box5620_9_gram83 : Tree 12 := .close 29 0x31203296928621868194938443818261984198218130839692862186806282919841803181308396917380628291803193218396819491739321
private theorem box5620_9_gram83_checked : box5620_9_gram83.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram63_right = true :=
  Tree.checkToFrom_close_eq box5620_9_gram83_run (by decide +kernel)

def box5620_9_gram63 : Tree 12 := .split 0 0x0 1 9 (65390315839521) box5620_9_gram64 box5620_9_gram83
private theorem box5620_9_gram63_checked : box5620_9_gram63.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram62_left = true :=
  Tree.checkToFrom_split_eq box5620_9_gram63_run box5620_9_gram63_left_eq box5620_9_gram63_right_eq box5620_9_gram64_checked box5620_9_gram83_checked

private def box5620_9_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram62_right.bind (run row5620Orientation.signs 6 0xb38793767693937676939073))).map Grid.toRows)
private def box5620_9_gram84_run0 : Option (Grid 12) := box5620_9_gram84_run0Rows.map Grid.ofRows
private theorem box5620_9_gram84_run0_eq : (box5620_9_gram62_right.bind (run row5620Orientation.signs 6 0xb38793767693937676939073)) = box5620_9_gram84_run0 := by decide +kernel

private theorem box5620_9_gram84_run : box5620_9_gram62_right.bind (run row5620Orientation.signs 6 0xb38793767693937676939073) = box5620_9_gram84_run0 :=
  box5620_9_gram84_run0_eq

private def box5620_9_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram84_run0 0 0 1 9 (65390315839521) false).map Grid.toRows)
private def box5620_9_gram84_left : Option (Grid 12) := box5620_9_gram84_leftRows.map Grid.ofRows
private theorem box5620_9_gram84_left_eq : splitChild? row5620Orientation.signs box5620_9_gram84_run0 0 0 1 9 (65390315839521) false = box5620_9_gram84_left := by decide +kernel

private def box5620_9_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram84_run0 0 0 1 9 (65390315839521) true).map Grid.toRows)
private def box5620_9_gram84_right : Option (Grid 12) := box5620_9_gram84_rightRows.map Grid.ofRows
private theorem box5620_9_gram84_right_eq : splitChild? row5620Orientation.signs box5620_9_gram84_run0 0 0 1 9 (65390315839521) true = box5620_9_gram84_right := by decide +kernel

private theorem box5620_9_gram85_run : box5620_9_gram84_left.bind (run row5620Orientation.signs 0 0x0) = box5620_9_gram84_left :=
  run_from_zero row5620Orientation.signs 0 box5620_9_gram84_left

private def box5620_9_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram84_left 0 0 3 9 (-160708676480018) false).map Grid.toRows)
private def box5620_9_gram85_left : Option (Grid 12) := box5620_9_gram85_leftRows.map Grid.ofRows
private theorem box5620_9_gram85_left_eq : splitChild? row5620Orientation.signs box5620_9_gram84_left 0 0 3 9 (-160708676480018) false = box5620_9_gram85_left := by decide +kernel

private def box5620_9_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram84_left 0 0 3 9 (-160708676480018) true).map Grid.toRows)
private def box5620_9_gram85_right : Option (Grid 12) := box5620_9_gram85_rightRows.map Grid.ofRows
private theorem box5620_9_gram85_right_eq : splitChild? row5620Orientation.signs box5620_9_gram84_left 0 0 3 9 (-160708676480018) true = box5620_9_gram85_right := by decide +kernel

private def box5620_9_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram85_left.bind (run row5620Orientation.signs 8 0x72a5729075b9a297b972926172902190913061306097907676936093b973907397639063))).map Grid.toRows)
private def box5620_9_gram86_run0 : Option (Grid 12) := box5620_9_gram86_run0Rows.map Grid.ofRows
private theorem box5620_9_gram86_run0_eq : (box5620_9_gram85_left.bind (run row5620Orientation.signs 8 0x72a5729075b9a297b972926172902190913061306097907676936093b973907397639063)) = box5620_9_gram86_run0 := by decide +kernel

private def box5620_9_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram86_run0.bind (run row5620Orientation.signs 8 0x72a5729075b9a297b97292617290219091306130))).map Grid.toRows)
private def box5620_9_gram86_run8 : Option (Grid 12) := box5620_9_gram86_run8Rows.map Grid.ofRows
private theorem box5620_9_gram86_run8_eq : (box5620_9_gram86_run0.bind (run row5620Orientation.signs 8 0x72a5729075b9a297b97292617290219091306130)) = box5620_9_gram86_run8 := by decide +kernel

private def box5620_9_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram86_run8.bind (run row5620Orientation.signs 2 0x72a57290))).map Grid.toRows)
private def box5620_9_gram86_run16 : Option (Grid 12) := box5620_9_gram86_run16Rows.map Grid.ofRows
private theorem box5620_9_gram86_run16_eq : (box5620_9_gram86_run8.bind (run row5620Orientation.signs 2 0x72a57290)) = box5620_9_gram86_run16 := by decide +kernel

private theorem box5620_9_gram86_run : box5620_9_gram85_left.bind (run row5620Orientation.signs 18 0x72a5729075b9a297b972926172902190913061306097907676936093b973907397639063) = box5620_9_gram86_run16 :=
  run_from_eq row5620Orientation.signs 8 10 0x72a5729075b9a297b972926172902190913061306097907676936093b973907397639063 box5620_9_gram86_run0_eq (run_from_eq row5620Orientation.signs 8 2 0x72a5729075b9a297b97292617290219091306130 box5620_9_gram86_run8_eq (box5620_9_gram86_run16_eq))

def box5620_9_gram86 : Tree 12 := .close 18 0x72a5729075b9a297b972926172902190913061306097907676936093b973907397639063
private theorem box5620_9_gram86_checked : box5620_9_gram86.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram85_left = true :=
  Tree.checkToFrom_close_eq box5620_9_gram86_run (by decide +kernel)

private def box5620_9_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram85_right.bind (run row5620Orientation.signs 5 0x87967691839676939063))).map Grid.toRows)
private def box5620_9_gram87_run0 : Option (Grid 12) := box5620_9_gram87_run0Rows.map Grid.ofRows
private theorem box5620_9_gram87_run0_eq : (box5620_9_gram85_right.bind (run row5620Orientation.signs 5 0x87967691839676939063)) = box5620_9_gram87_run0 := by decide +kernel

private theorem box5620_9_gram87_run : box5620_9_gram85_right.bind (run row5620Orientation.signs 5 0x87967691839676939063) = box5620_9_gram87_run0 :=
  box5620_9_gram87_run0_eq

private def box5620_9_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram87_run0 0 0 7 9 (-46338011280155) false).map Grid.toRows)
private def box5620_9_gram87_left : Option (Grid 12) := box5620_9_gram87_leftRows.map Grid.ofRows
private theorem box5620_9_gram87_left_eq : splitChild? row5620Orientation.signs box5620_9_gram87_run0 0 0 7 9 (-46338011280155) false = box5620_9_gram87_left := by decide +kernel

private def box5620_9_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram87_run0 0 0 7 9 (-46338011280155) true).map Grid.toRows)
private def box5620_9_gram87_right : Option (Grid 12) := box5620_9_gram87_rightRows.map Grid.ofRows
private theorem box5620_9_gram87_right_eq : splitChild? row5620Orientation.signs box5620_9_gram87_run0 0 0 7 9 (-46338011280155) true = box5620_9_gram87_right := by decide +kernel

private def box5620_9_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram87_left.bind (run row5620Orientation.signs 8 0x321087b3a09132612190b387907687b3a173506265a7a697a3976097b3877196))).map Grid.toRows)
private def box5620_9_gram88_run0 : Option (Grid 12) := box5620_9_gram88_run0Rows.map Grid.ofRows
private theorem box5620_9_gram88_run0_eq : (box5620_9_gram87_left.bind (run row5620Orientation.signs 8 0x321087b3a09132612190b387907687b3a173506265a7a697a3976097b3877196)) = box5620_9_gram88_run0 := by decide +kernel

private def box5620_9_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram88_run0.bind (run row5620Orientation.signs 8 0x321087b3a09132612190b387907687b3))).map Grid.toRows)
private def box5620_9_gram88_run8 : Option (Grid 12) := box5620_9_gram88_run8Rows.map Grid.ofRows
private theorem box5620_9_gram88_run8_eq : (box5620_9_gram88_run0.bind (run row5620Orientation.signs 8 0x321087b3a09132612190b387907687b3)) = box5620_9_gram88_run8 := by decide +kernel

private theorem box5620_9_gram88_run : box5620_9_gram87_left.bind (run row5620Orientation.signs 16 0x321087b3a09132612190b387907687b3a173506265a7a697a3976097b3877196) = box5620_9_gram88_run8 :=
  run_from_eq row5620Orientation.signs 8 8 0x321087b3a09132612190b387907687b3a173506265a7a697a3976097b3877196 box5620_9_gram88_run0_eq (box5620_9_gram88_run8_eq)

private def box5620_9_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram88_run8 0 0 1 9 (44353861350717) false).map Grid.toRows)
private def box5620_9_gram88_left : Option (Grid 12) := box5620_9_gram88_leftRows.map Grid.ofRows
private theorem box5620_9_gram88_left_eq : splitChild? row5620Orientation.signs box5620_9_gram88_run8 0 0 1 9 (44353861350717) false = box5620_9_gram88_left := by decide +kernel

private def box5620_9_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram88_run8 0 0 1 9 (44353861350717) true).map Grid.toRows)
private def box5620_9_gram88_right : Option (Grid 12) := box5620_9_gram88_rightRows.map Grid.ofRows
private theorem box5620_9_gram88_right_eq : splitChild? row5620Orientation.signs box5620_9_gram88_run8 0 0 1 9 (44353861350717) true = box5620_9_gram88_right := by decide +kernel

private def box5620_9_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram88_left.bind (run row5620Orientation.signs 8 0x72a5a29595a2a29172919261759021906197a17691769076a2956173607395a2a6917691a29192612190))).map Grid.toRows)
private def box5620_9_gram89_run0 : Option (Grid 12) := box5620_9_gram89_run0Rows.map Grid.ofRows
private theorem box5620_9_gram89_run0_eq : (box5620_9_gram88_left.bind (run row5620Orientation.signs 8 0x72a5a29595a2a29172919261759021906197a17691769076a2956173607395a2a6917691a29192612190)) = box5620_9_gram89_run0 := by decide +kernel

private def box5620_9_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram89_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a2a29172919261759021906197a17691769076a295))).map Grid.toRows)
private def box5620_9_gram89_run8 : Option (Grid 12) := box5620_9_gram89_run8Rows.map Grid.ofRows
private theorem box5620_9_gram89_run8_eq : (box5620_9_gram89_run0.bind (run row5620Orientation.signs 8 0x72a5a29595a2a29172919261759021906197a17691769076a295)) = box5620_9_gram89_run8 := by decide +kernel

private def box5620_9_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram89_run8.bind (run row5620Orientation.signs 5 0x72a5a29595a2a2917291))).map Grid.toRows)
private def box5620_9_gram89_run16 : Option (Grid 12) := box5620_9_gram89_run16Rows.map Grid.ofRows
private theorem box5620_9_gram89_run16_eq : (box5620_9_gram89_run8.bind (run row5620Orientation.signs 5 0x72a5a29595a2a2917291)) = box5620_9_gram89_run16 := by decide +kernel

private theorem box5620_9_gram89_run : box5620_9_gram88_left.bind (run row5620Orientation.signs 21 0x72a5a29595a2a29172919261759021906197a17691769076a2956173607395a2a6917691a29192612190) = box5620_9_gram89_run16 :=
  run_from_eq row5620Orientation.signs 8 13 0x72a5a29595a2a29172919261759021906197a17691769076a2956173607395a2a6917691a29192612190 box5620_9_gram89_run0_eq (run_from_eq row5620Orientation.signs 8 5 0x72a5a29595a2a29172919261759021906197a17691769076a295 box5620_9_gram89_run8_eq (box5620_9_gram89_run16_eq))

def box5620_9_gram89 : Tree 12 := .close 21 0x72a5a29595a2a29172919261759021906197a17691769076a2956173607395a2a6917691a29192612190
private theorem box5620_9_gram89_checked : box5620_9_gram89.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram88_left = true :=
  Tree.checkToFrom_close_eq box5620_9_gram89_run (by decide +kernel)

private def box5620_9_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram88_right.bind (run row5620Orientation.signs 4 0x8291819443914091))).map Grid.toRows)
private def box5620_9_gram90_run0 : Option (Grid 12) := box5620_9_gram90_run0Rows.map Grid.ofRows
private theorem box5620_9_gram90_run0_eq : (box5620_9_gram88_right.bind (run row5620Orientation.signs 4 0x8291819443914091)) = box5620_9_gram90_run0 := by decide +kernel

private theorem box5620_9_gram90_run : box5620_9_gram88_right.bind (run row5620Orientation.signs 4 0x8291819443914091) = box5620_9_gram90_run0 :=
  box5620_9_gram90_run0_eq

private def box5620_9_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram90_run0 0 0 3 9 (-144669802724302) false).map Grid.toRows)
private def box5620_9_gram90_left : Option (Grid 12) := box5620_9_gram90_leftRows.map Grid.ofRows
private theorem box5620_9_gram90_left_eq : splitChild? row5620Orientation.signs box5620_9_gram90_run0 0 0 3 9 (-144669802724302) false = box5620_9_gram90_left := by decide +kernel

private def box5620_9_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5620Orientation.signs box5620_9_gram90_run0 0 0 3 9 (-144669802724302) true).map Grid.toRows)
private def box5620_9_gram90_right : Option (Grid 12) := box5620_9_gram90_rightRows.map Grid.ofRows
private theorem box5620_9_gram90_right_eq : splitChild? row5620Orientation.signs box5620_9_gram90_run0 0 0 3 9 (-144669802724302) true = box5620_9_gram90_right := by decide +kernel

private def box5620_9_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram90_left.bind (run row5620Orientation.signs 8 0x72b882b7b2978796928672a5a295b98487b3b483b291a291984195a075908130b387a176b98487b3b483b183b973b17380438062506282914091803195a07290219065a7a697a09787968396a0768194769370939073906398434391))).map Grid.toRows)
private def box5620_9_gram91_run0 : Option (Grid 12) := box5620_9_gram91_run0Rows.map Grid.ofRows
private theorem box5620_9_gram91_run0_eq : (box5620_9_gram90_left.bind (run row5620Orientation.signs 8 0x72b882b7b2978796928672a5a295b98487b3b483b291a291984195a075908130b387a176b98487b3b483b183b973b17380438062506282914091803195a07290219065a7a697a09787968396a0768194769370939073906398434391)) = box5620_9_gram91_run0 := by decide +kernel

private def box5620_9_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram91_run0.bind (run row5620Orientation.signs 8 0x72b882b7b2978796928672a5a295b98487b3b483b291a291984195a075908130b387a176b98487b3b483b183b973b17380438062506282914091803195a07290219065a7a697a09787968396))).map Grid.toRows)
private def box5620_9_gram91_run8 : Option (Grid 12) := box5620_9_gram91_run8Rows.map Grid.ofRows
private theorem box5620_9_gram91_run8_eq : (box5620_9_gram91_run0.bind (run row5620Orientation.signs 8 0x72b882b7b2978796928672a5a295b98487b3b483b291a291984195a075908130b387a176b98487b3b483b183b973b17380438062506282914091803195a07290219065a7a697a09787968396)) = box5620_9_gram91_run8 := by decide +kernel

private def box5620_9_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram91_run8.bind (run row5620Orientation.signs 8 0x72b882b7b2978796928672a5a295b98487b3b483b291a291984195a075908130b387a176b98487b3b483b183b973b173804380625062829140918031))).map Grid.toRows)
private def box5620_9_gram91_run16 : Option (Grid 12) := box5620_9_gram91_run16Rows.map Grid.ofRows
private theorem box5620_9_gram91_run16_eq : (box5620_9_gram91_run8.bind (run row5620Orientation.signs 8 0x72b882b7b2978796928672a5a295b98487b3b483b291a291984195a075908130b387a176b98487b3b483b183b973b173804380625062829140918031)) = box5620_9_gram91_run16 := by decide +kernel

private def box5620_9_gram91_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram91_run16.bind (run row5620Orientation.signs 8 0x72b882b7b2978796928672a5a295b98487b3b483b291a291984195a075908130b387a176b98487b3b483b183))).map Grid.toRows)
private def box5620_9_gram91_run24 : Option (Grid 12) := box5620_9_gram91_run24Rows.map Grid.ofRows
private theorem box5620_9_gram91_run24_eq : (box5620_9_gram91_run16.bind (run row5620Orientation.signs 8 0x72b882b7b2978796928672a5a295b98487b3b483b291a291984195a075908130b387a176b98487b3b483b183)) = box5620_9_gram91_run24 := by decide +kernel

private def box5620_9_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram91_run24.bind (run row5620Orientation.signs 8 0x72b882b7b2978796928672a5a295b98487b3b483b291a291984195a0))).map Grid.toRows)
private def box5620_9_gram91_run32 : Option (Grid 12) := box5620_9_gram91_run32Rows.map Grid.ofRows
private theorem box5620_9_gram91_run32_eq : (box5620_9_gram91_run24.bind (run row5620Orientation.signs 8 0x72b882b7b2978796928672a5a295b98487b3b483b291a291984195a0)) = box5620_9_gram91_run32 := by decide +kernel

private def box5620_9_gram91_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram91_run32.bind (run row5620Orientation.signs 6 0x72b882b7b2978796928672a5))).map Grid.toRows)
private def box5620_9_gram91_run40 : Option (Grid 12) := box5620_9_gram91_run40Rows.map Grid.ofRows
private theorem box5620_9_gram91_run40_eq : (box5620_9_gram91_run32.bind (run row5620Orientation.signs 6 0x72b882b7b2978796928672a5)) = box5620_9_gram91_run40 := by decide +kernel

private theorem box5620_9_gram91_run : box5620_9_gram90_left.bind (run row5620Orientation.signs 46 0x72b882b7b2978796928672a5a295b98487b3b483b291a291984195a075908130b387a176b98487b3b483b183b973b17380438062506282914091803195a07290219065a7a697a09787968396a0768194769370939073906398434391) = box5620_9_gram91_run40 :=
  run_from_eq row5620Orientation.signs 8 38 0x72b882b7b2978796928672a5a295b98487b3b483b291a291984195a075908130b387a176b98487b3b483b183b973b17380438062506282914091803195a07290219065a7a697a09787968396a0768194769370939073906398434391 box5620_9_gram91_run0_eq (run_from_eq row5620Orientation.signs 8 30 0x72b882b7b2978796928672a5a295b98487b3b483b291a291984195a075908130b387a176b98487b3b483b183b973b17380438062506282914091803195a07290219065a7a697a09787968396 box5620_9_gram91_run8_eq (run_from_eq row5620Orientation.signs 8 22 0x72b882b7b2978796928672a5a295b98487b3b483b291a291984195a075908130b387a176b98487b3b483b183b973b173804380625062829140918031 box5620_9_gram91_run16_eq (run_from_eq row5620Orientation.signs 8 14 0x72b882b7b2978796928672a5a295b98487b3b483b291a291984195a075908130b387a176b98487b3b483b183 box5620_9_gram91_run24_eq (run_from_eq row5620Orientation.signs 8 6 0x72b882b7b2978796928672a5a295b98487b3b483b291a291984195a0 box5620_9_gram91_run32_eq (box5620_9_gram91_run40_eq)))))

def box5620_9_gram91 : Tree 12 := .close 46 0x72b882b7b2978796928672a5a295b98487b3b483b291a291984195a075908130b387a176b98487b3b483b183b973b17380438062506282914091803195a07290219065a7a697a09787968396a0768194769370939073906398434391
private theorem box5620_9_gram91_checked : box5620_9_gram91.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram90_left = true :=
  Tree.checkToFrom_close_eq box5620_9_gram91_run (by decide +kernel)

private def box5620_9_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram90_right.bind (run row5620Orientation.signs 8 0x81434382816242913281432192702130321072b883b78796329692868294819487b342839832b29182914291438198412130b38787968396329692868194b98487b3b483b183b973b17381629832829198413210b3878396819487b3816298328291429021906197b38787968396329671968194769390639832))).map Grid.toRows)
private def box5620_9_gram92_run0 : Option (Grid 12) := box5620_9_gram92_run0Rows.map Grid.ofRows
private theorem box5620_9_gram92_run0_eq : (box5620_9_gram90_right.bind (run row5620Orientation.signs 8 0x81434382816242913281432192702130321072b883b78796329692868294819487b342839832b29182914291438198412130b38787968396329692868194b98487b3b483b183b973b17381629832829198413210b3878396819487b3816298328291429021906197b38787968396329671968194769390639832)) = box5620_9_gram92_run0 := by decide +kernel

private def box5620_9_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram92_run0.bind (run row5620Orientation.signs 8 0x81434382816242913281432192702130321072b883b78796329692868294819487b342839832b29182914291438198412130b38787968396329692868194b98487b3b483b183b973b17381629832829198413210b3878396819487b3816298328291429021906197b387))).map Grid.toRows)
private def box5620_9_gram92_run8 : Option (Grid 12) := box5620_9_gram92_run8Rows.map Grid.ofRows
private theorem box5620_9_gram92_run8_eq : (box5620_9_gram92_run0.bind (run row5620Orientation.signs 8 0x81434382816242913281432192702130321072b883b78796329692868294819487b342839832b29182914291438198412130b38787968396329692868194b98487b3b483b183b973b17381629832829198413210b3878396819487b3816298328291429021906197b387)) = box5620_9_gram92_run8 := by decide +kernel

private def box5620_9_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram92_run8.bind (run row5620Orientation.signs 8 0x81434382816242913281432192702130321072b883b78796329692868294819487b342839832b29182914291438198412130b38787968396329692868194b98487b3b483b183b973b17381629832829198413210b38783968194))).map Grid.toRows)
private def box5620_9_gram92_run16 : Option (Grid 12) := box5620_9_gram92_run16Rows.map Grid.ofRows
private theorem box5620_9_gram92_run16_eq : (box5620_9_gram92_run8.bind (run row5620Orientation.signs 8 0x81434382816242913281432192702130321072b883b78796329692868294819487b342839832b29182914291438198412130b38787968396329692868194b98487b3b483b183b973b17381629832829198413210b38783968194)) = box5620_9_gram92_run16 := by decide +kernel

private def box5620_9_gram92_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram92_run16.bind (run row5620Orientation.signs 8 0x81434382816242913281432192702130321072b883b78796329692868294819487b342839832b29182914291438198412130b38787968396329692868194b98487b3b483b183b973b173))).map Grid.toRows)
private def box5620_9_gram92_run24 : Option (Grid 12) := box5620_9_gram92_run24Rows.map Grid.ofRows
private theorem box5620_9_gram92_run24_eq : (box5620_9_gram92_run16.bind (run row5620Orientation.signs 8 0x81434382816242913281432192702130321072b883b78796329692868294819487b342839832b29182914291438198412130b38787968396329692868194b98487b3b483b183b973b173)) = box5620_9_gram92_run24 := by decide +kernel

private def box5620_9_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram92_run24.bind (run row5620Orientation.signs 8 0x81434382816242913281432192702130321072b883b78796329692868294819487b342839832b29182914291438198412130b387879683963296))).map Grid.toRows)
private def box5620_9_gram92_run32 : Option (Grid 12) := box5620_9_gram92_run32Rows.map Grid.ofRows
private theorem box5620_9_gram92_run32_eq : (box5620_9_gram92_run24.bind (run row5620Orientation.signs 8 0x81434382816242913281432192702130321072b883b78796329692868294819487b342839832b29182914291438198412130b387879683963296)) = box5620_9_gram92_run32 := by decide +kernel

private def box5620_9_gram92_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram92_run32.bind (run row5620Orientation.signs 8 0x81434382816242913281432192702130321072b883b78796329692868294819487b342839832b2918291))).map Grid.toRows)
private def box5620_9_gram92_run40 : Option (Grid 12) := box5620_9_gram92_run40Rows.map Grid.ofRows
private theorem box5620_9_gram92_run40_eq : (box5620_9_gram92_run32.bind (run row5620Orientation.signs 8 0x81434382816242913281432192702130321072b883b78796329692868294819487b342839832b2918291)) = box5620_9_gram92_run40 := by decide +kernel

private def box5620_9_gram92_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram92_run40.bind (run row5620Orientation.signs 8 0x81434382816242913281432192702130321072b883b787963296))).map Grid.toRows)
private def box5620_9_gram92_run48 : Option (Grid 12) := box5620_9_gram92_run48Rows.map Grid.ofRows
private theorem box5620_9_gram92_run48_eq : (box5620_9_gram92_run40.bind (run row5620Orientation.signs 8 0x81434382816242913281432192702130321072b883b787963296)) = box5620_9_gram92_run48 := by decide +kernel

private def box5620_9_gram92_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram92_run48.bind (run row5620Orientation.signs 5 0x81434382816242913281))).map Grid.toRows)
private def box5620_9_gram92_run56 : Option (Grid 12) := box5620_9_gram92_run56Rows.map Grid.ofRows
private theorem box5620_9_gram92_run56_eq : (box5620_9_gram92_run48.bind (run row5620Orientation.signs 5 0x81434382816242913281)) = box5620_9_gram92_run56 := by decide +kernel

private theorem box5620_9_gram92_run : box5620_9_gram90_right.bind (run row5620Orientation.signs 61 0x81434382816242913281432192702130321072b883b78796329692868294819487b342839832b29182914291438198412130b38787968396329692868194b98487b3b483b183b973b17381629832829198413210b3878396819487b3816298328291429021906197b38787968396329671968194769390639832) = box5620_9_gram92_run56 :=
  run_from_eq row5620Orientation.signs 8 53 0x81434382816242913281432192702130321072b883b78796329692868294819487b342839832b29182914291438198412130b38787968396329692868194b98487b3b483b183b973b17381629832829198413210b3878396819487b3816298328291429021906197b38787968396329671968194769390639832 box5620_9_gram92_run0_eq (run_from_eq row5620Orientation.signs 8 45 0x81434382816242913281432192702130321072b883b78796329692868294819487b342839832b29182914291438198412130b38787968396329692868194b98487b3b483b183b973b17381629832829198413210b3878396819487b3816298328291429021906197b387 box5620_9_gram92_run8_eq (run_from_eq row5620Orientation.signs 8 37 0x81434382816242913281432192702130321072b883b78796329692868294819487b342839832b29182914291438198412130b38787968396329692868194b98487b3b483b183b973b17381629832829198413210b38783968194 box5620_9_gram92_run16_eq (run_from_eq row5620Orientation.signs 8 29 0x81434382816242913281432192702130321072b883b78796329692868294819487b342839832b29182914291438198412130b38787968396329692868194b98487b3b483b183b973b173 box5620_9_gram92_run24_eq (run_from_eq row5620Orientation.signs 8 21 0x81434382816242913281432192702130321072b883b78796329692868294819487b342839832b29182914291438198412130b387879683963296 box5620_9_gram92_run32_eq (run_from_eq row5620Orientation.signs 8 13 0x81434382816242913281432192702130321072b883b78796329692868294819487b342839832b2918291 box5620_9_gram92_run40_eq (run_from_eq row5620Orientation.signs 8 5 0x81434382816242913281432192702130321072b883b787963296 box5620_9_gram92_run48_eq (box5620_9_gram92_run56_eq)))))))

def box5620_9_gram92 : Tree 12 := .close 61 0x81434382816242913281432192702130321072b883b78796329692868294819487b342839832b29182914291438198412130b38787968396329692868194b98487b3b483b183b973b17381629832829198413210b3878396819487b3816298328291429021906197b38787968396329671968194769390639832
private theorem box5620_9_gram92_checked : box5620_9_gram92.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram90_right = true :=
  Tree.checkToFrom_close_eq box5620_9_gram92_run (by decide +kernel)

def box5620_9_gram90 : Tree 12 := .split 4 0x8291819443914091 3 9 (-144669802724302) box5620_9_gram91 box5620_9_gram92
private theorem box5620_9_gram90_checked : box5620_9_gram90.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram88_right = true :=
  Tree.checkToFrom_split_eq box5620_9_gram90_run box5620_9_gram90_left_eq box5620_9_gram90_right_eq box5620_9_gram91_checked box5620_9_gram92_checked

def box5620_9_gram88 : Tree 12 := .split 16 0x321087b3a09132612190b387907687b3a173506265a7a697a3976097b3877196 1 9 (44353861350717) box5620_9_gram89 box5620_9_gram90
private theorem box5620_9_gram88_checked : box5620_9_gram88.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram87_left = true :=
  Tree.checkToFrom_split_eq box5620_9_gram88_run box5620_9_gram88_left_eq box5620_9_gram88_right_eq box5620_9_gram89_checked box5620_9_gram90_checked

private def box5620_9_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram87_right.bind (run row5620Orientation.signs 8 0x9284428343918291429198414290219098709276917690768194809487b381628062409160317290219083b76197b38787967196927682769176907690736073716376917290))).map Grid.toRows)
private def box5620_9_gram93_run0 : Option (Grid 12) := box5620_9_gram93_run0Rows.map Grid.ofRows
private theorem box5620_9_gram93_run0_eq : (box5620_9_gram87_right.bind (run row5620Orientation.signs 8 0x9284428343918291429198414290219098709276917690768194809487b381628062409160317290219083b76197b38787967196927682769176907690736073716376917290)) = box5620_9_gram93_run0 := by decide +kernel

private def box5620_9_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram93_run0.bind (run row5620Orientation.signs 8 0x9284428343918291429198414290219098709276917690768194809487b381628062409160317290219083b76197b387879671969276))).map Grid.toRows)
private def box5620_9_gram93_run8 : Option (Grid 12) := box5620_9_gram93_run8Rows.map Grid.ofRows
private theorem box5620_9_gram93_run8_eq : (box5620_9_gram93_run0.bind (run row5620Orientation.signs 8 0x9284428343918291429198414290219098709276917690768194809487b381628062409160317290219083b76197b387879671969276)) = box5620_9_gram93_run8 := by decide +kernel

private def box5620_9_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram93_run8.bind (run row5620Orientation.signs 8 0x9284428343918291429198414290219098709276917690768194809487b38162806240916031))).map Grid.toRows)
private def box5620_9_gram93_run16 : Option (Grid 12) := box5620_9_gram93_run16Rows.map Grid.ofRows
private theorem box5620_9_gram93_run16_eq : (box5620_9_gram93_run8.bind (run row5620Orientation.signs 8 0x9284428343918291429198414290219098709276917690768194809487b38162806240916031)) = box5620_9_gram93_run16 := by decide +kernel

private def box5620_9_gram93_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram93_run16.bind (run row5620Orientation.signs 8 0x92844283439182914291984142902190987092769176))).map Grid.toRows)
private def box5620_9_gram93_run24 : Option (Grid 12) := box5620_9_gram93_run24Rows.map Grid.ofRows
private theorem box5620_9_gram93_run24_eq : (box5620_9_gram93_run16.bind (run row5620Orientation.signs 8 0x92844283439182914291984142902190987092769176)) = box5620_9_gram93_run24 := by decide +kernel

private def box5620_9_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram93_run24.bind (run row5620Orientation.signs 3 0x928442834391))).map Grid.toRows)
private def box5620_9_gram93_run32 : Option (Grid 12) := box5620_9_gram93_run32Rows.map Grid.ofRows
private theorem box5620_9_gram93_run32_eq : (box5620_9_gram93_run24.bind (run row5620Orientation.signs 3 0x928442834391)) = box5620_9_gram93_run32 := by decide +kernel

private theorem box5620_9_gram93_run : box5620_9_gram87_right.bind (run row5620Orientation.signs 35 0x9284428343918291429198414290219098709276917690768194809487b381628062409160317290219083b76197b38787967196927682769176907690736073716376917290) = box5620_9_gram93_run32 :=
  run_from_eq row5620Orientation.signs 8 27 0x9284428343918291429198414290219098709276917690768194809487b381628062409160317290219083b76197b38787967196927682769176907690736073716376917290 box5620_9_gram93_run0_eq (run_from_eq row5620Orientation.signs 8 19 0x9284428343918291429198414290219098709276917690768194809487b381628062409160317290219083b76197b387879671969276 box5620_9_gram93_run8_eq (run_from_eq row5620Orientation.signs 8 11 0x9284428343918291429198414290219098709276917690768194809487b38162806240916031 box5620_9_gram93_run16_eq (run_from_eq row5620Orientation.signs 8 3 0x92844283439182914291984142902190987092769176 box5620_9_gram93_run24_eq (box5620_9_gram93_run32_eq))))

def box5620_9_gram93 : Tree 12 := .close 35 0x9284428343918291429198414290219098709276917690768194809487b381628062409160317290219083b76197b38787967196927682769176907690736073716376917290
private theorem box5620_9_gram93_checked : box5620_9_gram93.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram87_right = true :=
  Tree.checkToFrom_close_eq box5620_9_gram93_run (by decide +kernel)

def box5620_9_gram87 : Tree 12 := .split 5 0x87967691839676939063 7 9 (-46338011280155) box5620_9_gram88 box5620_9_gram93
private theorem box5620_9_gram87_checked : box5620_9_gram87.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram85_right = true :=
  Tree.checkToFrom_split_eq box5620_9_gram87_run box5620_9_gram87_left_eq box5620_9_gram87_right_eq box5620_9_gram88_checked box5620_9_gram93_checked

def box5620_9_gram85 : Tree 12 := .split 0 0x0 3 9 (-160708676480018) box5620_9_gram86 box5620_9_gram87
private theorem box5620_9_gram85_checked : box5620_9_gram85.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram84_left = true :=
  Tree.checkToFrom_split_eq box5620_9_gram85_run box5620_9_gram85_left_eq box5620_9_gram85_right_eq box5620_9_gram86_checked box5620_9_gram87_checked

private def box5620_9_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram84_right.bind (run row5620Orientation.signs 8 0x9841982181302130321083962186819493849184806243818261326198418031982181308396928621868062829198418031813080628291803183968194))).map Grid.toRows)
private def box5620_9_gram94_run0 : Option (Grid 12) := box5620_9_gram94_run0Rows.map Grid.ofRows
private theorem box5620_9_gram94_run0_eq : (box5620_9_gram84_right.bind (run row5620Orientation.signs 8 0x9841982181302130321083962186819493849184806243818261326198418031982181308396928621868062829198418031813080628291803183968194)) = box5620_9_gram94_run0 := by decide +kernel

private def box5620_9_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram94_run0.bind (run row5620Orientation.signs 8 0x98419821813021303210839621868194938491848062438182613261984180319821813083969286218680628291))).map Grid.toRows)
private def box5620_9_gram94_run8 : Option (Grid 12) := box5620_9_gram94_run8Rows.map Grid.ofRows
private theorem box5620_9_gram94_run8_eq : (box5620_9_gram94_run0.bind (run row5620Orientation.signs 8 0x98419821813021303210839621868194938491848062438182613261984180319821813083969286218680628291)) = box5620_9_gram94_run8 := by decide +kernel

private def box5620_9_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram94_run8.bind (run row5620Orientation.signs 8 0x984198218130213032108396218681949384918480624381826132619841))).map Grid.toRows)
private def box5620_9_gram94_run16 : Option (Grid 12) := box5620_9_gram94_run16Rows.map Grid.ofRows
private theorem box5620_9_gram94_run16_eq : (box5620_9_gram94_run8.bind (run row5620Orientation.signs 8 0x984198218130213032108396218681949384918480624381826132619841)) = box5620_9_gram94_run16 := by decide +kernel

private def box5620_9_gram94_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5620_9_gram94_run16.bind (run row5620Orientation.signs 7 0x9841982181302130321083962186))).map Grid.toRows)
private def box5620_9_gram94_run24 : Option (Grid 12) := box5620_9_gram94_run24Rows.map Grid.ofRows
private theorem box5620_9_gram94_run24_eq : (box5620_9_gram94_run16.bind (run row5620Orientation.signs 7 0x9841982181302130321083962186)) = box5620_9_gram94_run24 := by decide +kernel

private theorem box5620_9_gram94_run : box5620_9_gram84_right.bind (run row5620Orientation.signs 31 0x9841982181302130321083962186819493849184806243818261326198418031982181308396928621868062829198418031813080628291803183968194) = box5620_9_gram94_run24 :=
  run_from_eq row5620Orientation.signs 8 23 0x9841982181302130321083962186819493849184806243818261326198418031982181308396928621868062829198418031813080628291803183968194 box5620_9_gram94_run0_eq (run_from_eq row5620Orientation.signs 8 15 0x98419821813021303210839621868194938491848062438182613261984180319821813083969286218680628291 box5620_9_gram94_run8_eq (run_from_eq row5620Orientation.signs 8 7 0x984198218130213032108396218681949384918480624381826132619841 box5620_9_gram94_run16_eq (box5620_9_gram94_run24_eq)))

def box5620_9_gram94 : Tree 12 := .close 31 0x9841982181302130321083962186819493849184806243818261326198418031982181308396928621868062829198418031813080628291803183968194
private theorem box5620_9_gram94_checked : box5620_9_gram94.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram84_right = true :=
  Tree.checkToFrom_close_eq box5620_9_gram94_run (by decide +kernel)

def box5620_9_gram84 : Tree 12 := .split 6 0xb38793767693937676939073 1 9 (65390315839521) box5620_9_gram85 box5620_9_gram94
private theorem box5620_9_gram84_checked : box5620_9_gram84.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram62_right = true :=
  Tree.checkToFrom_split_eq box5620_9_gram84_run box5620_9_gram84_left_eq box5620_9_gram84_right_eq box5620_9_gram85_checked box5620_9_gram94_checked

def box5620_9_gram62 : Tree 12 := .split 3 0x726390739843 7 9 (-69358615698396) box5620_9_gram63 box5620_9_gram84
theorem box5620_9_gram62_checked : box5620_9_gram62.checkToFrom row5620Orientation.signs (fun _ => false) box5620_9_gram61_left = true :=
  Tree.checkToFrom_split_eq box5620_9_gram62_run box5620_9_gram62_left_eq box5620_9_gram62_right_eq box5620_9_gram63_checked box5620_9_gram84_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
