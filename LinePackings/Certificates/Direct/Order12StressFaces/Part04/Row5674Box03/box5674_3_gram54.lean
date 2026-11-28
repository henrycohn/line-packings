module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box03.Bounds

/-! # Gram checks for row 5674 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_3_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram0_right.bind (run row5674Orientation.signs 7 0x3210b26360323261723021303210))).map Grid.toRows)
private def box5674_3_gram54_run0 : Option (Grid 12) := box5674_3_gram54_run0Rows.map Grid.ofRows
private theorem box5674_3_gram54_run0_eq : (box5674_3_gram0_right.bind (run row5674Orientation.signs 7 0x3210b26360323261723021303210)) = box5674_3_gram54_run0 := by decide +kernel

private theorem box5674_3_gram54_run : box5674_3_gram0_right.bind (run row5674Orientation.signs 7 0x3210b26360323261723021303210) = box5674_3_gram54_run0 :=
  box5674_3_gram54_run0_eq

private def box5674_3_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram54_run0 0 0 1 9 (105279960021136) false).map Grid.toRows)
private def box5674_3_gram54_left : Option (Grid 12) := box5674_3_gram54_leftRows.map Grid.ofRows
private theorem box5674_3_gram54_left_eq : splitChild? row5674Orientation.signs box5674_3_gram54_run0 0 0 1 9 (105279960021136) false = box5674_3_gram54_left := by decide +kernel

private def box5674_3_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram54_run0 0 0 1 9 (105279960021136) true).map Grid.toRows)
private def box5674_3_gram54_right : Option (Grid 12) := box5674_3_gram54_rightRows.map Grid.ofRows
private theorem box5674_3_gram54_right_eq : splitChild? row5674Orientation.signs box5674_3_gram54_run0 0 0 1 9 (105279960021136) true = box5674_3_gram54_right := by decide +kernel

private theorem box5674_3_gram55_run : box5674_3_gram54_left.bind (run row5674Orientation.signs 0 0x0) = box5674_3_gram54_left :=
  run_from_zero row5674Orientation.signs 0 box5674_3_gram54_left

private def box5674_3_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram54_left 0 0 3 9 (-129712868400371) false).map Grid.toRows)
private def box5674_3_gram55_left : Option (Grid 12) := box5674_3_gram55_leftRows.map Grid.ofRows
private theorem box5674_3_gram55_left_eq : splitChild? row5674Orientation.signs box5674_3_gram54_left 0 0 3 9 (-129712868400371) false = box5674_3_gram55_left := by decide +kernel

private def box5674_3_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram54_left 0 0 3 9 (-129712868400371) true).map Grid.toRows)
private def box5674_3_gram55_right : Option (Grid 12) := box5674_3_gram55_rightRows.map Grid.ofRows
private theorem box5674_3_gram55_right_eq : splitChild? row5674Orientation.signs box5674_3_gram54_left 0 0 3 9 (-129712868400371) true = box5674_3_gram55_right := by decide +kernel

private def box5674_3_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram55_left.bind (run row5674Orientation.signs 1 0x9073))).map Grid.toRows)
private def box5674_3_gram56_run0 : Option (Grid 12) := box5674_3_gram56_run0Rows.map Grid.ofRows
private theorem box5674_3_gram56_run0_eq : (box5674_3_gram55_left.bind (run row5674Orientation.signs 1 0x9073)) = box5674_3_gram56_run0 := by decide +kernel

private theorem box5674_3_gram56_run : box5674_3_gram55_left.bind (run row5674Orientation.signs 1 0x9073) = box5674_3_gram56_run0 :=
  box5674_3_gram56_run0_eq

private def box5674_3_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram56_run0 0 0 7 9 (-63937605559043) false).map Grid.toRows)
private def box5674_3_gram56_left : Option (Grid 12) := box5674_3_gram56_leftRows.map Grid.ofRows
private theorem box5674_3_gram56_left_eq : splitChild? row5674Orientation.signs box5674_3_gram56_run0 0 0 7 9 (-63937605559043) false = box5674_3_gram56_left := by decide +kernel

private def box5674_3_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram56_run0 0 0 7 9 (-63937605559043) true).map Grid.toRows)
private def box5674_3_gram56_right : Option (Grid 12) := box5674_3_gram56_rightRows.map Grid.ofRows
private theorem box5674_3_gram56_right_eq : splitChild? row5674Orientation.signs box5674_3_gram56_run0 0 0 7 9 (-63937605559043) true = box5674_3_gram56_right := by decide +kernel

private theorem box5674_3_gram57_run : box5674_3_gram56_left.bind (run row5674Orientation.signs 0 0x0) = box5674_3_gram56_left :=
  run_from_zero row5674Orientation.signs 0 box5674_3_gram56_left

private def box5674_3_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram56_left 0 0 1 9 (61054112588889) false).map Grid.toRows)
private def box5674_3_gram57_left : Option (Grid 12) := box5674_3_gram57_leftRows.map Grid.ofRows
private theorem box5674_3_gram57_left_eq : splitChild? row5674Orientation.signs box5674_3_gram56_left 0 0 1 9 (61054112588889) false = box5674_3_gram57_left := by decide +kernel

private def box5674_3_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram56_left 0 0 1 9 (61054112588889) true).map Grid.toRows)
private def box5674_3_gram57_right : Option (Grid 12) := box5674_3_gram57_rightRows.map Grid.ofRows
private theorem box5674_3_gram57_right_eq : splitChild? row5674Orientation.signs box5674_3_gram56_left 0 0 1 9 (61054112588889) true = box5674_3_gram57_right := by decide +kernel

private theorem box5674_3_gram58_run : box5674_3_gram57_left.bind (run row5674Orientation.signs 0 0x0) = box5674_3_gram57_left :=
  run_from_zero row5674Orientation.signs 0 box5674_3_gram57_left

private def box5674_3_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram57_left 0 0 3 9 (-167489247583308) false).map Grid.toRows)
private def box5674_3_gram58_left : Option (Grid 12) := box5674_3_gram58_leftRows.map Grid.ofRows
private theorem box5674_3_gram58_left_eq : splitChild? row5674Orientation.signs box5674_3_gram57_left 0 0 3 9 (-167489247583308) false = box5674_3_gram58_left := by decide +kernel

private def box5674_3_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram57_left 0 0 3 9 (-167489247583308) true).map Grid.toRows)
private def box5674_3_gram58_right : Option (Grid 12) := box5674_3_gram58_rightRows.map Grid.ofRows
private theorem box5674_3_gram58_right_eq : splitChild? row5674Orientation.signs box5674_3_gram57_left 0 0 3 9 (-167489247583308) true = box5674_3_gram58_right := by decide +kernel

private def box5674_3_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram58_left.bind (run row5674Orientation.signs 6 0xa173a3977196769390739063))).map Grid.toRows)
private def box5674_3_gram59_run0 : Option (Grid 12) := box5674_3_gram59_run0Rows.map Grid.ofRows
private theorem box5674_3_gram59_run0_eq : (box5674_3_gram58_left.bind (run row5674Orientation.signs 6 0xa173a3977196769390739063)) = box5674_3_gram59_run0 := by decide +kernel

private theorem box5674_3_gram59_run : box5674_3_gram58_left.bind (run row5674Orientation.signs 6 0xa173a3977196769390739063) = box5674_3_gram59_run0 :=
  box5674_3_gram59_run0_eq

private def box5674_3_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram59_run0 0 0 1 9 (38941188872765) false).map Grid.toRows)
private def box5674_3_gram59_left : Option (Grid 12) := box5674_3_gram59_leftRows.map Grid.ofRows
private theorem box5674_3_gram59_left_eq : splitChild? row5674Orientation.signs box5674_3_gram59_run0 0 0 1 9 (38941188872765) false = box5674_3_gram59_left := by decide +kernel

private def box5674_3_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram59_run0 0 0 1 9 (38941188872765) true).map Grid.toRows)
private def box5674_3_gram59_right : Option (Grid 12) := box5674_3_gram59_rightRows.map Grid.ofRows
private theorem box5674_3_gram59_right_eq : splitChild? row5674Orientation.signs box5674_3_gram59_run0 0 0 1 9 (38941188872765) true = box5674_3_gram59_right := by decide +kernel

private def box5674_3_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram59_left.bind (run row5674Orientation.signs 8 0x72a575907290907695a250927691a29192612190))).map Grid.toRows)
private def box5674_3_gram60_run0 : Option (Grid 12) := box5674_3_gram60_run0Rows.map Grid.ofRows
private theorem box5674_3_gram60_run0_eq : (box5674_3_gram59_left.bind (run row5674Orientation.signs 8 0x72a575907290907695a250927691a29192612190)) = box5674_3_gram60_run0 := by decide +kernel

private def box5674_3_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram60_run0.bind (run row5674Orientation.signs 2 0x72a57590))).map Grid.toRows)
private def box5674_3_gram60_run8 : Option (Grid 12) := box5674_3_gram60_run8Rows.map Grid.ofRows
private theorem box5674_3_gram60_run8_eq : (box5674_3_gram60_run0.bind (run row5674Orientation.signs 2 0x72a57590)) = box5674_3_gram60_run8 := by decide +kernel

private theorem box5674_3_gram60_run : box5674_3_gram59_left.bind (run row5674Orientation.signs 10 0x72a575907290907695a250927691a29192612190) = box5674_3_gram60_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0x72a575907290907695a250927691a29192612190 box5674_3_gram60_run0_eq (box5674_3_gram60_run8_eq)

def box5674_3_gram60 : Tree 12 := .close 10 0x72a575907290907695a250927691a29192612190
private theorem box5674_3_gram60_checked : box5674_3_gram60.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram59_left = true :=
  Tree.checkToFrom_close_eq box5674_3_gram60_run (by decide +kernel)

private def box5674_3_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram59_right.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_3_gram61_run0 : Option (Grid 12) := box5674_3_gram61_run0Rows.map Grid.ofRows
private theorem box5674_3_gram61_run0_eq : (box5674_3_gram59_right.bind (run row5674Orientation.signs 1 0x9031)) = box5674_3_gram61_run0 := by decide +kernel

private theorem box5674_3_gram61_run : box5674_3_gram59_right.bind (run row5674Orientation.signs 1 0x9031) = box5674_3_gram61_run0 :=
  box5674_3_gram61_run0_eq

def box5674_3_gram61 : Tree 12 := .close 1 0x9031
private theorem box5674_3_gram61_checked : box5674_3_gram61.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram59_right = true :=
  Tree.checkToFrom_close_eq box5674_3_gram61_run (by decide +kernel)

def box5674_3_gram59 : Tree 12 := .split 6 0xa173a3977196769390739063 1 9 (38941188872765) box5674_3_gram60 box5674_3_gram61
private theorem box5674_3_gram59_checked : box5674_3_gram59.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram58_left = true :=
  Tree.checkToFrom_split_eq box5674_3_gram59_run box5674_3_gram59_left_eq box5674_3_gram59_right_eq box5674_3_gram60_checked box5674_3_gram61_checked

private def box5674_3_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram58_right.bind (run row5674Orientation.signs 5 0xa697a397719676939063))).map Grid.toRows)
private def box5674_3_gram62_run0 : Option (Grid 12) := box5674_3_gram62_run0Rows.map Grid.ofRows
private theorem box5674_3_gram62_run0_eq : (box5674_3_gram58_right.bind (run row5674Orientation.signs 5 0xa697a397719676939063)) = box5674_3_gram62_run0 := by decide +kernel

private theorem box5674_3_gram62_run : box5674_3_gram58_right.bind (run row5674Orientation.signs 5 0xa697a397719676939063) = box5674_3_gram62_run0 :=
  box5674_3_gram62_run0_eq

private def box5674_3_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram62_run0 0 0 7 9 (-87492275760244) false).map Grid.toRows)
private def box5674_3_gram62_left : Option (Grid 12) := box5674_3_gram62_leftRows.map Grid.ofRows
private theorem box5674_3_gram62_left_eq : splitChild? row5674Orientation.signs box5674_3_gram62_run0 0 0 7 9 (-87492275760244) false = box5674_3_gram62_left := by decide +kernel

private def box5674_3_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram62_run0 0 0 7 9 (-87492275760244) true).map Grid.toRows)
private def box5674_3_gram62_right : Option (Grid 12) := box5674_3_gram62_rightRows.map Grid.ofRows
private theorem box5674_3_gram62_right_eq : splitChild? row5674Orientation.signs box5674_3_gram62_run0 0 0 7 9 (-87492275760244) true = box5674_3_gram62_right := by decide +kernel

private def box5674_3_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram62_left.bind (run row5674Orientation.signs 5 0xa173a063a697a3977693))).map Grid.toRows)
private def box5674_3_gram63_run0 : Option (Grid 12) := box5674_3_gram63_run0Rows.map Grid.ofRows
private theorem box5674_3_gram63_run0_eq : (box5674_3_gram62_left.bind (run row5674Orientation.signs 5 0xa173a063a697a3977693)) = box5674_3_gram63_run0 := by decide +kernel

private theorem box5674_3_gram63_run : box5674_3_gram62_left.bind (run row5674Orientation.signs 5 0xa173a063a697a3977693) = box5674_3_gram63_run0 :=
  box5674_3_gram63_run0_eq

private def box5674_3_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram63_run0 0 0 1 9 (38941188872765) false).map Grid.toRows)
private def box5674_3_gram63_left : Option (Grid 12) := box5674_3_gram63_leftRows.map Grid.ofRows
private theorem box5674_3_gram63_left_eq : splitChild? row5674Orientation.signs box5674_3_gram63_run0 0 0 1 9 (38941188872765) false = box5674_3_gram63_left := by decide +kernel

private def box5674_3_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram63_run0 0 0 1 9 (38941188872765) true).map Grid.toRows)
private def box5674_3_gram63_right : Option (Grid 12) := box5674_3_gram63_rightRows.map Grid.ofRows
private theorem box5674_3_gram63_right_eq : splitChild? row5674Orientation.signs box5674_3_gram63_run0 0 0 1 9 (38941188872765) true = box5674_3_gram63_right := by decide +kernel

private def box5674_3_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram63_left.bind (run row5674Orientation.signs 8 0xa27575a27592a29172917590219072a9a176a295a17395a250a2a691a291926171902190))).map Grid.toRows)
private def box5674_3_gram64_run0 : Option (Grid 12) := box5674_3_gram64_run0Rows.map Grid.ofRows
private theorem box5674_3_gram64_run0_eq : (box5674_3_gram63_left.bind (run row5674Orientation.signs 8 0xa27575a27592a29172917590219072a9a176a295a17395a250a2a691a291926171902190)) = box5674_3_gram64_run0 := by decide +kernel

private def box5674_3_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram64_run0.bind (run row5674Orientation.signs 8 0xa27575a27592a29172917590219072a9a176a295))).map Grid.toRows)
private def box5674_3_gram64_run8 : Option (Grid 12) := box5674_3_gram64_run8Rows.map Grid.ofRows
private theorem box5674_3_gram64_run8_eq : (box5674_3_gram64_run0.bind (run row5674Orientation.signs 8 0xa27575a27592a29172917590219072a9a176a295)) = box5674_3_gram64_run8 := by decide +kernel

private def box5674_3_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram64_run8.bind (run row5674Orientation.signs 2 0xa27575a2))).map Grid.toRows)
private def box5674_3_gram64_run16 : Option (Grid 12) := box5674_3_gram64_run16Rows.map Grid.ofRows
private theorem box5674_3_gram64_run16_eq : (box5674_3_gram64_run8.bind (run row5674Orientation.signs 2 0xa27575a2)) = box5674_3_gram64_run16 := by decide +kernel

private theorem box5674_3_gram64_run : box5674_3_gram63_left.bind (run row5674Orientation.signs 18 0xa27575a27592a29172917590219072a9a176a295a17395a250a2a691a291926171902190) = box5674_3_gram64_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0xa27575a27592a29172917590219072a9a176a295a17395a250a2a691a291926171902190 box5674_3_gram64_run0_eq (run_from_eq row5674Orientation.signs 8 2 0xa27575a27592a29172917590219072a9a176a295 box5674_3_gram64_run8_eq (box5674_3_gram64_run16_eq))

def box5674_3_gram64 : Tree 12 := .close 18 0xa27575a27592a29172917590219072a9a176a295a17395a250a2a691a291926171902190
private theorem box5674_3_gram64_checked : box5674_3_gram64.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram63_left = true :=
  Tree.checkToFrom_close_eq box5674_3_gram64_run (by decide +kernel)

private def box5674_3_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram63_right.bind (run row5674Orientation.signs 8 0xa29595a2a29595a2a29595a2a2919261))).map Grid.toRows)
private def box5674_3_gram65_run0 : Option (Grid 12) := box5674_3_gram65_run0Rows.map Grid.ofRows
private theorem box5674_3_gram65_run0_eq : (box5674_3_gram63_right.bind (run row5674Orientation.signs 8 0xa29595a2a29595a2a29595a2a2919261)) = box5674_3_gram65_run0 := by decide +kernel

private theorem box5674_3_gram65_run : box5674_3_gram63_right.bind (run row5674Orientation.signs 8 0xa29595a2a29595a2a29595a2a2919261) = box5674_3_gram65_run0 :=
  box5674_3_gram65_run0_eq

private def box5674_3_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram65_run0 0 0 3 9 (-148601057991840) false).map Grid.toRows)
private def box5674_3_gram65_left : Option (Grid 12) := box5674_3_gram65_leftRows.map Grid.ofRows
private theorem box5674_3_gram65_left_eq : splitChild? row5674Orientation.signs box5674_3_gram65_run0 0 0 3 9 (-148601057991840) false = box5674_3_gram65_left := by decide +kernel

private def box5674_3_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram65_run0 0 0 3 9 (-148601057991840) true).map Grid.toRows)
private def box5674_3_gram65_right : Option (Grid 12) := box5674_3_gram65_rightRows.map Grid.ofRows
private theorem box5674_3_gram65_right_eq : splitChild? row5674Orientation.signs box5674_3_gram65_run0 0 0 3 9 (-148601057991840) true = box5674_3_gram65_right := by decide +kernel

private def box5674_3_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram65_left.bind (run row5674Orientation.signs 8 0x72a5a2917590a17395a25062a291926172902190a397609790739063))).map Grid.toRows)
private def box5674_3_gram66_run0 : Option (Grid 12) := box5674_3_gram66_run0Rows.map Grid.ofRows
private theorem box5674_3_gram66_run0_eq : (box5674_3_gram65_left.bind (run row5674Orientation.signs 8 0x72a5a2917590a17395a25062a291926172902190a397609790739063)) = box5674_3_gram66_run0 := by decide +kernel

private def box5674_3_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram66_run0.bind (run row5674Orientation.signs 6 0x72a5a2917590a17395a25062))).map Grid.toRows)
private def box5674_3_gram66_run8 : Option (Grid 12) := box5674_3_gram66_run8Rows.map Grid.ofRows
private theorem box5674_3_gram66_run8_eq : (box5674_3_gram66_run0.bind (run row5674Orientation.signs 6 0x72a5a2917590a17395a25062)) = box5674_3_gram66_run8 := by decide +kernel

private theorem box5674_3_gram66_run : box5674_3_gram65_left.bind (run row5674Orientation.signs 14 0x72a5a2917590a17395a25062a291926172902190a397609790739063) = box5674_3_gram66_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0x72a5a2917590a17395a25062a291926172902190a397609790739063 box5674_3_gram66_run0_eq (box5674_3_gram66_run8_eq)

def box5674_3_gram66 : Tree 12 := .close 14 0x72a5a2917590a17395a25062a291926172902190a397609790739063
private theorem box5674_3_gram66_checked : box5674_3_gram66.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram65_left = true :=
  Tree.checkToFrom_close_eq box5674_3_gram66_run (by decide +kernel)

private def box5674_3_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram65_right.bind (run row5674Orientation.signs 8 0x9732321092a7a297329772a5a295729395a2a29192617590213032103296a295a17395a250626032a29192612130a3973296a17676939063))).map Grid.toRows)
private def box5674_3_gram67_run0 : Option (Grid 12) := box5674_3_gram67_run0Rows.map Grid.ofRows
private theorem box5674_3_gram67_run0_eq : (box5674_3_gram65_right.bind (run row5674Orientation.signs 8 0x9732321092a7a297329772a5a295729395a2a29192617590213032103296a295a17395a250626032a29192612130a3973296a17676939063)) = box5674_3_gram67_run0 := by decide +kernel

private def box5674_3_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram67_run0.bind (run row5674Orientation.signs 8 0x9732321092a7a297329772a5a295729395a2a29192617590213032103296a295a17395a250626032))).map Grid.toRows)
private def box5674_3_gram67_run8 : Option (Grid 12) := box5674_3_gram67_run8Rows.map Grid.ofRows
private theorem box5674_3_gram67_run8_eq : (box5674_3_gram67_run0.bind (run row5674Orientation.signs 8 0x9732321092a7a297329772a5a295729395a2a29192617590213032103296a295a17395a250626032)) = box5674_3_gram67_run8 := by decide +kernel

private def box5674_3_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram67_run8.bind (run row5674Orientation.signs 8 0x9732321092a7a297329772a5a295729395a2a29192617590))).map Grid.toRows)
private def box5674_3_gram67_run16 : Option (Grid 12) := box5674_3_gram67_run16Rows.map Grid.ofRows
private theorem box5674_3_gram67_run16_eq : (box5674_3_gram67_run8.bind (run row5674Orientation.signs 8 0x9732321092a7a297329772a5a295729395a2a29192617590)) = box5674_3_gram67_run16 := by decide +kernel

private def box5674_3_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram67_run16.bind (run row5674Orientation.signs 4 0x9732321092a7a297))).map Grid.toRows)
private def box5674_3_gram67_run24 : Option (Grid 12) := box5674_3_gram67_run24Rows.map Grid.ofRows
private theorem box5674_3_gram67_run24_eq : (box5674_3_gram67_run16.bind (run row5674Orientation.signs 4 0x9732321092a7a297)) = box5674_3_gram67_run24 := by decide +kernel

private theorem box5674_3_gram67_run : box5674_3_gram65_right.bind (run row5674Orientation.signs 28 0x9732321092a7a297329772a5a295729395a2a29192617590213032103296a295a17395a250626032a29192612130a3973296a17676939063) = box5674_3_gram67_run24 :=
  run_from_eq row5674Orientation.signs 8 20 0x9732321092a7a297329772a5a295729395a2a29192617590213032103296a295a17395a250626032a29192612130a3973296a17676939063 box5674_3_gram67_run0_eq (run_from_eq row5674Orientation.signs 8 12 0x9732321092a7a297329772a5a295729395a2a29192617590213032103296a295a17395a250626032 box5674_3_gram67_run8_eq (run_from_eq row5674Orientation.signs 8 4 0x9732321092a7a297329772a5a295729395a2a29192617590 box5674_3_gram67_run16_eq (box5674_3_gram67_run24_eq)))

def box5674_3_gram67 : Tree 12 := .close 28 0x9732321092a7a297329772a5a295729395a2a29192617590213032103296a295a17395a250626032a29192612130a3973296a17676939063
private theorem box5674_3_gram67_checked : box5674_3_gram67.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram65_right = true :=
  Tree.checkToFrom_close_eq box5674_3_gram67_run (by decide +kernel)

def box5674_3_gram65 : Tree 12 := .split 8 0xa29595a2a29595a2a29595a2a2919261 3 9 (-148601057991840) box5674_3_gram66 box5674_3_gram67
private theorem box5674_3_gram65_checked : box5674_3_gram65.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram63_right = true :=
  Tree.checkToFrom_split_eq box5674_3_gram65_run box5674_3_gram65_left_eq box5674_3_gram65_right_eq box5674_3_gram66_checked box5674_3_gram67_checked

def box5674_3_gram63 : Tree 12 := .split 5 0xa173a063a697a3977693 1 9 (38941188872765) box5674_3_gram64 box5674_3_gram65
private theorem box5674_3_gram63_checked : box5674_3_gram63.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram62_left = true :=
  Tree.checkToFrom_split_eq box5674_3_gram63_run box5674_3_gram63_left_eq box5674_3_gram63_right_eq box5674_3_gram64_checked box5674_3_gram65_checked

private def box5674_3_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram62_right.bind (run row5674Orientation.signs 8 0x312032a7219772a5a29595a27590a29772a5a29595a27590a29772a5a29595a275907290a29595a2a29192612190a295a17395a25062a29192612190a3976097a1767693a1739073))).map Grid.toRows)
private def box5674_3_gram68_run0 : Option (Grid 12) := box5674_3_gram68_run0Rows.map Grid.ofRows
private theorem box5674_3_gram68_run0_eq : (box5674_3_gram62_right.bind (run row5674Orientation.signs 8 0x312032a7219772a5a29595a27590a29772a5a29595a27590a29772a5a29595a275907290a29595a2a29192612190a295a17395a25062a29192612190a3976097a1767693a1739073)) = box5674_3_gram68_run0 := by decide +kernel

private def box5674_3_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram68_run0.bind (run row5674Orientation.signs 8 0x312032a7219772a5a29595a27590a29772a5a29595a27590a29772a5a29595a275907290a29595a2a29192612190a295a17395a25062a291))).map Grid.toRows)
private def box5674_3_gram68_run8 : Option (Grid 12) := box5674_3_gram68_run8Rows.map Grid.ofRows
private theorem box5674_3_gram68_run8_eq : (box5674_3_gram68_run0.bind (run row5674Orientation.signs 8 0x312032a7219772a5a29595a27590a29772a5a29595a27590a29772a5a29595a275907290a29595a2a29192612190a295a17395a25062a291)) = box5674_3_gram68_run8 := by decide +kernel

private def box5674_3_gram68_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram68_run8.bind (run row5674Orientation.signs 8 0x312032a7219772a5a29595a27590a29772a5a29595a27590a29772a5a29595a275907290a29595a2))).map Grid.toRows)
private def box5674_3_gram68_run16 : Option (Grid 12) := box5674_3_gram68_run16Rows.map Grid.ofRows
private theorem box5674_3_gram68_run16_eq : (box5674_3_gram68_run8.bind (run row5674Orientation.signs 8 0x312032a7219772a5a29595a27590a29772a5a29595a27590a29772a5a29595a275907290a29595a2)) = box5674_3_gram68_run16 := by decide +kernel

private def box5674_3_gram68_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram68_run16.bind (run row5674Orientation.signs 8 0x312032a7219772a5a29595a27590a29772a5a29595a27590))).map Grid.toRows)
private def box5674_3_gram68_run24 : Option (Grid 12) := box5674_3_gram68_run24Rows.map Grid.ofRows
private theorem box5674_3_gram68_run24_eq : (box5674_3_gram68_run16.bind (run row5674Orientation.signs 8 0x312032a7219772a5a29595a27590a29772a5a29595a27590)) = box5674_3_gram68_run24 := by decide +kernel

private def box5674_3_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram68_run24.bind (run row5674Orientation.signs 4 0x312032a7219772a5))).map Grid.toRows)
private def box5674_3_gram68_run32 : Option (Grid 12) := box5674_3_gram68_run32Rows.map Grid.ofRows
private theorem box5674_3_gram68_run32_eq : (box5674_3_gram68_run24.bind (run row5674Orientation.signs 4 0x312032a7219772a5)) = box5674_3_gram68_run32 := by decide +kernel

private theorem box5674_3_gram68_run : box5674_3_gram62_right.bind (run row5674Orientation.signs 36 0x312032a7219772a5a29595a27590a29772a5a29595a27590a29772a5a29595a275907290a29595a2a29192612190a295a17395a25062a29192612190a3976097a1767693a1739073) = box5674_3_gram68_run32 :=
  run_from_eq row5674Orientation.signs 8 28 0x312032a7219772a5a29595a27590a29772a5a29595a27590a29772a5a29595a275907290a29595a2a29192612190a295a17395a25062a29192612190a3976097a1767693a1739073 box5674_3_gram68_run0_eq (run_from_eq row5674Orientation.signs 8 20 0x312032a7219772a5a29595a27590a29772a5a29595a27590a29772a5a29595a275907290a29595a2a29192612190a295a17395a25062a291 box5674_3_gram68_run8_eq (run_from_eq row5674Orientation.signs 8 12 0x312032a7219772a5a29595a27590a29772a5a29595a27590a29772a5a29595a275907290a29595a2 box5674_3_gram68_run16_eq (run_from_eq row5674Orientation.signs 8 4 0x312032a7219772a5a29595a27590a29772a5a29595a27590 box5674_3_gram68_run24_eq (box5674_3_gram68_run32_eq))))

def box5674_3_gram68 : Tree 12 := .close 36 0x312032a7219772a5a29595a27590a29772a5a29595a27590a29772a5a29595a275907290a29595a2a29192612190a295a17395a25062a29192612190a3976097a1767693a1739073
private theorem box5674_3_gram68_checked : box5674_3_gram68.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram62_right = true :=
  Tree.checkToFrom_close_eq box5674_3_gram68_run (by decide +kernel)

def box5674_3_gram62 : Tree 12 := .split 5 0xa697a397719676939063 7 9 (-87492275760244) box5674_3_gram63 box5674_3_gram68
private theorem box5674_3_gram62_checked : box5674_3_gram62.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram58_right = true :=
  Tree.checkToFrom_split_eq box5674_3_gram62_run box5674_3_gram62_left_eq box5674_3_gram62_right_eq box5674_3_gram63_checked box5674_3_gram68_checked

def box5674_3_gram58 : Tree 12 := .split 0 0x0 3 9 (-167489247583308) box5674_3_gram59 box5674_3_gram62
private theorem box5674_3_gram58_checked : box5674_3_gram58.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram57_left = true :=
  Tree.checkToFrom_split_eq box5674_3_gram58_run box5674_3_gram58_left_eq box5674_3_gram58_right_eq box5674_3_gram59_checked box5674_3_gram62_checked

private theorem box5674_3_gram69_run : box5674_3_gram57_right.bind (run row5674Orientation.signs 0 0x0) = box5674_3_gram57_right :=
  run_from_zero row5674Orientation.signs 0 box5674_3_gram57_right

private def box5674_3_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram57_right 0 0 3 9 (-158920169016973) false).map Grid.toRows)
private def box5674_3_gram69_left : Option (Grid 12) := box5674_3_gram69_leftRows.map Grid.ofRows
private theorem box5674_3_gram69_left_eq : splitChild? row5674Orientation.signs box5674_3_gram57_right 0 0 3 9 (-158920169016973) false = box5674_3_gram69_left := by decide +kernel

private def box5674_3_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram57_right 0 0 3 9 (-158920169016973) true).map Grid.toRows)
private def box5674_3_gram69_right : Option (Grid 12) := box5674_3_gram69_rightRows.map Grid.ofRows
private theorem box5674_3_gram69_right_eq : splitChild? row5674Orientation.signs box5674_3_gram57_right 0 0 3 9 (-158920169016973) true = box5674_3_gram69_right := by decide +kernel

private def box5674_3_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram69_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_3_gram70_run0 : Option (Grid 12) := box5674_3_gram70_run0Rows.map Grid.ofRows
private theorem box5674_3_gram70_run0_eq : (box5674_3_gram69_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_3_gram70_run0 := by decide +kernel

private theorem box5674_3_gram70_run : box5674_3_gram69_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_3_gram70_run0 :=
  box5674_3_gram70_run0_eq

def box5674_3_gram70 : Tree 12 := .close 1 0x9031
private theorem box5674_3_gram70_checked : box5674_3_gram70.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram69_left = true :=
  Tree.checkToFrom_close_eq box5674_3_gram70_run (by decide +kernel)

private def box5674_3_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram69_right.bind (run row5674Orientation.signs 6 0x4290b396b932409191739063))).map Grid.toRows)
private def box5674_3_gram71_run0 : Option (Grid 12) := box5674_3_gram71_run0Rows.map Grid.ofRows
private theorem box5674_3_gram71_run0_eq : (box5674_3_gram69_right.bind (run row5674Orientation.signs 6 0x4290b396b932409191739063)) = box5674_3_gram71_run0 := by decide +kernel

private theorem box5674_3_gram71_run : box5674_3_gram69_right.bind (run row5674Orientation.signs 6 0x4290b396b932409191739063) = box5674_3_gram71_run0 :=
  box5674_3_gram71_run0_eq

private def box5674_3_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram71_run0 0 0 7 9 (-87492275760244) false).map Grid.toRows)
private def box5674_3_gram71_left : Option (Grid 12) := box5674_3_gram71_leftRows.map Grid.ofRows
private theorem box5674_3_gram71_left_eq : splitChild? row5674Orientation.signs box5674_3_gram71_run0 0 0 7 9 (-87492275760244) false = box5674_3_gram71_left := by decide +kernel

private def box5674_3_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram71_run0 0 0 7 9 (-87492275760244) true).map Grid.toRows)
private def box5674_3_gram71_right : Option (Grid 12) := box5674_3_gram71_rightRows.map Grid.ofRows
private theorem box5674_3_gram71_right_eq : splitChild? row5674Orientation.signs box5674_3_gram71_run0 0 0 7 9 (-87492275760244) true = box5674_3_gram71_right := by decide +kernel

private theorem box5674_3_gram72_run : box5674_3_gram71_left.bind (run row5674Orientation.signs 0 0x0) = box5674_3_gram71_left :=
  run_from_zero row5674Orientation.signs 0 box5674_3_gram71_left

private def box5674_3_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram71_left 0 0 3 9 (-144316518708672) false).map Grid.toRows)
private def box5674_3_gram72_left : Option (Grid 12) := box5674_3_gram72_leftRows.map Grid.ofRows
private theorem box5674_3_gram72_left_eq : splitChild? row5674Orientation.signs box5674_3_gram71_left 0 0 3 9 (-144316518708672) false = box5674_3_gram72_left := by decide +kernel

private def box5674_3_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram71_left 0 0 3 9 (-144316518708672) true).map Grid.toRows)
private def box5674_3_gram72_right : Option (Grid 12) := box5674_3_gram72_rightRows.map Grid.ofRows
private theorem box5674_3_gram72_right_eq : splitChild? row5674Orientation.signs box5674_3_gram71_left 0 0 3 9 (-144316518708672) true = box5674_3_gram72_right := by decide +kernel

private def box5674_3_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram72_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_3_gram73_run0 : Option (Grid 12) := box5674_3_gram73_run0Rows.map Grid.ofRows
private theorem box5674_3_gram73_run0_eq : (box5674_3_gram72_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_3_gram73_run0 := by decide +kernel

private theorem box5674_3_gram73_run : box5674_3_gram72_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_3_gram73_run0 :=
  box5674_3_gram73_run0_eq

def box5674_3_gram73 : Tree 12 := .close 1 0x9031
private theorem box5674_3_gram73_checked : box5674_3_gram73.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram72_left = true :=
  Tree.checkToFrom_close_eq box5674_3_gram73_run (by decide +kernel)

private def box5674_3_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram72_right.bind (run row5674Orientation.signs 8 0x72a5a2957293759095a2506260323210a2932130a39732969063))).map Grid.toRows)
private def box5674_3_gram74_run0 : Option (Grid 12) := box5674_3_gram74_run0Rows.map Grid.ofRows
private theorem box5674_3_gram74_run0_eq : (box5674_3_gram72_right.bind (run row5674Orientation.signs 8 0x72a5a2957293759095a2506260323210a2932130a39732969063)) = box5674_3_gram74_run0 := by decide +kernel

private def box5674_3_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram74_run0.bind (run row5674Orientation.signs 5 0x72a5a2957293759095a2))).map Grid.toRows)
private def box5674_3_gram74_run8 : Option (Grid 12) := box5674_3_gram74_run8Rows.map Grid.ofRows
private theorem box5674_3_gram74_run8_eq : (box5674_3_gram74_run0.bind (run row5674Orientation.signs 5 0x72a5a2957293759095a2)) = box5674_3_gram74_run8 := by decide +kernel

private theorem box5674_3_gram74_run : box5674_3_gram72_right.bind (run row5674Orientation.signs 13 0x72a5a2957293759095a2506260323210a2932130a39732969063) = box5674_3_gram74_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0x72a5a2957293759095a2506260323210a2932130a39732969063 box5674_3_gram74_run0_eq (box5674_3_gram74_run8_eq)

def box5674_3_gram74 : Tree 12 := .close 13 0x72a5a2957293759095a2506260323210a2932130a39732969063
private theorem box5674_3_gram74_checked : box5674_3_gram74.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram72_right = true :=
  Tree.checkToFrom_close_eq box5674_3_gram74_run (by decide +kernel)

def box5674_3_gram72 : Tree 12 := .split 0 0x0 3 9 (-144316518708672) box5674_3_gram73 box5674_3_gram74
private theorem box5674_3_gram72_checked : box5674_3_gram72.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram71_left = true :=
  Tree.checkToFrom_split_eq box5674_3_gram72_run box5674_3_gram72_left_eq box5674_3_gram72_right_eq box5674_3_gram73_checked box5674_3_gram74_checked

private def box5674_3_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram71_right.bind (run row5674Orientation.signs 8 0x42104297409772a5a295759074b895a2b430a29772a5a293b073b06250624391429140917290a3976097b79676939073b263))).map Grid.toRows)
private def box5674_3_gram75_run0 : Option (Grid 12) := box5674_3_gram75_run0Rows.map Grid.ofRows
private theorem box5674_3_gram75_run0_eq : (box5674_3_gram71_right.bind (run row5674Orientation.signs 8 0x42104297409772a5a295759074b895a2b430a29772a5a293b073b06250624391429140917290a3976097b79676939073b263)) = box5674_3_gram75_run0 := by decide +kernel

private def box5674_3_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram75_run0.bind (run row5674Orientation.signs 8 0x42104297409772a5a295759074b895a2b430a29772a5a293b073b062506243914291))).map Grid.toRows)
private def box5674_3_gram75_run8 : Option (Grid 12) := box5674_3_gram75_run8Rows.map Grid.ofRows
private theorem box5674_3_gram75_run8_eq : (box5674_3_gram75_run0.bind (run row5674Orientation.signs 8 0x42104297409772a5a295759074b895a2b430a29772a5a293b073b062506243914291)) = box5674_3_gram75_run8 := by decide +kernel

private def box5674_3_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram75_run8.bind (run row5674Orientation.signs 8 0x42104297409772a5a295759074b895a2b430))).map Grid.toRows)
private def box5674_3_gram75_run16 : Option (Grid 12) := box5674_3_gram75_run16Rows.map Grid.ofRows
private theorem box5674_3_gram75_run16_eq : (box5674_3_gram75_run8.bind (run row5674Orientation.signs 8 0x42104297409772a5a295759074b895a2b430)) = box5674_3_gram75_run16 := by decide +kernel

private def box5674_3_gram75_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram75_run16.bind (run row5674Orientation.signs 1 0x4210))).map Grid.toRows)
private def box5674_3_gram75_run24 : Option (Grid 12) := box5674_3_gram75_run24Rows.map Grid.ofRows
private theorem box5674_3_gram75_run24_eq : (box5674_3_gram75_run16.bind (run row5674Orientation.signs 1 0x4210)) = box5674_3_gram75_run24 := by decide +kernel

private theorem box5674_3_gram75_run : box5674_3_gram71_right.bind (run row5674Orientation.signs 25 0x42104297409772a5a295759074b895a2b430a29772a5a293b073b06250624391429140917290a3976097b79676939073b263) = box5674_3_gram75_run24 :=
  run_from_eq row5674Orientation.signs 8 17 0x42104297409772a5a295759074b895a2b430a29772a5a293b073b06250624391429140917290a3976097b79676939073b263 box5674_3_gram75_run0_eq (run_from_eq row5674Orientation.signs 8 9 0x42104297409772a5a295759074b895a2b430a29772a5a293b073b062506243914291 box5674_3_gram75_run8_eq (run_from_eq row5674Orientation.signs 8 1 0x42104297409772a5a295759074b895a2b430 box5674_3_gram75_run16_eq (box5674_3_gram75_run24_eq)))

def box5674_3_gram75 : Tree 12 := .close 25 0x42104297409772a5a295759074b895a2b430a29772a5a293b073b06250624391429140917290a3976097b79676939073b263
private theorem box5674_3_gram75_checked : box5674_3_gram75.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram71_right = true :=
  Tree.checkToFrom_close_eq box5674_3_gram75_run (by decide +kernel)

def box5674_3_gram71 : Tree 12 := .split 6 0x4290b396b932409191739063 7 9 (-87492275760244) box5674_3_gram72 box5674_3_gram75
private theorem box5674_3_gram71_checked : box5674_3_gram71.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram69_right = true :=
  Tree.checkToFrom_split_eq box5674_3_gram71_run box5674_3_gram71_left_eq box5674_3_gram71_right_eq box5674_3_gram72_checked box5674_3_gram75_checked

def box5674_3_gram69 : Tree 12 := .split 0 0x0 3 9 (-158920169016973) box5674_3_gram70 box5674_3_gram71
private theorem box5674_3_gram69_checked : box5674_3_gram69.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram57_right = true :=
  Tree.checkToFrom_split_eq box5674_3_gram69_run box5674_3_gram69_left_eq box5674_3_gram69_right_eq box5674_3_gram70_checked box5674_3_gram71_checked

def box5674_3_gram57 : Tree 12 := .split 0 0x0 1 9 (61054112588889) box5674_3_gram58 box5674_3_gram69
private theorem box5674_3_gram57_checked : box5674_3_gram57.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram56_left = true :=
  Tree.checkToFrom_split_eq box5674_3_gram57_run box5674_3_gram57_left_eq box5674_3_gram57_right_eq box5674_3_gram58_checked box5674_3_gram69_checked

private def box5674_3_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram56_right.bind (run row5674Orientation.signs 8 0x60979076769393767693937676939063a397937676939073))).map Grid.toRows)
private def box5674_3_gram76_run0 : Option (Grid 12) := box5674_3_gram76_run0Rows.map Grid.ofRows
private theorem box5674_3_gram76_run0_eq : (box5674_3_gram56_right.bind (run row5674Orientation.signs 8 0x60979076769393767693937676939063a397937676939073)) = box5674_3_gram76_run0 := by decide +kernel

private def box5674_3_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram76_run0.bind (run row5674Orientation.signs 4 0x6097907676939376))).map Grid.toRows)
private def box5674_3_gram76_run8 : Option (Grid 12) := box5674_3_gram76_run8Rows.map Grid.ofRows
private theorem box5674_3_gram76_run8_eq : (box5674_3_gram76_run0.bind (run row5674Orientation.signs 4 0x6097907676939376)) = box5674_3_gram76_run8 := by decide +kernel

private theorem box5674_3_gram76_run : box5674_3_gram56_right.bind (run row5674Orientation.signs 12 0x60979076769393767693937676939063a397937676939073) = box5674_3_gram76_run8 :=
  run_from_eq row5674Orientation.signs 8 4 0x60979076769393767693937676939063a397937676939073 box5674_3_gram76_run0_eq (box5674_3_gram76_run8_eq)

private def box5674_3_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram76_run8 0 0 1 9 (61054112588889) false).map Grid.toRows)
private def box5674_3_gram76_left : Option (Grid 12) := box5674_3_gram76_leftRows.map Grid.ofRows
private theorem box5674_3_gram76_left_eq : splitChild? row5674Orientation.signs box5674_3_gram76_run8 0 0 1 9 (61054112588889) false = box5674_3_gram76_left := by decide +kernel

private def box5674_3_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram76_run8 0 0 1 9 (61054112588889) true).map Grid.toRows)
private def box5674_3_gram76_right : Option (Grid 12) := box5674_3_gram76_rightRows.map Grid.ofRows
private theorem box5674_3_gram76_right_eq : splitChild? row5674Orientation.signs box5674_3_gram76_run8 0 0 1 9 (61054112588889) true = box5674_3_gram76_right := by decide +kernel

private def box5674_3_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram76_left.bind (run row5674Orientation.signs 8 0x72a5a29595a2a2919261759072902190a1769176907695a25062a691a2919261603165a7a6976197a173769197617190))).map Grid.toRows)
private def box5674_3_gram77_run0 : Option (Grid 12) := box5674_3_gram77_run0Rows.map Grid.ofRows
private theorem box5674_3_gram77_run0_eq : (box5674_3_gram76_left.bind (run row5674Orientation.signs 8 0x72a5a29595a2a2919261759072902190a1769176907695a25062a691a2919261603165a7a6976197a173769197617190)) = box5674_3_gram77_run0 := by decide +kernel

private def box5674_3_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram77_run0.bind (run row5674Orientation.signs 8 0x72a5a29595a2a2919261759072902190a1769176907695a25062a691a2919261))).map Grid.toRows)
private def box5674_3_gram77_run8 : Option (Grid 12) := box5674_3_gram77_run8Rows.map Grid.ofRows
private theorem box5674_3_gram77_run8_eq : (box5674_3_gram77_run0.bind (run row5674Orientation.signs 8 0x72a5a29595a2a2919261759072902190a1769176907695a25062a691a2919261)) = box5674_3_gram77_run8 := by decide +kernel

private def box5674_3_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram77_run8.bind (run row5674Orientation.signs 8 0x72a5a29595a2a2919261759072902190))).map Grid.toRows)
private def box5674_3_gram77_run16 : Option (Grid 12) := box5674_3_gram77_run16Rows.map Grid.ofRows
private theorem box5674_3_gram77_run16_eq : (box5674_3_gram77_run8.bind (run row5674Orientation.signs 8 0x72a5a29595a2a2919261759072902190)) = box5674_3_gram77_run16 := by decide +kernel

private theorem box5674_3_gram77_run : box5674_3_gram76_left.bind (run row5674Orientation.signs 24 0x72a5a29595a2a2919261759072902190a1769176907695a25062a691a2919261603165a7a6976197a173769197617190) = box5674_3_gram77_run16 :=
  run_from_eq row5674Orientation.signs 8 16 0x72a5a29595a2a2919261759072902190a1769176907695a25062a691a2919261603165a7a6976197a173769197617190 box5674_3_gram77_run0_eq (run_from_eq row5674Orientation.signs 8 8 0x72a5a29595a2a2919261759072902190a1769176907695a25062a691a2919261 box5674_3_gram77_run8_eq (box5674_3_gram77_run16_eq))

def box5674_3_gram77 : Tree 12 := .close 24 0x72a5a29595a2a2919261759072902190a1769176907695a25062a691a2919261603165a7a6976197a173769197617190
private theorem box5674_3_gram77_checked : box5674_3_gram77.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram76_left = true :=
  Tree.checkToFrom_close_eq box5674_3_gram77_run (by decide +kernel)

private def box5674_3_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram76_right.bind (run row5674Orientation.signs 1 0x4391))).map Grid.toRows)
private def box5674_3_gram78_run0 : Option (Grid 12) := box5674_3_gram78_run0Rows.map Grid.ofRows
private theorem box5674_3_gram78_run0_eq : (box5674_3_gram76_right.bind (run row5674Orientation.signs 1 0x4391)) = box5674_3_gram78_run0 := by decide +kernel

private theorem box5674_3_gram78_run : box5674_3_gram76_right.bind (run row5674Orientation.signs 1 0x4391) = box5674_3_gram78_run0 :=
  box5674_3_gram78_run0_eq

private def box5674_3_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram78_run0 0 0 3 9 (-158790097842972) false).map Grid.toRows)
private def box5674_3_gram78_left : Option (Grid 12) := box5674_3_gram78_leftRows.map Grid.ofRows
private theorem box5674_3_gram78_left_eq : splitChild? row5674Orientation.signs box5674_3_gram78_run0 0 0 3 9 (-158790097842972) false = box5674_3_gram78_left := by decide +kernel

private def box5674_3_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram78_run0 0 0 3 9 (-158790097842972) true).map Grid.toRows)
private def box5674_3_gram78_right : Option (Grid 12) := box5674_3_gram78_rightRows.map Grid.ofRows
private theorem box5674_3_gram78_right_eq : splitChild? row5674Orientation.signs box5674_3_gram78_run0 0 0 3 9 (-158790097842972) true = box5674_3_gram78_right := by decide +kernel

private def box5674_3_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram78_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_3_gram79_run0 : Option (Grid 12) := box5674_3_gram79_run0Rows.map Grid.ofRows
private theorem box5674_3_gram79_run0_eq : (box5674_3_gram78_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_3_gram79_run0 := by decide +kernel

private theorem box5674_3_gram79_run : box5674_3_gram78_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_3_gram79_run0 :=
  box5674_3_gram79_run0_eq

def box5674_3_gram79 : Tree 12 := .close 1 0x9031
private theorem box5674_3_gram79_checked : box5674_3_gram79.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram78_left = true :=
  Tree.checkToFrom_close_eq box5674_3_gram79_run (by decide +kernel)

private def box5674_3_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram78_right.bind (run row5674Orientation.signs 8 0x74b8b796b9327490b430b396b2769076b073b062b932409172906097b79690767693b293b932))).map Grid.toRows)
private def box5674_3_gram80_run0 : Option (Grid 12) := box5674_3_gram80_run0Rows.map Grid.ofRows
private theorem box5674_3_gram80_run0_eq : (box5674_3_gram78_right.bind (run row5674Orientation.signs 8 0x74b8b796b9327490b430b396b2769076b073b062b932409172906097b79690767693b293b932)) = box5674_3_gram80_run0 := by decide +kernel

private def box5674_3_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram80_run0.bind (run row5674Orientation.signs 8 0x74b8b796b9327490b430b396b2769076b073b062b932))).map Grid.toRows)
private def box5674_3_gram80_run8 : Option (Grid 12) := box5674_3_gram80_run8Rows.map Grid.ofRows
private theorem box5674_3_gram80_run8_eq : (box5674_3_gram80_run0.bind (run row5674Orientation.signs 8 0x74b8b796b9327490b430b396b2769076b073b062b932)) = box5674_3_gram80_run8 := by decide +kernel

private def box5674_3_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram80_run8.bind (run row5674Orientation.signs 3 0x74b8b796b932))).map Grid.toRows)
private def box5674_3_gram80_run16 : Option (Grid 12) := box5674_3_gram80_run16Rows.map Grid.ofRows
private theorem box5674_3_gram80_run16_eq : (box5674_3_gram80_run8.bind (run row5674Orientation.signs 3 0x74b8b796b932)) = box5674_3_gram80_run16 := by decide +kernel

private theorem box5674_3_gram80_run : box5674_3_gram78_right.bind (run row5674Orientation.signs 19 0x74b8b796b9327490b430b396b2769076b073b062b932409172906097b79690767693b293b932) = box5674_3_gram80_run16 :=
  run_from_eq row5674Orientation.signs 8 11 0x74b8b796b9327490b430b396b2769076b073b062b932409172906097b79690767693b293b932 box5674_3_gram80_run0_eq (run_from_eq row5674Orientation.signs 8 3 0x74b8b796b9327490b430b396b2769076b073b062b932 box5674_3_gram80_run8_eq (box5674_3_gram80_run16_eq))

def box5674_3_gram80 : Tree 12 := .close 19 0x74b8b796b9327490b430b396b2769076b073b062b932409172906097b79690767693b293b932
private theorem box5674_3_gram80_checked : box5674_3_gram80.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram78_right = true :=
  Tree.checkToFrom_close_eq box5674_3_gram80_run (by decide +kernel)

def box5674_3_gram78 : Tree 12 := .split 1 0x4391 3 9 (-158790097842972) box5674_3_gram79 box5674_3_gram80
private theorem box5674_3_gram78_checked : box5674_3_gram78.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram76_right = true :=
  Tree.checkToFrom_split_eq box5674_3_gram78_run box5674_3_gram78_left_eq box5674_3_gram78_right_eq box5674_3_gram79_checked box5674_3_gram80_checked

def box5674_3_gram76 : Tree 12 := .split 12 0x60979076769393767693937676939063a397937676939073 1 9 (61054112588889) box5674_3_gram77 box5674_3_gram78
private theorem box5674_3_gram76_checked : box5674_3_gram76.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram56_right = true :=
  Tree.checkToFrom_split_eq box5674_3_gram76_run box5674_3_gram76_left_eq box5674_3_gram76_right_eq box5674_3_gram77_checked box5674_3_gram78_checked

def box5674_3_gram56 : Tree 12 := .split 1 0x9073 7 9 (-63937605559043) box5674_3_gram57 box5674_3_gram76
private theorem box5674_3_gram56_checked : box5674_3_gram56.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram55_left = true :=
  Tree.checkToFrom_split_eq box5674_3_gram56_run box5674_3_gram56_left_eq box5674_3_gram56_right_eq box5674_3_gram57_checked box5674_3_gram76_checked

private def box5674_3_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram55_right.bind (run row5674Orientation.signs 8 0x3210b293603221305320321021303210506260322130321021303296))).map Grid.toRows)
private def box5674_3_gram81_run0 : Option (Grid 12) := box5674_3_gram81_run0Rows.map Grid.ofRows
private theorem box5674_3_gram81_run0_eq : (box5674_3_gram55_right.bind (run row5674Orientation.signs 8 0x3210b293603221305320321021303210506260322130321021303296)) = box5674_3_gram81_run0 := by decide +kernel

private def box5674_3_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram81_run0.bind (run row5674Orientation.signs 6 0x3210b2936032213053203210))).map Grid.toRows)
private def box5674_3_gram81_run8 : Option (Grid 12) := box5674_3_gram81_run8Rows.map Grid.ofRows
private theorem box5674_3_gram81_run8_eq : (box5674_3_gram81_run0.bind (run row5674Orientation.signs 6 0x3210b2936032213053203210)) = box5674_3_gram81_run8 := by decide +kernel

private theorem box5674_3_gram81_run : box5674_3_gram55_right.bind (run row5674Orientation.signs 14 0x3210b293603221305320321021303210506260322130321021303296) = box5674_3_gram81_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0x3210b293603221305320321021303210506260322130321021303296 box5674_3_gram81_run0_eq (box5674_3_gram81_run8_eq)

private def box5674_3_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram81_run8 0 0 7 9 (-63937605559043) false).map Grid.toRows)
private def box5674_3_gram81_left : Option (Grid 12) := box5674_3_gram81_leftRows.map Grid.ofRows
private theorem box5674_3_gram81_left_eq : splitChild? row5674Orientation.signs box5674_3_gram81_run8 0 0 7 9 (-63937605559043) false = box5674_3_gram81_left := by decide +kernel

private def box5674_3_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram81_run8 0 0 7 9 (-63937605559043) true).map Grid.toRows)
private def box5674_3_gram81_right : Option (Grid 12) := box5674_3_gram81_rightRows.map Grid.ofRows
private theorem box5674_3_gram81_right_eq : splitChild? row5674Orientation.signs box5674_3_gram81_run8 0 0 7 9 (-63937605559043) true = box5674_3_gram81_right := by decide +kernel

private theorem box5674_3_gram82_run : box5674_3_gram81_left.bind (run row5674Orientation.signs 0 0x0) = box5674_3_gram81_left :=
  run_from_zero row5674Orientation.signs 0 box5674_3_gram81_left

private def box5674_3_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram81_left 0 0 1 9 (70821586329027) false).map Grid.toRows)
private def box5674_3_gram82_left : Option (Grid 12) := box5674_3_gram82_leftRows.map Grid.ofRows
private theorem box5674_3_gram82_left_eq : splitChild? row5674Orientation.signs box5674_3_gram81_left 0 0 1 9 (70821586329027) false = box5674_3_gram82_left := by decide +kernel

private def box5674_3_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram81_left 0 0 1 9 (70821586329027) true).map Grid.toRows)
private def box5674_3_gram82_right : Option (Grid 12) := box5674_3_gram82_rightRows.map Grid.ofRows
private theorem box5674_3_gram82_right_eq : splitChild? row5674Orientation.signs box5674_3_gram81_left 0 0 1 9 (70821586329027) true = box5674_3_gram82_right := by decide +kernel

private def box5674_3_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram82_left.bind (run row5674Orientation.signs 8 0x71322130329772a5a295719295727590a29795b672a5a295a29372939063b9326032329190317590a39795b6b2939063b93291329321))).map Grid.toRows)
private def box5674_3_gram83_run0 : Option (Grid 12) := box5674_3_gram83_run0Rows.map Grid.ofRows
private theorem box5674_3_gram83_run0_eq : (box5674_3_gram82_left.bind (run row5674Orientation.signs 8 0x71322130329772a5a295719295727590a29795b672a5a295a29372939063b9326032329190317590a39795b6b2939063b93291329321)) = box5674_3_gram83_run0 := by decide +kernel

private def box5674_3_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram83_run0.bind (run row5674Orientation.signs 8 0x71322130329772a5a295719295727590a29795b672a5a295a29372939063b932603232919031))).map Grid.toRows)
private def box5674_3_gram83_run8 : Option (Grid 12) := box5674_3_gram83_run8Rows.map Grid.ofRows
private theorem box5674_3_gram83_run8_eq : (box5674_3_gram83_run0.bind (run row5674Orientation.signs 8 0x71322130329772a5a295719295727590a29795b672a5a295a29372939063b932603232919031)) = box5674_3_gram83_run8 := by decide +kernel

private def box5674_3_gram83_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram83_run8.bind (run row5674Orientation.signs 8 0x71322130329772a5a295719295727590a29795b672a5))).map Grid.toRows)
private def box5674_3_gram83_run16 : Option (Grid 12) := box5674_3_gram83_run16Rows.map Grid.ofRows
private theorem box5674_3_gram83_run16_eq : (box5674_3_gram83_run8.bind (run row5674Orientation.signs 8 0x71322130329772a5a295719295727590a29795b672a5)) = box5674_3_gram83_run16 := by decide +kernel

private def box5674_3_gram83_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram83_run16.bind (run row5674Orientation.signs 3 0x713221303297))).map Grid.toRows)
private def box5674_3_gram83_run24 : Option (Grid 12) := box5674_3_gram83_run24Rows.map Grid.ofRows
private theorem box5674_3_gram83_run24_eq : (box5674_3_gram83_run16.bind (run row5674Orientation.signs 3 0x713221303297)) = box5674_3_gram83_run24 := by decide +kernel

private theorem box5674_3_gram83_run : box5674_3_gram82_left.bind (run row5674Orientation.signs 27 0x71322130329772a5a295719295727590a29795b672a5a295a29372939063b9326032329190317590a39795b6b2939063b93291329321) = box5674_3_gram83_run24 :=
  run_from_eq row5674Orientation.signs 8 19 0x71322130329772a5a295719295727590a29795b672a5a295a29372939063b9326032329190317590a39795b6b2939063b93291329321 box5674_3_gram83_run0_eq (run_from_eq row5674Orientation.signs 8 11 0x71322130329772a5a295719295727590a29795b672a5a295a29372939063b932603232919031 box5674_3_gram83_run8_eq (run_from_eq row5674Orientation.signs 8 3 0x71322130329772a5a295719295727590a29795b672a5 box5674_3_gram83_run16_eq (box5674_3_gram83_run24_eq)))

def box5674_3_gram83 : Tree 12 := .close 27 0x71322130329772a5a295719295727590a29795b672a5a295a29372939063b9326032329190317590a39795b6b2939063b93291329321
private theorem box5674_3_gram83_checked : box5674_3_gram83.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram82_left = true :=
  Tree.checkToFrom_close_eq box5674_3_gram83_run (by decide +kernel)

private def box5674_3_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram82_right.bind (run row5674Orientation.signs 2 0xb2939321))).map Grid.toRows)
private def box5674_3_gram84_run0 : Option (Grid 12) := box5674_3_gram84_run0Rows.map Grid.ofRows
private theorem box5674_3_gram84_run0_eq : (box5674_3_gram82_right.bind (run row5674Orientation.signs 2 0xb2939321)) = box5674_3_gram84_run0 := by decide +kernel

private theorem box5674_3_gram84_run : box5674_3_gram82_right.bind (run row5674Orientation.signs 2 0xb2939321) = box5674_3_gram84_run0 :=
  box5674_3_gram84_run0_eq

private def box5674_3_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram84_run0 0 0 3 9 (-99684703882810) false).map Grid.toRows)
private def box5674_3_gram84_left : Option (Grid 12) := box5674_3_gram84_leftRows.map Grid.ofRows
private theorem box5674_3_gram84_left_eq : splitChild? row5674Orientation.signs box5674_3_gram84_run0 0 0 3 9 (-99684703882810) false = box5674_3_gram84_left := by decide +kernel

private def box5674_3_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram84_run0 0 0 3 9 (-99684703882810) true).map Grid.toRows)
private def box5674_3_gram84_right : Option (Grid 12) := box5674_3_gram84_rightRows.map Grid.ofRows
private theorem box5674_3_gram84_right_eq : splitChild? row5674Orientation.signs box5674_3_gram84_run0 0 0 3 9 (-99684703882810) true = box5674_3_gram84_right := by decide +kernel

private def box5674_3_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram84_left.bind (run row5674Orientation.signs 8 0x93729732321021b672a5b1947590b430a29795b6b39672a5a295a293b062b93240917590a39795b6b29372939063b9324391))).map Grid.toRows)
private def box5674_3_gram85_run0 : Option (Grid 12) := box5674_3_gram85_run0Rows.map Grid.ofRows
private theorem box5674_3_gram85_run0_eq : (box5674_3_gram84_left.bind (run row5674Orientation.signs 8 0x93729732321021b672a5b1947590b430a29795b6b39672a5a295a293b062b93240917590a39795b6b29372939063b9324391)) = box5674_3_gram85_run0 := by decide +kernel

private def box5674_3_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram85_run0.bind (run row5674Orientation.signs 8 0x93729732321021b672a5b1947590b430a29795b6b39672a5a295a293b062b9324091))).map Grid.toRows)
private def box5674_3_gram85_run8 : Option (Grid 12) := box5674_3_gram85_run8Rows.map Grid.ofRows
private theorem box5674_3_gram85_run8_eq : (box5674_3_gram85_run0.bind (run row5674Orientation.signs 8 0x93729732321021b672a5b1947590b430a29795b6b39672a5a295a293b062b9324091)) = box5674_3_gram85_run8 := by decide +kernel

private def box5674_3_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram85_run8.bind (run row5674Orientation.signs 8 0x93729732321021b672a5b1947590b430a297))).map Grid.toRows)
private def box5674_3_gram85_run16 : Option (Grid 12) := box5674_3_gram85_run16Rows.map Grid.ofRows
private theorem box5674_3_gram85_run16_eq : (box5674_3_gram85_run8.bind (run row5674Orientation.signs 8 0x93729732321021b672a5b1947590b430a297)) = box5674_3_gram85_run16 := by decide +kernel

private def box5674_3_gram85_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram85_run16.bind (run row5674Orientation.signs 1 0x9372))).map Grid.toRows)
private def box5674_3_gram85_run24 : Option (Grid 12) := box5674_3_gram85_run24Rows.map Grid.ofRows
private theorem box5674_3_gram85_run24_eq : (box5674_3_gram85_run16.bind (run row5674Orientation.signs 1 0x9372)) = box5674_3_gram85_run24 := by decide +kernel

private theorem box5674_3_gram85_run : box5674_3_gram84_left.bind (run row5674Orientation.signs 25 0x93729732321021b672a5b1947590b430a29795b6b39672a5a295a293b062b93240917590a39795b6b29372939063b9324391) = box5674_3_gram85_run24 :=
  run_from_eq row5674Orientation.signs 8 17 0x93729732321021b672a5b1947590b430a29795b6b39672a5a295a293b062b93240917590a39795b6b29372939063b9324391 box5674_3_gram85_run0_eq (run_from_eq row5674Orientation.signs 8 9 0x93729732321021b672a5b1947590b430a29795b6b39672a5a295a293b062b9324091 box5674_3_gram85_run8_eq (run_from_eq row5674Orientation.signs 8 1 0x93729732321021b672a5b1947590b430a297 box5674_3_gram85_run16_eq (box5674_3_gram85_run24_eq)))

def box5674_3_gram85 : Tree 12 := .close 25 0x93729732321021b672a5b1947590b430a29795b6b39672a5a295a293b062b93240917590a39795b6b29372939063b9324391
private theorem box5674_3_gram85_checked : box5674_3_gram85.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram84_left = true :=
  Tree.checkToFrom_close_eq box5674_3_gram85_run (by decide +kernel)

private def box5674_3_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram84_right.bind (run row5674Orientation.signs 8 0x72a5a2b3ba93759353b27590a39795b653963296b293729392639063b932))).map Grid.toRows)
private def box5674_3_gram86_run0 : Option (Grid 12) := box5674_3_gram86_run0Rows.map Grid.ofRows
private theorem box5674_3_gram86_run0_eq : (box5674_3_gram84_right.bind (run row5674Orientation.signs 8 0x72a5a2b3ba93759353b27590a39795b653963296b293729392639063b932)) = box5674_3_gram86_run0 := by decide +kernel

private def box5674_3_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram86_run0.bind (run row5674Orientation.signs 7 0x72a5a2b3ba93759353b27590a397))).map Grid.toRows)
private def box5674_3_gram86_run8 : Option (Grid 12) := box5674_3_gram86_run8Rows.map Grid.ofRows
private theorem box5674_3_gram86_run8_eq : (box5674_3_gram86_run0.bind (run row5674Orientation.signs 7 0x72a5a2b3ba93759353b27590a397)) = box5674_3_gram86_run8 := by decide +kernel

private theorem box5674_3_gram86_run : box5674_3_gram84_right.bind (run row5674Orientation.signs 15 0x72a5a2b3ba93759353b27590a39795b653963296b293729392639063b932) = box5674_3_gram86_run8 :=
  run_from_eq row5674Orientation.signs 8 7 0x72a5a2b3ba93759353b27590a39795b653963296b293729392639063b932 box5674_3_gram86_run0_eq (box5674_3_gram86_run8_eq)

def box5674_3_gram86 : Tree 12 := .close 15 0x72a5a2b3ba93759353b27590a39795b653963296b293729392639063b932
private theorem box5674_3_gram86_checked : box5674_3_gram86.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram84_right = true :=
  Tree.checkToFrom_close_eq box5674_3_gram86_run (by decide +kernel)

def box5674_3_gram84 : Tree 12 := .split 2 0xb2939321 3 9 (-99684703882810) box5674_3_gram85 box5674_3_gram86
private theorem box5674_3_gram84_checked : box5674_3_gram84.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram82_right = true :=
  Tree.checkToFrom_split_eq box5674_3_gram84_run box5674_3_gram84_left_eq box5674_3_gram84_right_eq box5674_3_gram85_checked box5674_3_gram86_checked

def box5674_3_gram82 : Tree 12 := .split 0 0x0 1 9 (70821586329027) box5674_3_gram83 box5674_3_gram84
private theorem box5674_3_gram82_checked : box5674_3_gram82.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram81_left = true :=
  Tree.checkToFrom_split_eq box5674_3_gram82_run box5674_3_gram82_left_eq box5674_3_gram82_right_eq box5674_3_gram83_checked box5674_3_gram84_checked

private theorem box5674_3_gram87_run : box5674_3_gram81_right.bind (run row5674Orientation.signs 0 0x0) = box5674_3_gram81_right :=
  run_from_zero row5674Orientation.signs 0 box5674_3_gram81_right

private def box5674_3_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram81_right 0 0 1 9 (70821586329027) false).map Grid.toRows)
private def box5674_3_gram87_left : Option (Grid 12) := box5674_3_gram87_leftRows.map Grid.ofRows
private theorem box5674_3_gram87_left_eq : splitChild? row5674Orientation.signs box5674_3_gram81_right 0 0 1 9 (70821586329027) false = box5674_3_gram87_left := by decide +kernel

private def box5674_3_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram81_right 0 0 1 9 (70821586329027) true).map Grid.toRows)
private def box5674_3_gram87_right : Option (Grid 12) := box5674_3_gram87_rightRows.map Grid.ofRows
private theorem box5674_3_gram87_right_eq : splitChild? row5674Orientation.signs box5674_3_gram81_right 0 0 1 9 (70821586329027) true = box5674_3_gram87_right := by decide +kernel

private def box5674_3_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram87_left.bind (run row5674Orientation.signs 8 0x74919741749074b8b796b49691736492b93242914091976142907196b29391737691409197619031719676939073906391329321))).map Grid.toRows)
private def box5674_3_gram88_run0 : Option (Grid 12) := box5674_3_gram88_run0Rows.map Grid.ofRows
private theorem box5674_3_gram88_run0_eq : (box5674_3_gram87_left.bind (run row5674Orientation.signs 8 0x74919741749074b8b796b49691736492b93242914091976142907196b29391737691409197619031719676939073906391329321)) = box5674_3_gram88_run0 := by decide +kernel

private def box5674_3_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram88_run0.bind (run row5674Orientation.signs 8 0x74919741749074b8b796b49691736492b93242914091976142907196b293917376914091))).map Grid.toRows)
private def box5674_3_gram88_run8 : Option (Grid 12) := box5674_3_gram88_run8Rows.map Grid.ofRows
private theorem box5674_3_gram88_run8_eq : (box5674_3_gram88_run0.bind (run row5674Orientation.signs 8 0x74919741749074b8b796b49691736492b93242914091976142907196b293917376914091)) = box5674_3_gram88_run8 := by decide +kernel

private def box5674_3_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram88_run8.bind (run row5674Orientation.signs 8 0x74919741749074b8b796b49691736492b9324291))).map Grid.toRows)
private def box5674_3_gram88_run16 : Option (Grid 12) := box5674_3_gram88_run16Rows.map Grid.ofRows
private theorem box5674_3_gram88_run16_eq : (box5674_3_gram88_run8.bind (run row5674Orientation.signs 8 0x74919741749074b8b796b49691736492b9324291)) = box5674_3_gram88_run16 := by decide +kernel

private def box5674_3_gram88_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram88_run16.bind (run row5674Orientation.signs 2 0x74919741))).map Grid.toRows)
private def box5674_3_gram88_run24 : Option (Grid 12) := box5674_3_gram88_run24Rows.map Grid.ofRows
private theorem box5674_3_gram88_run24_eq : (box5674_3_gram88_run16.bind (run row5674Orientation.signs 2 0x74919741)) = box5674_3_gram88_run24 := by decide +kernel

private theorem box5674_3_gram88_run : box5674_3_gram87_left.bind (run row5674Orientation.signs 26 0x74919741749074b8b796b49691736492b93242914091976142907196b29391737691409197619031719676939073906391329321) = box5674_3_gram88_run24 :=
  run_from_eq row5674Orientation.signs 8 18 0x74919741749074b8b796b49691736492b93242914091976142907196b29391737691409197619031719676939073906391329321 box5674_3_gram88_run0_eq (run_from_eq row5674Orientation.signs 8 10 0x74919741749074b8b796b49691736492b93242914091976142907196b293917376914091 box5674_3_gram88_run8_eq (run_from_eq row5674Orientation.signs 8 2 0x74919741749074b8b796b49691736492b9324291 box5674_3_gram88_run16_eq (box5674_3_gram88_run24_eq)))

def box5674_3_gram88 : Tree 12 := .close 26 0x74919741749074b8b796b49691736492b93242914091976142907196b29391737691409197619031719676939073906391329321
private theorem box5674_3_gram88_checked : box5674_3_gram88.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram87_left = true :=
  Tree.checkToFrom_close_eq box5674_3_gram88_run (by decide +kernel)

private def box5674_3_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram87_right.bind (run row5674Orientation.signs 1 0x9321))).map Grid.toRows)
private def box5674_3_gram89_run0 : Option (Grid 12) := box5674_3_gram89_run0Rows.map Grid.ofRows
private theorem box5674_3_gram89_run0_eq : (box5674_3_gram87_right.bind (run row5674Orientation.signs 1 0x9321)) = box5674_3_gram89_run0 := by decide +kernel

private theorem box5674_3_gram89_run : box5674_3_gram87_right.bind (run row5674Orientation.signs 1 0x9321) = box5674_3_gram89_run0 :=
  box5674_3_gram89_run0_eq

private def box5674_3_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram89_run0 0 0 3 9 (-99684703882810) false).map Grid.toRows)
private def box5674_3_gram89_left : Option (Grid 12) := box5674_3_gram89_leftRows.map Grid.ofRows
private theorem box5674_3_gram89_left_eq : splitChild? row5674Orientation.signs box5674_3_gram89_run0 0 0 3 9 (-99684703882810) false = box5674_3_gram89_left := by decide +kernel

private def box5674_3_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram89_run0 0 0 3 9 (-99684703882810) true).map Grid.toRows)
private def box5674_3_gram89_right : Option (Grid 12) := box5674_3_gram89_rightRows.map Grid.ofRows
private theorem box5674_3_gram89_right_eq : splitChild? row5674Orientation.signs box5674_3_gram89_run0 0 0 3 9 (-99684703882810) true = box5674_3_gram89_right := by decide +kernel

private def box5674_3_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram89_left.bind (run row5674Orientation.signs 8 0x907474b8b49664924291749042904091b796769390739063b932))).map Grid.toRows)
private def box5674_3_gram90_run0 : Option (Grid 12) := box5674_3_gram90_run0Rows.map Grid.ofRows
private theorem box5674_3_gram90_run0_eq : (box5674_3_gram89_left.bind (run row5674Orientation.signs 8 0x907474b8b49664924291749042904091b796769390739063b932)) = box5674_3_gram90_run0 := by decide +kernel

private def box5674_3_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram90_run0.bind (run row5674Orientation.signs 5 0x907474b8b49664924291))).map Grid.toRows)
private def box5674_3_gram90_run8 : Option (Grid 12) := box5674_3_gram90_run8Rows.map Grid.ofRows
private theorem box5674_3_gram90_run8_eq : (box5674_3_gram90_run0.bind (run row5674Orientation.signs 5 0x907474b8b49664924291)) = box5674_3_gram90_run8 := by decide +kernel

private theorem box5674_3_gram90_run : box5674_3_gram89_left.bind (run row5674Orientation.signs 13 0x907474b8b49664924291749042904091b796769390739063b932) = box5674_3_gram90_run8 :=
  run_from_eq row5674Orientation.signs 8 5 0x907474b8b49664924291749042904091b796769390739063b932 box5674_3_gram90_run0_eq (box5674_3_gram90_run8_eq)

def box5674_3_gram90 : Tree 12 := .close 13 0x907474b8b49664924291749042904091b796769390739063b932
private theorem box5674_3_gram90_checked : box5674_3_gram90.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram89_left = true :=
  Tree.checkToFrom_close_eq box5674_3_gram90_run (by decide +kernel)

private def box5674_3_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram89_right.bind (run row5674Orientation.signs 8 0xb194b162b93291326132b430b062603243914091932121303296b29392639063b932))).map Grid.toRows)
private def box5674_3_gram91_run0 : Option (Grid 12) := box5674_3_gram91_run0Rows.map Grid.ofRows
private theorem box5674_3_gram91_run0_eq : (box5674_3_gram89_right.bind (run row5674Orientation.signs 8 0xb194b162b93291326132b430b062603243914091932121303296b29392639063b932)) = box5674_3_gram91_run0 := by decide +kernel

private def box5674_3_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram91_run0.bind (run row5674Orientation.signs 8 0xb194b162b93291326132b430b06260324391))).map Grid.toRows)
private def box5674_3_gram91_run8 : Option (Grid 12) := box5674_3_gram91_run8Rows.map Grid.ofRows
private theorem box5674_3_gram91_run8_eq : (box5674_3_gram91_run0.bind (run row5674Orientation.signs 8 0xb194b162b93291326132b430b06260324391)) = box5674_3_gram91_run8 := by decide +kernel

private def box5674_3_gram91_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram91_run8.bind (run row5674Orientation.signs 1 0xb194))).map Grid.toRows)
private def box5674_3_gram91_run16 : Option (Grid 12) := box5674_3_gram91_run16Rows.map Grid.ofRows
private theorem box5674_3_gram91_run16_eq : (box5674_3_gram91_run8.bind (run row5674Orientation.signs 1 0xb194)) = box5674_3_gram91_run16 := by decide +kernel

private theorem box5674_3_gram91_run : box5674_3_gram89_right.bind (run row5674Orientation.signs 17 0xb194b162b93291326132b430b062603243914091932121303296b29392639063b932) = box5674_3_gram91_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0xb194b162b93291326132b430b062603243914091932121303296b29392639063b932 box5674_3_gram91_run0_eq (run_from_eq row5674Orientation.signs 8 1 0xb194b162b93291326132b430b06260324391 box5674_3_gram91_run8_eq (box5674_3_gram91_run16_eq))

def box5674_3_gram91 : Tree 12 := .close 17 0xb194b162b93291326132b430b062603243914091932121303296b29392639063b932
private theorem box5674_3_gram91_checked : box5674_3_gram91.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram89_right = true :=
  Tree.checkToFrom_close_eq box5674_3_gram91_run (by decide +kernel)

def box5674_3_gram89 : Tree 12 := .split 1 0x9321 3 9 (-99684703882810) box5674_3_gram90 box5674_3_gram91
private theorem box5674_3_gram89_checked : box5674_3_gram89.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram87_right = true :=
  Tree.checkToFrom_split_eq box5674_3_gram89_run box5674_3_gram89_left_eq box5674_3_gram89_right_eq box5674_3_gram90_checked box5674_3_gram91_checked

def box5674_3_gram87 : Tree 12 := .split 0 0x0 1 9 (70821586329027) box5674_3_gram88 box5674_3_gram89
private theorem box5674_3_gram87_checked : box5674_3_gram87.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram81_right = true :=
  Tree.checkToFrom_split_eq box5674_3_gram87_run box5674_3_gram87_left_eq box5674_3_gram87_right_eq box5674_3_gram88_checked box5674_3_gram89_checked

def box5674_3_gram81 : Tree 12 := .split 14 0x3210b293603221305320321021303210506260322130321021303296 7 9 (-63937605559043) box5674_3_gram82 box5674_3_gram87
private theorem box5674_3_gram81_checked : box5674_3_gram81.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram55_right = true :=
  Tree.checkToFrom_split_eq box5674_3_gram81_run box5674_3_gram81_left_eq box5674_3_gram81_right_eq box5674_3_gram82_checked box5674_3_gram87_checked

def box5674_3_gram55 : Tree 12 := .split 0 0x0 3 9 (-129712868400371) box5674_3_gram56 box5674_3_gram81
private theorem box5674_3_gram55_checked : box5674_3_gram55.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram54_left = true :=
  Tree.checkToFrom_split_eq box5674_3_gram55_run box5674_3_gram55_left_eq box5674_3_gram55_right_eq box5674_3_gram56_checked box5674_3_gram81_checked

private theorem box5674_3_gram92_run : box5674_3_gram54_right.bind (run row5674Orientation.signs 0 0x0) = box5674_3_gram54_right :=
  run_from_zero row5674Orientation.signs 0 box5674_3_gram54_right

private def box5674_3_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram54_right 0 0 3 9 (-101074513436798) false).map Grid.toRows)
private def box5674_3_gram92_left : Option (Grid 12) := box5674_3_gram92_leftRows.map Grid.ofRows
private theorem box5674_3_gram92_left_eq : splitChild? row5674Orientation.signs box5674_3_gram54_right 0 0 3 9 (-101074513436798) false = box5674_3_gram92_left := by decide +kernel

private def box5674_3_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_3_gram54_right 0 0 3 9 (-101074513436798) true).map Grid.toRows)
private def box5674_3_gram92_right : Option (Grid 12) := box5674_3_gram92_rightRows.map Grid.ofRows
private theorem box5674_3_gram92_right_eq : splitChild? row5674Orientation.signs box5674_3_gram54_right 0 0 3 9 (-101074513436798) true = box5674_3_gram92_right := by decide +kernel

private def box5674_3_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram92_left.bind (run row5674Orientation.signs 8 0x21b6b194b941b92121303210b4963296b19491736492b162b932b29142919321213032103296b19471939173b932b2919321213032103296b1949173b162b932932121303210b4963296b2939173649242919321213032103296917393212130321032969321213032103296917393214290213032103296b93240919031932121303296917393219173))).map Grid.toRows)
private def box5674_3_gram93_run0 : Option (Grid 12) := box5674_3_gram93_run0Rows.map Grid.ofRows
private theorem box5674_3_gram93_run0_eq : (box5674_3_gram92_left.bind (run row5674Orientation.signs 8 0x21b6b194b941b92121303210b4963296b19491736492b162b932b29142919321213032103296b19471939173b932b2919321213032103296b1949173b162b932932121303210b4963296b2939173649242919321213032103296917393212130321032969321213032103296917393214290213032103296b93240919031932121303296917393219173)) = box5674_3_gram93_run0 := by decide +kernel

private def box5674_3_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram93_run0.bind (run row5674Orientation.signs 8 0x21b6b194b941b92121303210b4963296b19491736492b162b932b29142919321213032103296b19471939173b932b2919321213032103296b1949173b162b932932121303210b4963296b2939173649242919321213032103296917393212130321032969321213032103296917393214290213032103296b932))).map Grid.toRows)
private def box5674_3_gram93_run8 : Option (Grid 12) := box5674_3_gram93_run8Rows.map Grid.ofRows
private theorem box5674_3_gram93_run8_eq : (box5674_3_gram93_run0.bind (run row5674Orientation.signs 8 0x21b6b194b941b92121303210b4963296b19491736492b162b932b29142919321213032103296b19471939173b932b2919321213032103296b1949173b162b932932121303210b4963296b2939173649242919321213032103296917393212130321032969321213032103296917393214290213032103296b932)) = box5674_3_gram93_run8 := by decide +kernel

private def box5674_3_gram93_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram93_run8.bind (run row5674Orientation.signs 8 0x21b6b194b941b92121303210b4963296b19491736492b162b932b29142919321213032103296b19471939173b932b2919321213032103296b1949173b162b932932121303210b4963296b293917364924291932121303210329691739321213032103296932121303210))).map Grid.toRows)
private def box5674_3_gram93_run16 : Option (Grid 12) := box5674_3_gram93_run16Rows.map Grid.ofRows
private theorem box5674_3_gram93_run16_eq : (box5674_3_gram93_run8.bind (run row5674Orientation.signs 8 0x21b6b194b941b92121303210b4963296b19491736492b162b932b29142919321213032103296b19471939173b932b2919321213032103296b1949173b162b932932121303210b4963296b293917364924291932121303210329691739321213032103296932121303210)) = box5674_3_gram93_run16 := by decide +kernel

private def box5674_3_gram93_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram93_run16.bind (run row5674Orientation.signs 8 0x21b6b194b941b92121303210b4963296b19491736492b162b932b29142919321213032103296b19471939173b932b2919321213032103296b1949173b162b932932121303210b4963296b2939173649242919321213032103296))).map Grid.toRows)
private def box5674_3_gram93_run24 : Option (Grid 12) := box5674_3_gram93_run24Rows.map Grid.ofRows
private theorem box5674_3_gram93_run24_eq : (box5674_3_gram93_run16.bind (run row5674Orientation.signs 8 0x21b6b194b941b92121303210b4963296b19491736492b162b932b29142919321213032103296b19471939173b932b2919321213032103296b1949173b162b932932121303210b4963296b2939173649242919321213032103296)) = box5674_3_gram93_run24 := by decide +kernel

private def box5674_3_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram93_run24.bind (run row5674Orientation.signs 8 0x21b6b194b941b92121303210b4963296b19491736492b162b932b29142919321213032103296b19471939173b932b2919321213032103296b1949173b162b932932121303210b4963296))).map Grid.toRows)
private def box5674_3_gram93_run32 : Option (Grid 12) := box5674_3_gram93_run32Rows.map Grid.ofRows
private theorem box5674_3_gram93_run32_eq : (box5674_3_gram93_run24.bind (run row5674Orientation.signs 8 0x21b6b194b941b92121303210b4963296b19491736492b162b932b29142919321213032103296b19471939173b932b2919321213032103296b1949173b162b932932121303210b4963296)) = box5674_3_gram93_run32 := by decide +kernel

private def box5674_3_gram93_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram93_run32.bind (run row5674Orientation.signs 8 0x21b6b194b941b92121303210b4963296b19491736492b162b932b29142919321213032103296b19471939173b932b2919321213032103296b194))).map Grid.toRows)
private def box5674_3_gram93_run40 : Option (Grid 12) := box5674_3_gram93_run40Rows.map Grid.ofRows
private theorem box5674_3_gram93_run40_eq : (box5674_3_gram93_run32.bind (run row5674Orientation.signs 8 0x21b6b194b941b92121303210b4963296b19491736492b162b932b29142919321213032103296b19471939173b932b2919321213032103296b194)) = box5674_3_gram93_run40 := by decide +kernel

private def box5674_3_gram93_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram93_run40.bind (run row5674Orientation.signs 8 0x21b6b194b941b92121303210b4963296b19491736492b162b932b29142919321213032103296b1947193))).map Grid.toRows)
private def box5674_3_gram93_run48 : Option (Grid 12) := box5674_3_gram93_run48Rows.map Grid.ofRows
private theorem box5674_3_gram93_run48_eq : (box5674_3_gram93_run40.bind (run row5674Orientation.signs 8 0x21b6b194b941b92121303210b4963296b19491736492b162b932b29142919321213032103296b1947193)) = box5674_3_gram93_run48 := by decide +kernel

private def box5674_3_gram93_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram93_run48.bind (run row5674Orientation.signs 8 0x21b6b194b941b92121303210b4963296b19491736492b162b932))).map Grid.toRows)
private def box5674_3_gram93_run56 : Option (Grid 12) := box5674_3_gram93_run56Rows.map Grid.ofRows
private theorem box5674_3_gram93_run56_eq : (box5674_3_gram93_run48.bind (run row5674Orientation.signs 8 0x21b6b194b941b92121303210b4963296b19491736492b162b932)) = box5674_3_gram93_run56 := by decide +kernel

private def box5674_3_gram93_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram93_run56.bind (run row5674Orientation.signs 5 0x21b6b194b941b9212130))).map Grid.toRows)
private def box5674_3_gram93_run64 : Option (Grid 12) := box5674_3_gram93_run64Rows.map Grid.ofRows
private theorem box5674_3_gram93_run64_eq : (box5674_3_gram93_run56.bind (run row5674Orientation.signs 5 0x21b6b194b941b9212130)) = box5674_3_gram93_run64 := by decide +kernel

private theorem box5674_3_gram93_run : box5674_3_gram92_left.bind (run row5674Orientation.signs 69 0x21b6b194b941b92121303210b4963296b19491736492b162b932b29142919321213032103296b19471939173b932b2919321213032103296b1949173b162b932932121303210b4963296b2939173649242919321213032103296917393212130321032969321213032103296917393214290213032103296b93240919031932121303296917393219173) = box5674_3_gram93_run64 :=
  run_from_eq row5674Orientation.signs 8 61 0x21b6b194b941b92121303210b4963296b19491736492b162b932b29142919321213032103296b19471939173b932b2919321213032103296b1949173b162b932932121303210b4963296b2939173649242919321213032103296917393212130321032969321213032103296917393214290213032103296b93240919031932121303296917393219173 box5674_3_gram93_run0_eq (run_from_eq row5674Orientation.signs 8 53 0x21b6b194b941b92121303210b4963296b19491736492b162b932b29142919321213032103296b19471939173b932b2919321213032103296b1949173b162b932932121303210b4963296b2939173649242919321213032103296917393212130321032969321213032103296917393214290213032103296b932 box5674_3_gram93_run8_eq (run_from_eq row5674Orientation.signs 8 45 0x21b6b194b941b92121303210b4963296b19491736492b162b932b29142919321213032103296b19471939173b932b2919321213032103296b1949173b162b932932121303210b4963296b293917364924291932121303210329691739321213032103296932121303210 box5674_3_gram93_run16_eq (run_from_eq row5674Orientation.signs 8 37 0x21b6b194b941b92121303210b4963296b19491736492b162b932b29142919321213032103296b19471939173b932b2919321213032103296b1949173b162b932932121303210b4963296b2939173649242919321213032103296 box5674_3_gram93_run24_eq (run_from_eq row5674Orientation.signs 8 29 0x21b6b194b941b92121303210b4963296b19491736492b162b932b29142919321213032103296b19471939173b932b2919321213032103296b1949173b162b932932121303210b4963296 box5674_3_gram93_run32_eq (run_from_eq row5674Orientation.signs 8 21 0x21b6b194b941b92121303210b4963296b19491736492b162b932b29142919321213032103296b19471939173b932b2919321213032103296b194 box5674_3_gram93_run40_eq (run_from_eq row5674Orientation.signs 8 13 0x21b6b194b941b92121303210b4963296b19491736492b162b932b29142919321213032103296b1947193 box5674_3_gram93_run48_eq (run_from_eq row5674Orientation.signs 8 5 0x21b6b194b941b92121303210b4963296b19491736492b162b932 box5674_3_gram93_run56_eq (box5674_3_gram93_run64_eq))))))))

def box5674_3_gram93 : Tree 12 := .close 69 0x21b6b194b941b92121303210b4963296b19491736492b162b932b29142919321213032103296b19471939173b932b2919321213032103296b1949173b162b932932121303210b4963296b2939173649242919321213032103296917393212130321032969321213032103296917393214290213032103296b93240919031932121303296917393219173
private theorem box5674_3_gram93_checked : box5674_3_gram93.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram92_left = true :=
  Tree.checkToFrom_close_eq box5674_3_gram93_run (by decide +kernel)

private def box5674_3_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram92_right.bind (run row5674Orientation.signs 8 0x94b0b940b430431040b9b496b396906364929362b062b93260324291409142103210b29692639063936291626132903260324091926121303210916290329261902121303296b293b932))).map Grid.toRows)
private def box5674_3_gram94_run0 : Option (Grid 12) := box5674_3_gram94_run0Rows.map Grid.ofRows
private theorem box5674_3_gram94_run0_eq : (box5674_3_gram92_right.bind (run row5674Orientation.signs 8 0x94b0b940b430431040b9b496b396906364929362b062b93260324291409142103210b29692639063936291626132903260324091926121303210916290329261902121303296b293b932)) = box5674_3_gram94_run0 := by decide +kernel

private def box5674_3_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram94_run0.bind (run row5674Orientation.signs 8 0x94b0b940b430431040b9b496b396906364929362b062b93260324291409142103210b29692639063936291626132903260324091926121303210))).map Grid.toRows)
private def box5674_3_gram94_run8 : Option (Grid 12) := box5674_3_gram94_run8Rows.map Grid.ofRows
private theorem box5674_3_gram94_run8_eq : (box5674_3_gram94_run0.bind (run row5674Orientation.signs 8 0x94b0b940b430431040b9b496b396906364929362b062b93260324291409142103210b29692639063936291626132903260324091926121303210)) = box5674_3_gram94_run8 := by decide +kernel

private def box5674_3_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram94_run8.bind (run row5674Orientation.signs 8 0x94b0b940b430431040b9b496b396906364929362b062b93260324291409142103210b296926390639362))).map Grid.toRows)
private def box5674_3_gram94_run16 : Option (Grid 12) := box5674_3_gram94_run16Rows.map Grid.ofRows
private theorem box5674_3_gram94_run16_eq : (box5674_3_gram94_run8.bind (run row5674Orientation.signs 8 0x94b0b940b430431040b9b496b396906364929362b062b93260324291409142103210b296926390639362)) = box5674_3_gram94_run16 := by decide +kernel

private def box5674_3_gram94_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram94_run16.bind (run row5674Orientation.signs 8 0x94b0b940b430431040b9b496b396906364929362b062b9326032))).map Grid.toRows)
private def box5674_3_gram94_run24 : Option (Grid 12) := box5674_3_gram94_run24Rows.map Grid.ofRows
private theorem box5674_3_gram94_run24_eq : (box5674_3_gram94_run16.bind (run row5674Orientation.signs 8 0x94b0b940b430431040b9b496b396906364929362b062b9326032)) = box5674_3_gram94_run24 := by decide +kernel

private def box5674_3_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_3_gram94_run24.bind (run row5674Orientation.signs 5 0x94b0b940b430431040b9))).map Grid.toRows)
private def box5674_3_gram94_run32 : Option (Grid 12) := box5674_3_gram94_run32Rows.map Grid.ofRows
private theorem box5674_3_gram94_run32_eq : (box5674_3_gram94_run24.bind (run row5674Orientation.signs 5 0x94b0b940b430431040b9)) = box5674_3_gram94_run32 := by decide +kernel

private theorem box5674_3_gram94_run : box5674_3_gram92_right.bind (run row5674Orientation.signs 37 0x94b0b940b430431040b9b496b396906364929362b062b93260324291409142103210b29692639063936291626132903260324091926121303210916290329261902121303296b293b932) = box5674_3_gram94_run32 :=
  run_from_eq row5674Orientation.signs 8 29 0x94b0b940b430431040b9b496b396906364929362b062b93260324291409142103210b29692639063936291626132903260324091926121303210916290329261902121303296b293b932 box5674_3_gram94_run0_eq (run_from_eq row5674Orientation.signs 8 21 0x94b0b940b430431040b9b496b396906364929362b062b93260324291409142103210b29692639063936291626132903260324091926121303210 box5674_3_gram94_run8_eq (run_from_eq row5674Orientation.signs 8 13 0x94b0b940b430431040b9b496b396906364929362b062b93260324291409142103210b296926390639362 box5674_3_gram94_run16_eq (run_from_eq row5674Orientation.signs 8 5 0x94b0b940b430431040b9b496b396906364929362b062b9326032 box5674_3_gram94_run24_eq (box5674_3_gram94_run32_eq))))

def box5674_3_gram94 : Tree 12 := .close 37 0x94b0b940b430431040b9b496b396906364929362b062b93260324291409142103210b29692639063936291626132903260324091926121303210916290329261902121303296b293b932
private theorem box5674_3_gram94_checked : box5674_3_gram94.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram92_right = true :=
  Tree.checkToFrom_close_eq box5674_3_gram94_run (by decide +kernel)

def box5674_3_gram92 : Tree 12 := .split 0 0x0 3 9 (-101074513436798) box5674_3_gram93 box5674_3_gram94
private theorem box5674_3_gram92_checked : box5674_3_gram92.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram54_right = true :=
  Tree.checkToFrom_split_eq box5674_3_gram92_run box5674_3_gram92_left_eq box5674_3_gram92_right_eq box5674_3_gram93_checked box5674_3_gram94_checked

def box5674_3_gram54 : Tree 12 := .split 7 0x3210b26360323261723021303210 1 9 (105279960021136) box5674_3_gram55 box5674_3_gram92
theorem box5674_3_gram54_checked : box5674_3_gram54.checkToFrom row5674Orientation.signs (fun _ => false) box5674_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box5674_3_gram54_run box5674_3_gram54_left_eq box5674_3_gram54_right_eq box5674_3_gram55_checked box5674_3_gram92_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
