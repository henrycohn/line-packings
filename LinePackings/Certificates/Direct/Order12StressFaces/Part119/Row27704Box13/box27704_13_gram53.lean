module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27704Box13.Bounds

/-! # Gram checks for row 27704 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27704_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram1_right.bind (run row27704Orientation.signs 11 0x52313210213032102130321021303210213032102130))).map Grid.toRows)
private def box27704_13_gram53_run0 : Option (Grid 12) := box27704_13_gram53_run0Rows.map Grid.ofRows
private theorem box27704_13_gram53_run0_eq : (box27704_13_gram1_right.bind (run row27704Orientation.signs 11 0x52313210213032102130321021303210213032102130)) = box27704_13_gram53_run0 := by decide +kernel

private theorem box27704_13_gram53_run : box27704_13_gram1_right.bind (run row27704Orientation.signs 11 0x52313210213032102130321021303210213032102130) = box27704_13_gram53_run0 :=
  box27704_13_gram53_run0_eq

private def box27704_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram53_run0 0 0 0 8 (76002818065444) false).map Grid.toRows)
private def box27704_13_gram53_left : Option (Grid 12) := box27704_13_gram53_leftRows.map Grid.ofRows
private theorem box27704_13_gram53_left_eq : splitChild? row27704Orientation.signs box27704_13_gram53_run0 0 0 0 8 (76002818065444) false = box27704_13_gram53_left := by decide +kernel

private def box27704_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram53_run0 0 0 0 8 (76002818065444) true).map Grid.toRows)
private def box27704_13_gram53_right : Option (Grid 12) := box27704_13_gram53_rightRows.map Grid.ofRows
private theorem box27704_13_gram53_right_eq : splitChild? row27704Orientation.signs box27704_13_gram53_run0 0 0 0 8 (76002818065444) true = box27704_13_gram53_right := by decide +kernel

private theorem box27704_13_gram54_run : box27704_13_gram53_left.bind (run row27704Orientation.signs 0 0x0) = box27704_13_gram53_left :=
  run_from_zero row27704Orientation.signs 0 box27704_13_gram53_left

private def box27704_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram53_left 0 0 0 8 (53843290103756) false).map Grid.toRows)
private def box27704_13_gram54_left : Option (Grid 12) := box27704_13_gram54_leftRows.map Grid.ofRows
private theorem box27704_13_gram54_left_eq : splitChild? row27704Orientation.signs box27704_13_gram53_left 0 0 0 8 (53843290103756) false = box27704_13_gram54_left := by decide +kernel

private def box27704_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram53_left 0 0 0 8 (53843290103756) true).map Grid.toRows)
private def box27704_13_gram54_right : Option (Grid 12) := box27704_13_gram54_rightRows.map Grid.ofRows
private theorem box27704_13_gram54_right_eq : splitChild? row27704Orientation.signs box27704_13_gram53_left 0 0 0 8 (53843290103756) true = box27704_13_gram54_right := by decide +kernel

private theorem box27704_13_gram55_run : box27704_13_gram54_left.bind (run row27704Orientation.signs 0 0x0) = box27704_13_gram54_left :=
  run_from_zero row27704Orientation.signs 0 box27704_13_gram54_left

private def box27704_13_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram54_left 0 0 0 8 (42763526122912) false).map Grid.toRows)
private def box27704_13_gram55_left : Option (Grid 12) := box27704_13_gram55_leftRows.map Grid.ofRows
private theorem box27704_13_gram55_left_eq : splitChild? row27704Orientation.signs box27704_13_gram54_left 0 0 0 8 (42763526122912) false = box27704_13_gram55_left := by decide +kernel

private def box27704_13_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram54_left 0 0 0 8 (42763526122912) true).map Grid.toRows)
private def box27704_13_gram55_right : Option (Grid 12) := box27704_13_gram55_rightRows.map Grid.ofRows
private theorem box27704_13_gram55_right_eq : splitChild? row27704Orientation.signs box27704_13_gram54_left 0 0 0 8 (42763526122912) true = box27704_13_gram55_right := by decide +kernel

private def box27704_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram55_left.bind (run row27704Orientation.signs 6 0x84909083a081408184908130))).map Grid.toRows)
private def box27704_13_gram56_run0 : Option (Grid 12) := box27704_13_gram56_run0Rows.map Grid.ofRows
private theorem box27704_13_gram56_run0_eq : (box27704_13_gram55_left.bind (run row27704Orientation.signs 6 0x84909083a081408184908130)) = box27704_13_gram56_run0 := by decide +kernel

private theorem box27704_13_gram56_run : box27704_13_gram55_left.bind (run row27704Orientation.signs 6 0x84909083a081408184908130) = box27704_13_gram56_run0 :=
  box27704_13_gram56_run0_eq

private def box27704_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram56_run0 0 0 2 3 (98426709642317) false).map Grid.toRows)
private def box27704_13_gram56_left : Option (Grid 12) := box27704_13_gram56_leftRows.map Grid.ofRows
private theorem box27704_13_gram56_left_eq : splitChild? row27704Orientation.signs box27704_13_gram56_run0 0 0 2 3 (98426709642317) false = box27704_13_gram56_left := by decide +kernel

private def box27704_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram56_run0 0 0 2 3 (98426709642317) true).map Grid.toRows)
private def box27704_13_gram56_right : Option (Grid 12) := box27704_13_gram56_rightRows.map Grid.ofRows
private theorem box27704_13_gram56_right_eq : splitChild? row27704Orientation.signs box27704_13_gram56_run0 0 0 2 3 (98426709642317) true = box27704_13_gram56_right := by decide +kernel

private def box27704_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram56_left.bind (run row27704Orientation.signs 21 0x42a7a480a2b8a082ba21a2b8a1b5b182ba32a321a274b263a382a182a480b296a0824281923082302130))).map Grid.toRows)
private def box27704_13_gram57_run0 : Option (Grid 12) := box27704_13_gram57_run0Rows.map Grid.ofRows
private theorem box27704_13_gram57_run0_eq : (box27704_13_gram56_left.bind (run row27704Orientation.signs 21 0x42a7a480a2b8a082ba21a2b8a1b5b182ba32a321a274b263a382a182a480b296a0824281923082302130)) = box27704_13_gram57_run0 := by decide +kernel

private theorem box27704_13_gram57_run : box27704_13_gram56_left.bind (run row27704Orientation.signs 21 0x42a7a480a2b8a082ba21a2b8a1b5b182ba32a321a274b263a382a182a480b296a0824281923082302130) = box27704_13_gram57_run0 :=
  box27704_13_gram57_run0_eq

def box27704_13_gram57 : Tree 12 := .close 21 0x42a7a480a2b8a082ba21a2b8a1b5b182ba32a321a274b263a382a182a480b296a0824281923082302130
private theorem box27704_13_gram57_checked : box27704_13_gram57.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram56_left = true :=
  Tree.checkToFrom_close_eq box27704_13_gram57_run (by decide +kernel)

private def box27704_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram56_right.bind (run row27704Orientation.signs 6 0x3210a0828230213032102130))).map Grid.toRows)
private def box27704_13_gram58_run0 : Option (Grid 12) := box27704_13_gram58_run0Rows.map Grid.ofRows
private theorem box27704_13_gram58_run0_eq : (box27704_13_gram56_right.bind (run row27704Orientation.signs 6 0x3210a0828230213032102130)) = box27704_13_gram58_run0 := by decide +kernel

private theorem box27704_13_gram58_run : box27704_13_gram56_right.bind (run row27704Orientation.signs 6 0x3210a0828230213032102130) = box27704_13_gram58_run0 :=
  box27704_13_gram58_run0_eq

private def box27704_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram58_run0 0 0 0 8 (37223644132490) false).map Grid.toRows)
private def box27704_13_gram58_left : Option (Grid 12) := box27704_13_gram58_leftRows.map Grid.ofRows
private theorem box27704_13_gram58_left_eq : splitChild? row27704Orientation.signs box27704_13_gram58_run0 0 0 0 8 (37223644132490) false = box27704_13_gram58_left := by decide +kernel

private def box27704_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram58_run0 0 0 0 8 (37223644132490) true).map Grid.toRows)
private def box27704_13_gram58_right : Option (Grid 12) := box27704_13_gram58_rightRows.map Grid.ofRows
private theorem box27704_13_gram58_right_eq : splitChild? row27704Orientation.signs box27704_13_gram58_run0 0 0 0 8 (37223644132490) true = box27704_13_gram58_right := by decide +kernel

private def box27704_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram58_left.bind (run row27704Orientation.signs 21 0xa472a251a48052b852a8b263a182a082a297b296a27497424281854154319231a4804380918082308130))).map Grid.toRows)
private def box27704_13_gram59_run0 : Option (Grid 12) := box27704_13_gram59_run0Rows.map Grid.ofRows
private theorem box27704_13_gram59_run0_eq : (box27704_13_gram58_left.bind (run row27704Orientation.signs 21 0xa472a251a48052b852a8b263a182a082a297b296a27497424281854154319231a4804380918082308130)) = box27704_13_gram59_run0 := by decide +kernel

private theorem box27704_13_gram59_run : box27704_13_gram58_left.bind (run row27704Orientation.signs 21 0xa472a251a48052b852a8b263a182a082a297b296a27497424281854154319231a4804380918082308130) = box27704_13_gram59_run0 :=
  box27704_13_gram59_run0_eq

def box27704_13_gram59 : Tree 12 := .close 21 0xa472a251a48052b852a8b263a182a082a297b296a27497424281854154319231a4804380918082308130
private theorem box27704_13_gram59_checked : box27704_13_gram59.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram58_left = true :=
  Tree.checkToFrom_close_eq box27704_13_gram59_run (by decide +kernel)

private def box27704_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram58_right.bind (run row27704Orientation.signs 19 0x21a552b3b263a18252a8a297b296a27492839742428185415431a48043809280428082308130))).map Grid.toRows)
private def box27704_13_gram60_run0 : Option (Grid 12) := box27704_13_gram60_run0Rows.map Grid.ofRows
private theorem box27704_13_gram60_run0_eq : (box27704_13_gram58_right.bind (run row27704Orientation.signs 19 0x21a552b3b263a18252a8a297b296a27492839742428185415431a48043809280428082308130)) = box27704_13_gram60_run0 := by decide +kernel

private theorem box27704_13_gram60_run : box27704_13_gram58_right.bind (run row27704Orientation.signs 19 0x21a552b3b263a18252a8a297b296a27492839742428185415431a48043809280428082308130) = box27704_13_gram60_run0 :=
  box27704_13_gram60_run0_eq

def box27704_13_gram60 : Tree 12 := .close 19 0x21a552b3b263a18252a8a297b296a27492839742428185415431a48043809280428082308130
private theorem box27704_13_gram60_checked : box27704_13_gram60.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram58_right = true :=
  Tree.checkToFrom_close_eq box27704_13_gram60_run (by decide +kernel)

def box27704_13_gram58 : Tree 12 := .split 6 0x3210a0828230213032102130 0 8 (37223644132490) box27704_13_gram59 box27704_13_gram60
private theorem box27704_13_gram58_checked : box27704_13_gram58.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram56_right = true :=
  Tree.checkToFrom_split_eq box27704_13_gram58_run box27704_13_gram58_left_eq box27704_13_gram58_right_eq box27704_13_gram59_checked box27704_13_gram60_checked

def box27704_13_gram56 : Tree 12 := .split 6 0x84909083a081408184908130 2 3 (98426709642317) box27704_13_gram57 box27704_13_gram58
private theorem box27704_13_gram56_checked : box27704_13_gram56.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram55_left = true :=
  Tree.checkToFrom_split_eq box27704_13_gram56_run box27704_13_gram56_left_eq box27704_13_gram56_right_eq box27704_13_gram57_checked box27704_13_gram58_checked

private def box27704_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram55_right.bind (run row27704Orientation.signs 24 0x8193a0829180a27442818490a480a082408184904280a287819387424281408184909180b29692839183908382308130))).map Grid.toRows)
private def box27704_13_gram61_run0 : Option (Grid 12) := box27704_13_gram61_run0Rows.map Grid.ofRows
private theorem box27704_13_gram61_run0_eq : (box27704_13_gram55_right.bind (run row27704Orientation.signs 24 0x8193a0829180a27442818490a480a082408184904280a287819387424281408184909180b29692839183908382308130)) = box27704_13_gram61_run0 := by decide +kernel

private theorem box27704_13_gram61_run : box27704_13_gram55_right.bind (run row27704Orientation.signs 24 0x8193a0829180a27442818490a480a082408184904280a287819387424281408184909180b29692839183908382308130) = box27704_13_gram61_run0 :=
  box27704_13_gram61_run0_eq

private def box27704_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram61_run0 0 0 2 3 (98426709642317) false).map Grid.toRows)
private def box27704_13_gram61_left : Option (Grid 12) := box27704_13_gram61_leftRows.map Grid.ofRows
private theorem box27704_13_gram61_left_eq : splitChild? row27704Orientation.signs box27704_13_gram61_run0 0 0 2 3 (98426709642317) false = box27704_13_gram61_left := by decide +kernel

private def box27704_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram61_run0 0 0 2 3 (98426709642317) true).map Grid.toRows)
private def box27704_13_gram61_right : Option (Grid 12) := box27704_13_gram61_rightRows.map Grid.ofRows
private theorem box27704_13_gram61_right_eq : splitChild? row27704Orientation.signs box27704_13_gram61_run0 0 0 2 3 (98426709642317) true = box27704_13_gram61_right := by decide +kernel

private def box27704_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram61_left.bind (run row27704Orientation.signs 22 0x218552a3a25385a2a382532152a8a297a27452b39283b26397424281854154319231a4804380428082302130))).map Grid.toRows)
private def box27704_13_gram62_run0 : Option (Grid 12) := box27704_13_gram62_run0Rows.map Grid.ofRows
private theorem box27704_13_gram62_run0_eq : (box27704_13_gram61_left.bind (run row27704Orientation.signs 22 0x218552a3a25385a2a382532152a8a297a27452b39283b26397424281854154319231a4804380428082302130)) = box27704_13_gram62_run0 := by decide +kernel

private theorem box27704_13_gram62_run : box27704_13_gram61_left.bind (run row27704Orientation.signs 22 0x218552a3a25385a2a382532152a8a297a27452b39283b26397424281854154319231a4804380428082302130) = box27704_13_gram62_run0 :=
  box27704_13_gram62_run0_eq

def box27704_13_gram62 : Tree 12 := .close 22 0x218552a3a25385a2a382532152a8a297a27452b39283b26397424281854154319231a4804380428082302130
private theorem box27704_13_gram62_checked : box27704_13_gram62.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram61_left = true :=
  Tree.checkToFrom_close_eq box27704_13_gram62_run (by decide +kernel)

private def box27704_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram61_right.bind (run row27704Orientation.signs 18 0x21a552b3b263a182321052a8a297b2969283974242818541543192314380428082302130))).map Grid.toRows)
private def box27704_13_gram63_run0 : Option (Grid 12) := box27704_13_gram63_run0Rows.map Grid.ofRows
private theorem box27704_13_gram63_run0_eq : (box27704_13_gram61_right.bind (run row27704Orientation.signs 18 0x21a552b3b263a182321052a8a297b2969283974242818541543192314380428082302130)) = box27704_13_gram63_run0 := by decide +kernel

private theorem box27704_13_gram63_run : box27704_13_gram61_right.bind (run row27704Orientation.signs 18 0x21a552b3b263a182321052a8a297b2969283974242818541543192314380428082302130) = box27704_13_gram63_run0 :=
  box27704_13_gram63_run0_eq

def box27704_13_gram63 : Tree 12 := .close 18 0x21a552b3b263a182321052a8a297b2969283974242818541543192314380428082302130
private theorem box27704_13_gram63_checked : box27704_13_gram63.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram61_right = true :=
  Tree.checkToFrom_close_eq box27704_13_gram63_run (by decide +kernel)

def box27704_13_gram61 : Tree 12 := .split 24 0x8193a0829180a27442818490a480a082408184904280a287819387424281408184909180b29692839183908382308130 2 3 (98426709642317) box27704_13_gram62 box27704_13_gram63
private theorem box27704_13_gram61_checked : box27704_13_gram61.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram55_right = true :=
  Tree.checkToFrom_split_eq box27704_13_gram61_run box27704_13_gram61_left_eq box27704_13_gram61_right_eq box27704_13_gram62_checked box27704_13_gram63_checked

def box27704_13_gram55 : Tree 12 := .split 0 0x0 0 8 (42763526122912) box27704_13_gram56 box27704_13_gram61
private theorem box27704_13_gram55_checked : box27704_13_gram55.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram54_left = true :=
  Tree.checkToFrom_split_eq box27704_13_gram55_run box27704_13_gram55_left_eq box27704_13_gram55_right_eq box27704_13_gram56_checked box27704_13_gram61_checked

private def box27704_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram54_right.bind (run row27704Orientation.signs 8 0x64924281408184909283908382308130))).map Grid.toRows)
private def box27704_13_gram64_run0 : Option (Grid 12) := box27704_13_gram64_run0Rows.map Grid.ofRows
private theorem box27704_13_gram64_run0_eq : (box27704_13_gram54_right.bind (run row27704Orientation.signs 8 0x64924281408184909283908382308130)) = box27704_13_gram64_run0 := by decide +kernel

private theorem box27704_13_gram64_run : box27704_13_gram54_right.bind (run row27704Orientation.signs 8 0x64924281408184909283908382308130) = box27704_13_gram64_run0 :=
  box27704_13_gram64_run0_eq

private def box27704_13_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram64_run0 0 0 0 8 (64923054084600) false).map Grid.toRows)
private def box27704_13_gram64_left : Option (Grid 12) := box27704_13_gram64_leftRows.map Grid.ofRows
private theorem box27704_13_gram64_left_eq : splitChild? row27704Orientation.signs box27704_13_gram64_run0 0 0 0 8 (64923054084600) false = box27704_13_gram64_left := by decide +kernel

private def box27704_13_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram64_run0 0 0 0 8 (64923054084600) true).map Grid.toRows)
private def box27704_13_gram64_right : Option (Grid 12) := box27704_13_gram64_rightRows.map Grid.ofRows
private theorem box27704_13_gram64_right_eq : splitChild? row27704Orientation.signs box27704_13_gram64_run0 0 0 0 8 (64923054084600) true = box27704_13_gram64_right := by decide +kernel

private def box27704_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram64_left.bind (run row27704Orientation.signs 32 0xa182a152526152a8a297a27465b3854165215421a490a48042802180974052b3b2637092a082613240818490a287b2966194928390836492b982974287424281408170218490918082308130))).map Grid.toRows)
private def box27704_13_gram65_run0 : Option (Grid 12) := box27704_13_gram65_run0Rows.map Grid.ofRows
private theorem box27704_13_gram65_run0_eq : (box27704_13_gram64_left.bind (run row27704Orientation.signs 32 0xa182a152526152a8a297a27465b3854165215421a490a48042802180974052b3b2637092a082613240818490a287b2966194928390836492b982974287424281408170218490918082308130)) = box27704_13_gram65_run0 := by decide +kernel

private def box27704_13_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram65_run0.bind (run row27704Orientation.signs 6 0xa182a152526152a8a297a274))).map Grid.toRows)
private def box27704_13_gram65_run32 : Option (Grid 12) := box27704_13_gram65_run32Rows.map Grid.ofRows
private theorem box27704_13_gram65_run32_eq : (box27704_13_gram65_run0.bind (run row27704Orientation.signs 6 0xa182a152526152a8a297a274)) = box27704_13_gram65_run32 := by decide +kernel

private theorem box27704_13_gram65_run : box27704_13_gram64_left.bind (run row27704Orientation.signs 38 0xa182a152526152a8a297a27465b3854165215421a490a48042802180974052b3b2637092a082613240818490a287b2966194928390836492b982974287424281408170218490918082308130) = box27704_13_gram65_run32 :=
  run_from_eq row27704Orientation.signs 32 6 0xa182a152526152a8a297a27465b3854165215421a490a48042802180974052b3b2637092a082613240818490a287b2966194928390836492b982974287424281408170218490918082308130 box27704_13_gram65_run0_eq (box27704_13_gram65_run32_eq)

def box27704_13_gram65 : Tree 12 := .close 38 0xa182a152526152a8a297a27465b3854165215421a490a48042802180974052b3b2637092a082613240818490a287b2966194928390836492b982974287424281408170218490918082308130
private theorem box27704_13_gram65_checked : box27704_13_gram65.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram64_left = true :=
  Tree.checkToFrom_close_eq box27704_13_gram65_run (by decide +kernel)

private def box27704_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram64_right.bind (run row27704Orientation.signs 32 0xa1525261a18052a8a297a097a27465b3a082854165215421a4909740a27452b3b263619270929742613242814081a49084909180b29661949283a0839083b9827082a081918082308130))).map Grid.toRows)
private def box27704_13_gram66_run0 : Option (Grid 12) := box27704_13_gram66_run0Rows.map Grid.ofRows
private theorem box27704_13_gram66_run0_eq : (box27704_13_gram64_right.bind (run row27704Orientation.signs 32 0xa1525261a18052a8a297a097a27465b3a082854165215421a4909740a27452b3b263619270929742613242814081a49084909180b29661949283a0839083b9827082a081918082308130)) = box27704_13_gram66_run0 := by decide +kernel

private def box27704_13_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram66_run0.bind (run row27704Orientation.signs 5 0xa1525261a18052a8a297))).map Grid.toRows)
private def box27704_13_gram66_run32 : Option (Grid 12) := box27704_13_gram66_run32Rows.map Grid.ofRows
private theorem box27704_13_gram66_run32_eq : (box27704_13_gram66_run0.bind (run row27704Orientation.signs 5 0xa1525261a18052a8a297)) = box27704_13_gram66_run32 := by decide +kernel

private theorem box27704_13_gram66_run : box27704_13_gram64_right.bind (run row27704Orientation.signs 37 0xa1525261a18052a8a297a097a27465b3a082854165215421a4909740a27452b3b263619270929742613242814081a49084909180b29661949283a0839083b9827082a081918082308130) = box27704_13_gram66_run32 :=
  run_from_eq row27704Orientation.signs 32 5 0xa1525261a18052a8a297a097a27465b3a082854165215421a4909740a27452b3b263619270929742613242814081a49084909180b29661949283a0839083b9827082a081918082308130 box27704_13_gram66_run0_eq (box27704_13_gram66_run32_eq)

def box27704_13_gram66 : Tree 12 := .close 37 0xa1525261a18052a8a297a097a27465b3a082854165215421a4909740a27452b3b263619270929742613242814081a49084909180b29661949283a0839083b9827082a081918082308130
private theorem box27704_13_gram66_checked : box27704_13_gram66.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram64_right = true :=
  Tree.checkToFrom_close_eq box27704_13_gram66_run (by decide +kernel)

def box27704_13_gram64 : Tree 12 := .split 8 0x64924281408184909283908382308130 0 8 (64923054084600) box27704_13_gram65 box27704_13_gram66
private theorem box27704_13_gram64_checked : box27704_13_gram64.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram54_right = true :=
  Tree.checkToFrom_split_eq box27704_13_gram64_run box27704_13_gram64_left_eq box27704_13_gram64_right_eq box27704_13_gram65_checked box27704_13_gram66_checked

def box27704_13_gram54 : Tree 12 := .split 0 0x0 0 8 (53843290103756) box27704_13_gram55 box27704_13_gram64
private theorem box27704_13_gram54_checked : box27704_13_gram54.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram53_left = true :=
  Tree.checkToFrom_split_eq box27704_13_gram54_run box27704_13_gram54_left_eq box27704_13_gram54_right_eq box27704_13_gram55_checked box27704_13_gram64_checked

private def box27704_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram53_right.bind (run row27704Orientation.signs 6 0x52b39283a083b263b2818230))).map Grid.toRows)
private def box27704_13_gram67_run0 : Option (Grid 12) := box27704_13_gram67_run0Rows.map Grid.ofRows
private theorem box27704_13_gram67_run0_eq : (box27704_13_gram53_right.bind (run row27704Orientation.signs 6 0x52b39283a083b263b2818230)) = box27704_13_gram67_run0 := by decide +kernel

private theorem box27704_13_gram67_run : box27704_13_gram53_right.bind (run row27704Orientation.signs 6 0x52b39283a083b263b2818230) = box27704_13_gram67_run0 :=
  box27704_13_gram67_run0_eq

private def box27704_13_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram67_run0 0 0 0 8 (98162346027132) false).map Grid.toRows)
private def box27704_13_gram67_left : Option (Grid 12) := box27704_13_gram67_leftRows.map Grid.ofRows
private theorem box27704_13_gram67_left_eq : splitChild? row27704Orientation.signs box27704_13_gram67_run0 0 0 0 8 (98162346027132) false = box27704_13_gram67_left := by decide +kernel

private def box27704_13_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram67_run0 0 0 0 8 (98162346027132) true).map Grid.toRows)
private def box27704_13_gram67_right : Option (Grid 12) := box27704_13_gram67_rightRows.map Grid.ofRows
private theorem box27704_13_gram67_right_eq : splitChild? row27704Orientation.signs box27704_13_gram67_run0 0 0 0 8 (98162346027132) true = box27704_13_gram67_right := by decide +kernel

private def box27704_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram67_left.bind (run row27704Orientation.signs 18 0x709240818490974070929740709240818490928390837082974242814081874182308130))).map Grid.toRows)
private def box27704_13_gram68_run0 : Option (Grid 12) := box27704_13_gram68_run0Rows.map Grid.ofRows
private theorem box27704_13_gram68_run0_eq : (box27704_13_gram67_left.bind (run row27704Orientation.signs 18 0x709240818490974070929740709240818490928390837082974242814081874182308130)) = box27704_13_gram68_run0 := by decide +kernel

private theorem box27704_13_gram68_run : box27704_13_gram67_left.bind (run row27704Orientation.signs 18 0x709240818490974070929740709240818490928390837082974242814081874182308130) = box27704_13_gram68_run0 :=
  box27704_13_gram68_run0_eq

private def box27704_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram68_run0 0 0 0 8 (87082582046288) false).map Grid.toRows)
private def box27704_13_gram68_left : Option (Grid 12) := box27704_13_gram68_leftRows.map Grid.ofRows
private theorem box27704_13_gram68_left_eq : splitChild? row27704Orientation.signs box27704_13_gram68_run0 0 0 0 8 (87082582046288) false = box27704_13_gram68_left := by decide +kernel

private def box27704_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27704Orientation.signs box27704_13_gram68_run0 0 0 0 8 (87082582046288) true).map Grid.toRows)
private def box27704_13_gram68_right : Option (Grid 12) := box27704_13_gram68_rightRows.map Grid.ofRows
private theorem box27704_13_gram68_right_eq : splitChild? row27704Orientation.signs box27704_13_gram68_run0 0 0 0 8 (87082582046288) true = box27704_13_gram68_right := by decide +kernel

private def box27704_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram68_left.bind (run row27704Orientation.signs 25 0xa251a18052a8a297a097a287a1937092a082874185415421879091809740a287928390837182428140818741874082308130))).map Grid.toRows)
private def box27704_13_gram69_run0 : Option (Grid 12) := box27704_13_gram69_run0Rows.map Grid.ofRows
private theorem box27704_13_gram69_run0_eq : (box27704_13_gram68_left.bind (run row27704Orientation.signs 25 0xa251a18052a8a297a097a287a1937092a082874185415421879091809740a287928390837182428140818741874082308130)) = box27704_13_gram69_run0 := by decide +kernel

private theorem box27704_13_gram69_run : box27704_13_gram68_left.bind (run row27704Orientation.signs 25 0xa251a18052a8a297a097a287a1937092a082874185415421879091809740a287928390837182428140818741874082308130) = box27704_13_gram69_run0 :=
  box27704_13_gram69_run0_eq

def box27704_13_gram69 : Tree 12 := .close 25 0xa251a18052a8a297a097a287a1937092a082874185415421879091809740a287928390837182428140818741874082308130
private theorem box27704_13_gram69_checked : box27704_13_gram69.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram68_left = true :=
  Tree.checkToFrom_close_eq box27704_13_gram69_run (by decide +kernel)

private def box27704_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram68_right.bind (run row27704Orientation.signs 26 0xa251a19052a8a297a097a274a193709285415421a490849091809740a2839283a08390837092a082428140818490928082308130))).map Grid.toRows)
private def box27704_13_gram70_run0 : Option (Grid 12) := box27704_13_gram70_run0Rows.map Grid.ofRows
private theorem box27704_13_gram70_run0_eq : (box27704_13_gram68_right.bind (run row27704Orientation.signs 26 0xa251a19052a8a297a097a274a193709285415421a490849091809740a2839283a08390837092a082428140818490928082308130)) = box27704_13_gram70_run0 := by decide +kernel

private theorem box27704_13_gram70_run : box27704_13_gram68_right.bind (run row27704Orientation.signs 26 0xa251a19052a8a297a097a274a193709285415421a490849091809740a2839283a08390837092a082428140818490928082308130) = box27704_13_gram70_run0 :=
  box27704_13_gram70_run0_eq

def box27704_13_gram70 : Tree 12 := .close 26 0xa251a19052a8a297a097a274a193709285415421a490849091809740a2839283a08390837092a082428140818490928082308130
private theorem box27704_13_gram70_checked : box27704_13_gram70.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram68_right = true :=
  Tree.checkToFrom_close_eq box27704_13_gram70_run (by decide +kernel)

def box27704_13_gram68 : Tree 12 := .split 18 0x709240818490974070929740709240818490928390837082974242814081874182308130 0 8 (87082582046288) box27704_13_gram69 box27704_13_gram70
private theorem box27704_13_gram68_checked : box27704_13_gram68.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram67_left = true :=
  Tree.checkToFrom_split_eq box27704_13_gram68_run box27704_13_gram68_left_eq box27704_13_gram68_right_eq box27704_13_gram69_checked box27704_13_gram70_checked

private def box27704_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram67_right.bind (run row27704Orientation.signs 32 0xa074a0837092a37297a0a490a290732070a9a098a970974070a9709297a0a9709740709297407092a08297407092a2909740a082708297424281408187419283a083908382308130))).map Grid.toRows)
private def box27704_13_gram71_run0 : Option (Grid 12) := box27704_13_gram71_run0Rows.map Grid.ofRows
private theorem box27704_13_gram71_run0_eq : (box27704_13_gram67_right.bind (run row27704Orientation.signs 32 0xa074a0837092a37297a0a490a290732070a9a098a970974070a9709297a0a9709740709297407092a08297407092a2909740a082708297424281408187419283a083908382308130)) = box27704_13_gram71_run0 := by decide +kernel

private def box27704_13_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27704_13_gram71_run0.bind (run row27704Orientation.signs 4 0xa074a0837092a372))).map Grid.toRows)
private def box27704_13_gram71_run32 : Option (Grid 12) := box27704_13_gram71_run32Rows.map Grid.ofRows
private theorem box27704_13_gram71_run32_eq : (box27704_13_gram71_run0.bind (run row27704Orientation.signs 4 0xa074a0837092a372)) = box27704_13_gram71_run32 := by decide +kernel

private theorem box27704_13_gram71_run : box27704_13_gram67_right.bind (run row27704Orientation.signs 36 0xa074a0837092a37297a0a490a290732070a9a098a970974070a9709297a0a9709740709297407092a08297407092a2909740a082708297424281408187419283a083908382308130) = box27704_13_gram71_run32 :=
  run_from_eq row27704Orientation.signs 32 4 0xa074a0837092a37297a0a490a290732070a9a098a970974070a9709297a0a9709740709297407092a08297407092a2909740a082708297424281408187419283a083908382308130 box27704_13_gram71_run0_eq (box27704_13_gram71_run32_eq)

def box27704_13_gram71 : Tree 12 := .close 36 0xa074a0837092a37297a0a490a290732070a9a098a970974070a9709297a0a9709740709297407092a08297407092a2909740a082708297424281408187419283a083908382308130
private theorem box27704_13_gram71_checked : box27704_13_gram71.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram67_right = true :=
  Tree.checkToFrom_close_eq box27704_13_gram71_run (by decide +kernel)

def box27704_13_gram67 : Tree 12 := .split 6 0x52b39283a083b263b2818230 0 8 (98162346027132) box27704_13_gram68 box27704_13_gram71
private theorem box27704_13_gram67_checked : box27704_13_gram67.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram53_right = true :=
  Tree.checkToFrom_split_eq box27704_13_gram67_run box27704_13_gram67_left_eq box27704_13_gram67_right_eq box27704_13_gram68_checked box27704_13_gram71_checked

def box27704_13_gram53 : Tree 12 := .split 11 0x52313210213032102130321021303210213032102130 0 8 (76002818065444) box27704_13_gram54 box27704_13_gram67
theorem box27704_13_gram53_checked : box27704_13_gram53.checkToFrom row27704Orientation.signs (fun _ => false) box27704_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box27704_13_gram53_run box27704_13_gram53_left_eq box27704_13_gram53_right_eq box27704_13_gram54_checked box27704_13_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
