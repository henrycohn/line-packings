module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box26.Bounds

/-! # Gram checks for row 12112 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_26_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram921_right.bind (run row12112Orientation.signs 16 0x2130421032107283213032102130321021303210613021303210603272302130))).map Grid.toRows)
private def box12112_26_gram1039_run0 : Option (Grid 12) := box12112_26_gram1039_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1039_run0_eq : (box12112_26_gram921_right.bind (run row12112Orientation.signs 16 0x2130421032107283213032102130321021303210613021303210603272302130)) = box12112_26_gram1039_run0 := by decide +kernel

private theorem box12112_26_gram1039_run : box12112_26_gram921_right.bind (run row12112Orientation.signs 16 0x2130421032107283213032102130321021303210613021303210603272302130) = box12112_26_gram1039_run0 :=
  box12112_26_gram1039_run0_eq

private def box12112_26_gram1039_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1039_run0 0 0 3 6 (67274128728014) false).map Grid.toRows)
private def box12112_26_gram1039_left : Option (Grid 12) := box12112_26_gram1039_leftRows.map Grid.ofRows
private theorem box12112_26_gram1039_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1039_run0 0 0 3 6 (67274128728014) false = box12112_26_gram1039_left := by decide +kernel

private def box12112_26_gram1039_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1039_run0 0 0 3 6 (67274128728014) true).map Grid.toRows)
private def box12112_26_gram1039_right : Option (Grid 12) := box12112_26_gram1039_rightRows.map Grid.ofRows
private theorem box12112_26_gram1039_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1039_run0 0 0 3 6 (67274128728014) true = box12112_26_gram1039_right := by decide +kernel

private def box12112_26_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1039_left.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_26_gram1040_run0 : Option (Grid 12) := box12112_26_gram1040_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1040_run0_eq : (box12112_26_gram1039_left.bind (run row12112Orientation.signs 1 0x6532)) = box12112_26_gram1040_run0 := by decide +kernel

private theorem box12112_26_gram1040_run : box12112_26_gram1039_left.bind (run row12112Orientation.signs 1 0x6532) = box12112_26_gram1040_run0 :=
  box12112_26_gram1040_run0_eq

private def box12112_26_gram1040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1040_run0 0 0 2 8 (-72955536047273) false).map Grid.toRows)
private def box12112_26_gram1040_left : Option (Grid 12) := box12112_26_gram1040_leftRows.map Grid.ofRows
private theorem box12112_26_gram1040_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1040_run0 0 0 2 8 (-72955536047273) false = box12112_26_gram1040_left := by decide +kernel

private def box12112_26_gram1040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1040_run0 0 0 2 8 (-72955536047273) true).map Grid.toRows)
private def box12112_26_gram1040_right : Option (Grid 12) := box12112_26_gram1040_rightRows.map Grid.ofRows
private theorem box12112_26_gram1040_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1040_run0 0 0 2 8 (-72955536047273) true = box12112_26_gram1040_right := by decide +kernel

private def box12112_26_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1040_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_26_gram1041_run0 : Option (Grid 12) := box12112_26_gram1041_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1041_run0_eq : (box12112_26_gram1040_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_26_gram1041_run0 := by decide +kernel

private theorem box12112_26_gram1041_run : box12112_26_gram1040_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_26_gram1041_run0 :=
  box12112_26_gram1041_run0_eq

private def box12112_26_gram1041_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1041_run0 0 0 3 6 (43690605535665) false).map Grid.toRows)
private def box12112_26_gram1041_left : Option (Grid 12) := box12112_26_gram1041_leftRows.map Grid.ofRows
private theorem box12112_26_gram1041_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1041_run0 0 0 3 6 (43690605535665) false = box12112_26_gram1041_left := by decide +kernel

private def box12112_26_gram1041_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1041_run0 0 0 3 6 (43690605535665) true).map Grid.toRows)
private def box12112_26_gram1041_right : Option (Grid 12) := box12112_26_gram1041_rightRows.map Grid.ofRows
private theorem box12112_26_gram1041_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1041_run0 0 0 3 6 (43690605535665) true = box12112_26_gram1041_right := by decide +kernel

private def box12112_26_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1041_left.bind (run row12112Orientation.signs 2 0x51626132))).map Grid.toRows)
private def box12112_26_gram1042_run0 : Option (Grid 12) := box12112_26_gram1042_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1042_run0_eq : (box12112_26_gram1041_left.bind (run row12112Orientation.signs 2 0x51626132)) = box12112_26_gram1042_run0 := by decide +kernel

private theorem box12112_26_gram1042_run : box12112_26_gram1041_left.bind (run row12112Orientation.signs 2 0x51626132) = box12112_26_gram1042_run0 :=
  box12112_26_gram1042_run0_eq

private def box12112_26_gram1042_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1042_run0 0 0 2 8 (-95592158019745) false).map Grid.toRows)
private def box12112_26_gram1042_left : Option (Grid 12) := box12112_26_gram1042_leftRows.map Grid.ofRows
private theorem box12112_26_gram1042_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1042_run0 0 0 2 8 (-95592158019745) false = box12112_26_gram1042_left := by decide +kernel

private def box12112_26_gram1042_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1042_run0 0 0 2 8 (-95592158019745) true).map Grid.toRows)
private def box12112_26_gram1042_right : Option (Grid 12) := box12112_26_gram1042_rightRows.map Grid.ofRows
private theorem box12112_26_gram1042_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1042_run0 0 0 2 8 (-95592158019745) true = box12112_26_gram1042_right := by decide +kernel

private def box12112_26_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1042_left.bind (run row12112Orientation.signs 4 0x9271728386328132))).map Grid.toRows)
private def box12112_26_gram1043_run0 : Option (Grid 12) := box12112_26_gram1043_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1043_run0_eq : (box12112_26_gram1042_left.bind (run row12112Orientation.signs 4 0x9271728386328132)) = box12112_26_gram1043_run0 := by decide +kernel

private theorem box12112_26_gram1043_run : box12112_26_gram1042_left.bind (run row12112Orientation.signs 4 0x9271728386328132) = box12112_26_gram1043_run0 :=
  box12112_26_gram1043_run0_eq

private def box12112_26_gram1043_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1043_run0 0 0 3 6 (31898843939491) false).map Grid.toRows)
private def box12112_26_gram1043_left : Option (Grid 12) := box12112_26_gram1043_leftRows.map Grid.ofRows
private theorem box12112_26_gram1043_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1043_run0 0 0 3 6 (31898843939491) false = box12112_26_gram1043_left := by decide +kernel

private def box12112_26_gram1043_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1043_run0 0 0 3 6 (31898843939491) true).map Grid.toRows)
private def box12112_26_gram1043_right : Option (Grid 12) := box12112_26_gram1043_rightRows.map Grid.ofRows
private theorem box12112_26_gram1043_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1043_run0 0 0 3 6 (31898843939491) true = box12112_26_gram1043_right := by decide +kernel

private def box12112_26_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1043_left.bind (run row12112Orientation.signs 7 0x9271918386737063936276326032))).map Grid.toRows)
private def box12112_26_gram1044_run0 : Option (Grid 12) := box12112_26_gram1044_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1044_run0_eq : (box12112_26_gram1043_left.bind (run row12112Orientation.signs 7 0x9271918386737063936276326032)) = box12112_26_gram1044_run0 := by decide +kernel

private theorem box12112_26_gram1044_run : box12112_26_gram1043_left.bind (run row12112Orientation.signs 7 0x9271918386737063936276326032) = box12112_26_gram1044_run0 :=
  box12112_26_gram1044_run0_eq

private def box12112_26_gram1044_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1044_run0 0 0 2 8 (-106910469005981) false).map Grid.toRows)
private def box12112_26_gram1044_left : Option (Grid 12) := box12112_26_gram1044_leftRows.map Grid.ofRows
private theorem box12112_26_gram1044_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1044_run0 0 0 2 8 (-106910469005981) false = box12112_26_gram1044_left := by decide +kernel

private def box12112_26_gram1044_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1044_run0 0 0 2 8 (-106910469005981) true).map Grid.toRows)
private def box12112_26_gram1044_right : Option (Grid 12) := box12112_26_gram1044_rightRows.map Grid.ofRows
private theorem box12112_26_gram1044_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1044_run0 0 0 2 8 (-106910469005981) true = box12112_26_gram1044_right := by decide +kernel

private def box12112_26_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1044_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_26_gram1045_run0 : Option (Grid 12) := box12112_26_gram1045_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1045_run0_eq : (box12112_26_gram1044_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_26_gram1045_run0 := by decide +kernel

private theorem box12112_26_gram1045_run : box12112_26_gram1044_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_26_gram1045_run0 :=
  box12112_26_gram1045_run0_eq

def box12112_26_gram1045 : Tree 12 := .close 2 0x82968632
private theorem box12112_26_gram1045_checked : box12112_26_gram1045.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1044_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1045_run (by decide +kernel)

private def box12112_26_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1044_right.bind (run row12112Orientation.signs 1 0x9062))).map Grid.toRows)
private def box12112_26_gram1046_run0 : Option (Grid 12) := box12112_26_gram1046_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1046_run0_eq : (box12112_26_gram1044_right.bind (run row12112Orientation.signs 1 0x9062)) = box12112_26_gram1046_run0 := by decide +kernel

private theorem box12112_26_gram1046_run : box12112_26_gram1044_right.bind (run row12112Orientation.signs 1 0x9062) = box12112_26_gram1046_run0 :=
  box12112_26_gram1046_run0_eq

private def box12112_26_gram1046_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1046_run0 0 0 2 3 (97719750826099) false).map Grid.toRows)
private def box12112_26_gram1046_left : Option (Grid 12) := box12112_26_gram1046_leftRows.map Grid.ofRows
private theorem box12112_26_gram1046_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1046_run0 0 0 2 3 (97719750826099) false = box12112_26_gram1046_left := by decide +kernel

private def box12112_26_gram1046_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1046_run0 0 0 2 3 (97719750826099) true).map Grid.toRows)
private def box12112_26_gram1046_right : Option (Grid 12) := box12112_26_gram1046_rightRows.map Grid.ofRows
private theorem box12112_26_gram1046_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1046_run0 0 0 2 3 (97719750826099) true = box12112_26_gram1046_right := by decide +kernel

private def box12112_26_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1046_left.bind (run row12112Orientation.signs 23 0x96416430918381634063936292714031432192864391425186909183936290628632813261325132603290712130))).map Grid.toRows)
private def box12112_26_gram1047_run0 : Option (Grid 12) := box12112_26_gram1047_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1047_run0_eq : (box12112_26_gram1046_left.bind (run row12112Orientation.signs 23 0x96416430918381634063936292714031432192864391425186909183936290628632813261325132603290712130)) = box12112_26_gram1047_run0 := by decide +kernel

private theorem box12112_26_gram1047_run : box12112_26_gram1046_left.bind (run row12112Orientation.signs 23 0x96416430918381634063936292714031432192864391425186909183936290628632813261325132603290712130) = box12112_26_gram1047_run0 :=
  box12112_26_gram1047_run0_eq

def box12112_26_gram1047 : Tree 12 := .close 23 0x96416430918381634063936292714031432192864391425186909183936290628632813261325132603290712130
private theorem box12112_26_gram1047_checked : box12112_26_gram1047.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1046_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1047_run (by decide +kernel)

private def box12112_26_gram1048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1046_right.bind (run row12112Orientation.signs 15 0x986286329271869021308296928672839183718390628632813260329071))).map Grid.toRows)
private def box12112_26_gram1048_run0 : Option (Grid 12) := box12112_26_gram1048_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1048_run0_eq : (box12112_26_gram1046_right.bind (run row12112Orientation.signs 15 0x986286329271869021308296928672839183718390628632813260329071)) = box12112_26_gram1048_run0 := by decide +kernel

private theorem box12112_26_gram1048_run : box12112_26_gram1046_right.bind (run row12112Orientation.signs 15 0x986286329271869021308296928672839183718390628632813260329071) = box12112_26_gram1048_run0 :=
  box12112_26_gram1048_run0_eq

def box12112_26_gram1048 : Tree 12 := .close 15 0x986286329271869021308296928672839183718390628632813260329071
private theorem box12112_26_gram1048_checked : box12112_26_gram1048.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1046_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1048_run (by decide +kernel)

def box12112_26_gram1046 : Tree 12 := .split 1 0x9062 2 3 (97719750826099) box12112_26_gram1047 box12112_26_gram1048
private theorem box12112_26_gram1046_checked : box12112_26_gram1046.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1044_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1046_run box12112_26_gram1046_left_eq box12112_26_gram1046_right_eq box12112_26_gram1047_checked box12112_26_gram1048_checked

def box12112_26_gram1044 : Tree 12 := .split 7 0x9271918386737063936276326032 2 8 (-106910469005981) box12112_26_gram1045 box12112_26_gram1046
private theorem box12112_26_gram1044_checked : box12112_26_gram1044.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1043_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1044_run box12112_26_gram1044_left_eq box12112_26_gram1044_right_eq box12112_26_gram1045_checked box12112_26_gram1046_checked

private def box12112_26_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1043_right.bind (run row12112Orientation.signs 9 0x869090717063768391838673936290626032))).map Grid.toRows)
private def box12112_26_gram1049_run0 : Option (Grid 12) := box12112_26_gram1049_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1049_run0_eq : (box12112_26_gram1043_right.bind (run row12112Orientation.signs 9 0x869090717063768391838673936290626032)) = box12112_26_gram1049_run0 := by decide +kernel

private theorem box12112_26_gram1049_run : box12112_26_gram1043_right.bind (run row12112Orientation.signs 9 0x869090717063768391838673936290626032) = box12112_26_gram1049_run0 :=
  box12112_26_gram1049_run0_eq

private def box12112_26_gram1049_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1049_run0 0 0 2 8 (-106910469005981) false).map Grid.toRows)
private def box12112_26_gram1049_left : Option (Grid 12) := box12112_26_gram1049_leftRows.map Grid.ofRows
private theorem box12112_26_gram1049_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1049_run0 0 0 2 8 (-106910469005981) false = box12112_26_gram1049_left := by decide +kernel

private def box12112_26_gram1049_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1049_run0 0 0 2 8 (-106910469005981) true).map Grid.toRows)
private def box12112_26_gram1049_right : Option (Grid 12) := box12112_26_gram1049_rightRows.map Grid.ofRows
private theorem box12112_26_gram1049_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1049_run0 0 0 2 8 (-106910469005981) true = box12112_26_gram1049_right := by decide +kernel

private def box12112_26_gram1050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1049_left.bind (run row12112Orientation.signs 11 0x71929782729192719721928672839183718386328132))).map Grid.toRows)
private def box12112_26_gram1050_run0 : Option (Grid 12) := box12112_26_gram1050_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1050_run0_eq : (box12112_26_gram1049_left.bind (run row12112Orientation.signs 11 0x71929782729192719721928672839183718386328132)) = box12112_26_gram1050_run0 := by decide +kernel

private theorem box12112_26_gram1050_run : box12112_26_gram1049_left.bind (run row12112Orientation.signs 11 0x71929782729192719721928672839183718386328132) = box12112_26_gram1050_run0 :=
  box12112_26_gram1050_run0_eq

def box12112_26_gram1050 : Tree 12 := .close 11 0x71929782729192719721928672839183718386328132
private theorem box12112_26_gram1050_checked : box12112_26_gram1050.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1049_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1050_run (by decide +kernel)

private theorem box12112_26_gram1051_run : box12112_26_gram1049_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram1049_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram1049_right

private def box12112_26_gram1051_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1049_right 0 0 2 3 (97719750826099) false).map Grid.toRows)
private def box12112_26_gram1051_left : Option (Grid 12) := box12112_26_gram1051_leftRows.map Grid.ofRows
private theorem box12112_26_gram1051_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1049_right 0 0 2 3 (97719750826099) false = box12112_26_gram1051_left := by decide +kernel

private def box12112_26_gram1051_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1049_right 0 0 2 3 (97719750826099) true).map Grid.toRows)
private def box12112_26_gram1051_right : Option (Grid 12) := box12112_26_gram1051_rightRows.map Grid.ofRows
private theorem box12112_26_gram1051_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1049_right 0 0 2 3 (97719750826099) true = box12112_26_gram1051_right := by decide +kernel

private def box12112_26_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1051_left.bind (run row12112Orientation.signs 10 0x6194643040314321439142519183936281325132))).map Grid.toRows)
private def box12112_26_gram1052_run0 : Option (Grid 12) := box12112_26_gram1052_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1052_run0_eq : (box12112_26_gram1051_left.bind (run row12112Orientation.signs 10 0x6194643040314321439142519183936281325132)) = box12112_26_gram1052_run0 := by decide +kernel

private theorem box12112_26_gram1052_run : box12112_26_gram1051_left.bind (run row12112Orientation.signs 10 0x6194643040314321439142519183936281325132) = box12112_26_gram1052_run0 :=
  box12112_26_gram1052_run0_eq

def box12112_26_gram1052 : Tree 12 := .close 10 0x6194643040314321439142519183936281325132
private theorem box12112_26_gram1052_checked : box12112_26_gram1052.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1051_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1052_run (by decide +kernel)

private def box12112_26_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1051_right.bind (run row12112Orientation.signs 15 0x319881968193918386929362813261329271213092867283718386328132))).map Grid.toRows)
private def box12112_26_gram1053_run0 : Option (Grid 12) := box12112_26_gram1053_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1053_run0_eq : (box12112_26_gram1051_right.bind (run row12112Orientation.signs 15 0x319881968193918386929362813261329271213092867283718386328132)) = box12112_26_gram1053_run0 := by decide +kernel

private theorem box12112_26_gram1053_run : box12112_26_gram1051_right.bind (run row12112Orientation.signs 15 0x319881968193918386929362813261329271213092867283718386328132) = box12112_26_gram1053_run0 :=
  box12112_26_gram1053_run0_eq

def box12112_26_gram1053 : Tree 12 := .close 15 0x319881968193918386929362813261329271213092867283718386328132
private theorem box12112_26_gram1053_checked : box12112_26_gram1053.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1051_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1053_run (by decide +kernel)

def box12112_26_gram1051 : Tree 12 := .split 0 0x0 2 3 (97719750826099) box12112_26_gram1052 box12112_26_gram1053
private theorem box12112_26_gram1051_checked : box12112_26_gram1051.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1049_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1051_run box12112_26_gram1051_left_eq box12112_26_gram1051_right_eq box12112_26_gram1052_checked box12112_26_gram1053_checked

def box12112_26_gram1049 : Tree 12 := .split 9 0x869090717063768391838673936290626032 2 8 (-106910469005981) box12112_26_gram1050 box12112_26_gram1051
private theorem box12112_26_gram1049_checked : box12112_26_gram1049.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1043_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1049_run box12112_26_gram1049_left_eq box12112_26_gram1049_right_eq box12112_26_gram1050_checked box12112_26_gram1051_checked

def box12112_26_gram1043 : Tree 12 := .split 4 0x9271728386328132 3 6 (31898843939491) box12112_26_gram1044 box12112_26_gram1049
private theorem box12112_26_gram1043_checked : box12112_26_gram1043.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1042_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1043_run box12112_26_gram1043_left_eq box12112_26_gram1043_right_eq box12112_26_gram1044_checked box12112_26_gram1049_checked

private def box12112_26_gram1054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1042_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_26_gram1054_run0 : Option (Grid 12) := box12112_26_gram1054_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1054_run0_eq : (box12112_26_gram1042_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_26_gram1054_run0 := by decide +kernel

private theorem box12112_26_gram1054_run : box12112_26_gram1042_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_26_gram1054_run0 :=
  box12112_26_gram1054_run0_eq

private def box12112_26_gram1054_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1054_run0 0 0 3 6 (31898843939491) false).map Grid.toRows)
private def box12112_26_gram1054_left : Option (Grid 12) := box12112_26_gram1054_leftRows.map Grid.ofRows
private theorem box12112_26_gram1054_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1054_run0 0 0 3 6 (31898843939491) false = box12112_26_gram1054_left := by decide +kernel

private def box12112_26_gram1054_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1054_run0 0 0 3 6 (31898843939491) true).map Grid.toRows)
private def box12112_26_gram1054_right : Option (Grid 12) := box12112_26_gram1054_rightRows.map Grid.ofRows
private theorem box12112_26_gram1054_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1054_run0 0 0 3 6 (31898843939491) true = box12112_26_gram1054_right := by decide +kernel

private def box12112_26_gram1055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1054_left.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_26_gram1055_run0 : Option (Grid 12) := box12112_26_gram1055_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1055_run0_eq : (box12112_26_gram1054_left.bind (run row12112Orientation.signs 1 0x6132)) = box12112_26_gram1055_run0 := by decide +kernel

private theorem box12112_26_gram1055_run : box12112_26_gram1054_left.bind (run row12112Orientation.signs 1 0x6132) = box12112_26_gram1055_run0 :=
  box12112_26_gram1055_run0_eq

private def box12112_26_gram1055_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1055_run0 0 0 2 8 (-84273847033509) false).map Grid.toRows)
private def box12112_26_gram1055_left : Option (Grid 12) := box12112_26_gram1055_leftRows.map Grid.ofRows
private theorem box12112_26_gram1055_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1055_run0 0 0 2 8 (-84273847033509) false = box12112_26_gram1055_left := by decide +kernel

private def box12112_26_gram1055_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1055_run0 0 0 2 8 (-84273847033509) true).map Grid.toRows)
private def box12112_26_gram1055_right : Option (Grid 12) := box12112_26_gram1055_rightRows.map Grid.ofRows
private theorem box12112_26_gram1055_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1055_run0 0 0 2 8 (-84273847033509) true = box12112_26_gram1055_right := by decide +kernel

private theorem box12112_26_gram1056_run : box12112_26_gram1055_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram1055_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram1055_left

private def box12112_26_gram1056_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1055_left 0 0 2 3 (97719750826099) false).map Grid.toRows)
private def box12112_26_gram1056_left : Option (Grid 12) := box12112_26_gram1056_leftRows.map Grid.ofRows
private theorem box12112_26_gram1056_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1055_left 0 0 2 3 (97719750826099) false = box12112_26_gram1056_left := by decide +kernel

private def box12112_26_gram1056_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1055_left 0 0 2 3 (97719750826099) true).map Grid.toRows)
private def box12112_26_gram1056_right : Option (Grid 12) := box12112_26_gram1056_rightRows.map Grid.ofRows
private theorem box12112_26_gram1056_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1055_left 0 0 2 3 (97719750826099) true = box12112_26_gram1056_right := by decide +kernel

private def box12112_26_gram1057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1056_left.bind (run row12112Orientation.signs 14 0x61946483845386328621432143105382918286528132927140212130))).map Grid.toRows)
private def box12112_26_gram1057_run0 : Option (Grid 12) := box12112_26_gram1057_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1057_run0_eq : (box12112_26_gram1056_left.bind (run row12112Orientation.signs 14 0x61946483845386328621432143105382918286528132927140212130)) = box12112_26_gram1057_run0 := by decide +kernel

private theorem box12112_26_gram1057_run : box12112_26_gram1056_left.bind (run row12112Orientation.signs 14 0x61946483845386328621432143105382918286528132927140212130) = box12112_26_gram1057_run0 :=
  box12112_26_gram1057_run0_eq

def box12112_26_gram1057 : Tree 12 := .close 14 0x61946483845386328621432143105382918286528132927140212130
private theorem box12112_26_gram1057_checked : box12112_26_gram1057.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1056_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1057_run (by decide +kernel)

private def box12112_26_gram1058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1056_right.bind (run row12112Orientation.signs 16 0x9164918381639362863261326430403143214310421032106032927140212130))).map Grid.toRows)
private def box12112_26_gram1058_run0 : Option (Grid 12) := box12112_26_gram1058_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1058_run0_eq : (box12112_26_gram1056_right.bind (run row12112Orientation.signs 16 0x9164918381639362863261326430403143214310421032106032927140212130)) = box12112_26_gram1058_run0 := by decide +kernel

private theorem box12112_26_gram1058_run : box12112_26_gram1056_right.bind (run row12112Orientation.signs 16 0x9164918381639362863261326430403143214310421032106032927140212130) = box12112_26_gram1058_run0 :=
  box12112_26_gram1058_run0_eq

def box12112_26_gram1058 : Tree 12 := .close 16 0x9164918381639362863261326430403143214310421032106032927140212130
private theorem box12112_26_gram1058_checked : box12112_26_gram1058.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1056_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1058_run (by decide +kernel)

def box12112_26_gram1056 : Tree 12 := .split 0 0x0 2 3 (97719750826099) box12112_26_gram1057 box12112_26_gram1058
private theorem box12112_26_gram1056_checked : box12112_26_gram1056.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1055_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1056_run box12112_26_gram1056_left_eq box12112_26_gram1056_right_eq box12112_26_gram1057_checked box12112_26_gram1058_checked

private def box12112_26_gram1059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1055_right.bind (run row12112Orientation.signs 13 0x6194648384539182432143109286863286214021428586528132))).map Grid.toRows)
private def box12112_26_gram1059_run0 : Option (Grid 12) := box12112_26_gram1059_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1059_run0_eq : (box12112_26_gram1055_right.bind (run row12112Orientation.signs 13 0x6194648384539182432143109286863286214021428586528132)) = box12112_26_gram1059_run0 := by decide +kernel

private theorem box12112_26_gram1059_run : box12112_26_gram1055_right.bind (run row12112Orientation.signs 13 0x6194648384539182432143109286863286214021428586528132) = box12112_26_gram1059_run0 :=
  box12112_26_gram1059_run0_eq

def box12112_26_gram1059 : Tree 12 := .close 13 0x6194648384539182432143109286863286214021428586528132
private theorem box12112_26_gram1059_checked : box12112_26_gram1059.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1055_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1059_run (by decide +kernel)

def box12112_26_gram1055 : Tree 12 := .split 1 0x6132 2 8 (-84273847033509) box12112_26_gram1056 box12112_26_gram1059
private theorem box12112_26_gram1055_checked : box12112_26_gram1055.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1054_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1055_run box12112_26_gram1055_left_eq box12112_26_gram1055_right_eq box12112_26_gram1056_checked box12112_26_gram1059_checked

private def box12112_26_gram1060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1054_right.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_26_gram1060_run0 : Option (Grid 12) := box12112_26_gram1060_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1060_run0_eq : (box12112_26_gram1054_right.bind (run row12112Orientation.signs 1 0x6132)) = box12112_26_gram1060_run0 := by decide +kernel

private theorem box12112_26_gram1060_run : box12112_26_gram1054_right.bind (run row12112Orientation.signs 1 0x6132) = box12112_26_gram1060_run0 :=
  box12112_26_gram1060_run0_eq

private def box12112_26_gram1060_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1060_run0 0 0 2 8 (-84273847033509) false).map Grid.toRows)
private def box12112_26_gram1060_left : Option (Grid 12) := box12112_26_gram1060_leftRows.map Grid.ofRows
private theorem box12112_26_gram1060_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1060_run0 0 0 2 8 (-84273847033509) false = box12112_26_gram1060_left := by decide +kernel

private def box12112_26_gram1060_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1060_run0 0 0 2 8 (-84273847033509) true).map Grid.toRows)
private def box12112_26_gram1060_right : Option (Grid 12) := box12112_26_gram1060_rightRows.map Grid.ofRows
private theorem box12112_26_gram1060_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1060_run0 0 0 2 8 (-84273847033509) true = box12112_26_gram1060_right := by decide +kernel

private theorem box12112_26_gram1061_run : box12112_26_gram1060_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram1060_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram1060_left

private def box12112_26_gram1061_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1060_left 0 0 2 3 (97719750826099) false).map Grid.toRows)
private def box12112_26_gram1061_left : Option (Grid 12) := box12112_26_gram1061_leftRows.map Grid.ofRows
private theorem box12112_26_gram1061_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1060_left 0 0 2 3 (97719750826099) false = box12112_26_gram1061_left := by decide +kernel

private def box12112_26_gram1061_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1060_left 0 0 2 3 (97719750826099) true).map Grid.toRows)
private def box12112_26_gram1061_right : Option (Grid 12) := box12112_26_gram1061_rightRows.map Grid.ofRows
private theorem box12112_26_gram1061_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1060_left 0 0 2 3 (97719750826099) true = box12112_26_gram1061_right := by decide +kernel

private def box12112_26_gram1062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1061_left.bind (run row12112Orientation.signs 13 0x6194648184318621432143109182865281326132927140212130))).map Grid.toRows)
private def box12112_26_gram1062_run0 : Option (Grid 12) := box12112_26_gram1062_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1062_run0_eq : (box12112_26_gram1061_left.bind (run row12112Orientation.signs 13 0x6194648184318621432143109182865281326132927140212130)) = box12112_26_gram1062_run0 := by decide +kernel

private theorem box12112_26_gram1062_run : box12112_26_gram1061_left.bind (run row12112Orientation.signs 13 0x6194648184318621432143109182865281326132927140212130) = box12112_26_gram1062_run0 :=
  box12112_26_gram1062_run0_eq

def box12112_26_gram1062 : Tree 12 := .close 13 0x6194648184318621432143109182865281326132927140212130
private theorem box12112_26_gram1062_checked : box12112_26_gram1062.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1061_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1062_run (by decide +kernel)

private def box12112_26_gram1063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1061_right.bind (run row12112Orientation.signs 17 0x91649183816393626132643040314321402121304310421032106032927140212130))).map Grid.toRows)
private def box12112_26_gram1063_run0 : Option (Grid 12) := box12112_26_gram1063_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1063_run0_eq : (box12112_26_gram1061_right.bind (run row12112Orientation.signs 17 0x91649183816393626132643040314321402121304310421032106032927140212130)) = box12112_26_gram1063_run0 := by decide +kernel

private theorem box12112_26_gram1063_run : box12112_26_gram1061_right.bind (run row12112Orientation.signs 17 0x91649183816393626132643040314321402121304310421032106032927140212130) = box12112_26_gram1063_run0 :=
  box12112_26_gram1063_run0_eq

def box12112_26_gram1063 : Tree 12 := .close 17 0x91649183816393626132643040314321402121304310421032106032927140212130
private theorem box12112_26_gram1063_checked : box12112_26_gram1063.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1061_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1063_run (by decide +kernel)

def box12112_26_gram1061 : Tree 12 := .split 0 0x0 2 3 (97719750826099) box12112_26_gram1062 box12112_26_gram1063
private theorem box12112_26_gram1061_checked : box12112_26_gram1061.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1060_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1061_run box12112_26_gram1061_left_eq box12112_26_gram1061_right_eq box12112_26_gram1062_checked box12112_26_gram1063_checked

private def box12112_26_gram1064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1060_right.bind (run row12112Orientation.signs 13 0x6194918264818431432143109286863286214021428586528132))).map Grid.toRows)
private def box12112_26_gram1064_run0 : Option (Grid 12) := box12112_26_gram1064_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1064_run0_eq : (box12112_26_gram1060_right.bind (run row12112Orientation.signs 13 0x6194918264818431432143109286863286214021428586528132)) = box12112_26_gram1064_run0 := by decide +kernel

private theorem box12112_26_gram1064_run : box12112_26_gram1060_right.bind (run row12112Orientation.signs 13 0x6194918264818431432143109286863286214021428586528132) = box12112_26_gram1064_run0 :=
  box12112_26_gram1064_run0_eq

def box12112_26_gram1064 : Tree 12 := .close 13 0x6194918264818431432143109286863286214021428586528132
private theorem box12112_26_gram1064_checked : box12112_26_gram1064.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1060_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1064_run (by decide +kernel)

def box12112_26_gram1060 : Tree 12 := .split 1 0x6132 2 8 (-84273847033509) box12112_26_gram1061 box12112_26_gram1064
private theorem box12112_26_gram1060_checked : box12112_26_gram1060.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1054_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1060_run box12112_26_gram1060_left_eq box12112_26_gram1060_right_eq box12112_26_gram1061_checked box12112_26_gram1064_checked

def box12112_26_gram1054 : Tree 12 := .split 1 0x4285 3 6 (31898843939491) box12112_26_gram1055 box12112_26_gram1060
private theorem box12112_26_gram1054_checked : box12112_26_gram1054.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1042_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1054_run box12112_26_gram1054_left_eq box12112_26_gram1054_right_eq box12112_26_gram1055_checked box12112_26_gram1060_checked

def box12112_26_gram1042 : Tree 12 := .split 2 0x51626132 2 8 (-95592158019745) box12112_26_gram1043 box12112_26_gram1054
private theorem box12112_26_gram1042_checked : box12112_26_gram1042.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1041_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1042_run box12112_26_gram1042_left_eq box12112_26_gram1042_right_eq box12112_26_gram1043_checked box12112_26_gram1054_checked

private def box12112_26_gram1065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1041_right.bind (run row12112Orientation.signs 10 0x4251916393625132927151205062653261326032))).map Grid.toRows)
private def box12112_26_gram1065_run0 : Option (Grid 12) := box12112_26_gram1065_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1065_run0_eq : (box12112_26_gram1041_right.bind (run row12112Orientation.signs 10 0x4251916393625132927151205062653261326032)) = box12112_26_gram1065_run0 := by decide +kernel

private theorem box12112_26_gram1065_run : box12112_26_gram1041_right.bind (run row12112Orientation.signs 10 0x4251916393625132927151205062653261326032) = box12112_26_gram1065_run0 :=
  box12112_26_gram1065_run0_eq

private def box12112_26_gram1065_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1065_run0 0 0 2 8 (-95592158019745) false).map Grid.toRows)
private def box12112_26_gram1065_left : Option (Grid 12) := box12112_26_gram1065_leftRows.map Grid.ofRows
private theorem box12112_26_gram1065_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1065_run0 0 0 2 8 (-95592158019745) false = box12112_26_gram1065_left := by decide +kernel

private def box12112_26_gram1065_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1065_run0 0 0 2 8 (-95592158019745) true).map Grid.toRows)
private def box12112_26_gram1065_right : Option (Grid 12) := box12112_26_gram1065_rightRows.map Grid.ofRows
private theorem box12112_26_gram1065_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1065_run0 0 0 2 8 (-95592158019745) true = box12112_26_gram1065_right := by decide +kernel

private def box12112_26_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1065_left.bind (run row12112Orientation.signs 4 0x9271752172838132))).map Grid.toRows)
private def box12112_26_gram1066_run0 : Option (Grid 12) := box12112_26_gram1066_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1066_run0_eq : (box12112_26_gram1065_left.bind (run row12112Orientation.signs 4 0x9271752172838132)) = box12112_26_gram1066_run0 := by decide +kernel

private theorem box12112_26_gram1066_run : box12112_26_gram1065_left.bind (run row12112Orientation.signs 4 0x9271752172838132) = box12112_26_gram1066_run0 :=
  box12112_26_gram1066_run0_eq

private def box12112_26_gram1066_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1066_run0 0 0 3 6 (55482367131839) false).map Grid.toRows)
private def box12112_26_gram1066_left : Option (Grid 12) := box12112_26_gram1066_leftRows.map Grid.ofRows
private theorem box12112_26_gram1066_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1066_run0 0 0 3 6 (55482367131839) false = box12112_26_gram1066_left := by decide +kernel

private def box12112_26_gram1066_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1066_run0 0 0 3 6 (55482367131839) true).map Grid.toRows)
private def box12112_26_gram1066_right : Option (Grid 12) := box12112_26_gram1066_rightRows.map Grid.ofRows
private theorem box12112_26_gram1066_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1066_run0 0 0 3 6 (55482367131839) true = box12112_26_gram1066_right := by decide +kernel

private def box12112_26_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1066_left.bind (run row12112Orientation.signs 11 0x86909071706376839183867393629062863261326032))).map Grid.toRows)
private def box12112_26_gram1067_run0 : Option (Grid 12) := box12112_26_gram1067_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1067_run0_eq : (box12112_26_gram1066_left.bind (run row12112Orientation.signs 11 0x86909071706376839183867393629062863261326032)) = box12112_26_gram1067_run0 := by decide +kernel

private theorem box12112_26_gram1067_run : box12112_26_gram1066_left.bind (run row12112Orientation.signs 11 0x86909071706376839183867393629062863261326032) = box12112_26_gram1067_run0 :=
  box12112_26_gram1067_run0_eq

private def box12112_26_gram1067_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1067_run0 0 0 2 8 (-106910469005981) false).map Grid.toRows)
private def box12112_26_gram1067_left : Option (Grid 12) := box12112_26_gram1067_leftRows.map Grid.ofRows
private theorem box12112_26_gram1067_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1067_run0 0 0 2 8 (-106910469005981) false = box12112_26_gram1067_left := by decide +kernel

private def box12112_26_gram1067_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1067_run0 0 0 2 8 (-106910469005981) true).map Grid.toRows)
private def box12112_26_gram1067_right : Option (Grid 12) := box12112_26_gram1067_rightRows.map Grid.ofRows
private theorem box12112_26_gram1067_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1067_run0 0 0 2 8 (-106910469005981) true = box12112_26_gram1067_right := by decide +kernel

private def box12112_26_gram1068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1067_left.bind (run row12112Orientation.signs 14 0x81968193918386929382936292719286728572839183718386328132))).map Grid.toRows)
private def box12112_26_gram1068_run0 : Option (Grid 12) := box12112_26_gram1068_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1068_run0_eq : (box12112_26_gram1067_left.bind (run row12112Orientation.signs 14 0x81968193918386929382936292719286728572839183718386328132)) = box12112_26_gram1068_run0 := by decide +kernel

private theorem box12112_26_gram1068_run : box12112_26_gram1067_left.bind (run row12112Orientation.signs 14 0x81968193918386929382936292719286728572839183718386328132) = box12112_26_gram1068_run0 :=
  box12112_26_gram1068_run0_eq

def box12112_26_gram1068 : Tree 12 := .close 14 0x81968193918386929382936292719286728572839183718386328132
private theorem box12112_26_gram1068_checked : box12112_26_gram1068.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1067_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1068_run (by decide +kernel)

private theorem box12112_26_gram1069_run : box12112_26_gram1067_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram1067_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram1067_right

private def box12112_26_gram1069_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1067_right 0 0 2 3 (97719750826099) false).map Grid.toRows)
private def box12112_26_gram1069_left : Option (Grid 12) := box12112_26_gram1069_leftRows.map Grid.ofRows
private theorem box12112_26_gram1069_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1067_right 0 0 2 3 (97719750826099) false = box12112_26_gram1069_left := by decide +kernel

private def box12112_26_gram1069_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1067_right 0 0 2 3 (97719750826099) true).map Grid.toRows)
private def box12112_26_gram1069_right : Option (Grid 12) := box12112_26_gram1069_rightRows.map Grid.ofRows
private theorem box12112_26_gram1069_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1067_right 0 0 2 3 (97719750826099) true = box12112_26_gram1069_right := by decide +kernel

private def box12112_26_gram1070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1069_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191839362))).map Grid.toRows)
private def box12112_26_gram1070_run0 : Option (Grid 12) := box12112_26_gram1070_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1070_run0_eq : (box12112_26_gram1069_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191839362)) = box12112_26_gram1070_run0 := by decide +kernel

private theorem box12112_26_gram1070_run : box12112_26_gram1069_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191839362) = box12112_26_gram1070_run0 :=
  box12112_26_gram1070_run0_eq

def box12112_26_gram1070 : Tree 12 := .close 7 0x6194643040314321439191839362
private theorem box12112_26_gram1070_checked : box12112_26_gram1070.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1069_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1070_run (by decide +kernel)

private def box12112_26_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1069_right.bind (run row12112Orientation.signs 8 0x61946430403143214310425340212130))).map Grid.toRows)
private def box12112_26_gram1071_run0 : Option (Grid 12) := box12112_26_gram1071_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1071_run0_eq : (box12112_26_gram1069_right.bind (run row12112Orientation.signs 8 0x61946430403143214310425340212130)) = box12112_26_gram1071_run0 := by decide +kernel

private theorem box12112_26_gram1071_run : box12112_26_gram1069_right.bind (run row12112Orientation.signs 8 0x61946430403143214310425340212130) = box12112_26_gram1071_run0 :=
  box12112_26_gram1071_run0_eq

def box12112_26_gram1071 : Tree 12 := .close 8 0x61946430403143214310425340212130
private theorem box12112_26_gram1071_checked : box12112_26_gram1071.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1069_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1071_run (by decide +kernel)

def box12112_26_gram1069 : Tree 12 := .split 0 0x0 2 3 (97719750826099) box12112_26_gram1070 box12112_26_gram1071
private theorem box12112_26_gram1069_checked : box12112_26_gram1069.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1067_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1069_run box12112_26_gram1069_left_eq box12112_26_gram1069_right_eq box12112_26_gram1070_checked box12112_26_gram1071_checked

def box12112_26_gram1067 : Tree 12 := .split 11 0x86909071706376839183867393629062863261326032 2 8 (-106910469005981) box12112_26_gram1068 box12112_26_gram1069
private theorem box12112_26_gram1067_checked : box12112_26_gram1067.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1066_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1067_run box12112_26_gram1067_left_eq box12112_26_gram1067_right_eq box12112_26_gram1068_checked box12112_26_gram1069_checked

private def box12112_26_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1066_right.bind (run row12112Orientation.signs 6 0x421040314391936291626132))).map Grid.toRows)
private def box12112_26_gram1072_run0 : Option (Grid 12) := box12112_26_gram1072_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1072_run0_eq : (box12112_26_gram1066_right.bind (run row12112Orientation.signs 6 0x421040314391936291626132)) = box12112_26_gram1072_run0 := by decide +kernel

private theorem box12112_26_gram1072_run : box12112_26_gram1066_right.bind (run row12112Orientation.signs 6 0x421040314391936291626132) = box12112_26_gram1072_run0 :=
  box12112_26_gram1072_run0_eq

private def box12112_26_gram1072_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1072_run0 0 0 2 8 (-106910469005981) false).map Grid.toRows)
private def box12112_26_gram1072_left : Option (Grid 12) := box12112_26_gram1072_leftRows.map Grid.ofRows
private theorem box12112_26_gram1072_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1072_run0 0 0 2 8 (-106910469005981) false = box12112_26_gram1072_left := by decide +kernel

private def box12112_26_gram1072_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1072_run0 0 0 2 8 (-106910469005981) true).map Grid.toRows)
private def box12112_26_gram1072_right : Option (Grid 12) := box12112_26_gram1072_rightRows.map Grid.ofRows
private theorem box12112_26_gram1072_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1072_run0 0 0 2 8 (-106910469005981) true = box12112_26_gram1072_right := by decide +kernel

private def box12112_26_gram1073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1072_left.bind (run row12112Orientation.signs 9 0x632161946430406340314321439191838132))).map Grid.toRows)
private def box12112_26_gram1073_run0 : Option (Grid 12) := box12112_26_gram1073_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1073_run0_eq : (box12112_26_gram1072_left.bind (run row12112Orientation.signs 9 0x632161946430406340314321439191838132)) = box12112_26_gram1073_run0 := by decide +kernel

private theorem box12112_26_gram1073_run : box12112_26_gram1072_left.bind (run row12112Orientation.signs 9 0x632161946430406340314321439191838132) = box12112_26_gram1073_run0 :=
  box12112_26_gram1073_run0_eq

def box12112_26_gram1073 : Tree 12 := .close 9 0x632161946430406340314321439191838132
private theorem box12112_26_gram1073_checked : box12112_26_gram1073.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1072_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1073_run (by decide +kernel)

private theorem box12112_26_gram1074_run : box12112_26_gram1072_right.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram1072_right :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram1072_right

private def box12112_26_gram1074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1072_right 0 0 2 3 (97719750826099) false).map Grid.toRows)
private def box12112_26_gram1074_left : Option (Grid 12) := box12112_26_gram1074_leftRows.map Grid.ofRows
private theorem box12112_26_gram1074_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1072_right 0 0 2 3 (97719750826099) false = box12112_26_gram1074_left := by decide +kernel

private def box12112_26_gram1074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1072_right 0 0 2 3 (97719750826099) true).map Grid.toRows)
private def box12112_26_gram1074_right : Option (Grid 12) := box12112_26_gram1074_rightRows.map Grid.ofRows
private theorem box12112_26_gram1074_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1072_right 0 0 2 3 (97719750826099) true = box12112_26_gram1074_right := by decide +kernel

private def box12112_26_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1074_left.bind (run row12112Orientation.signs 9 0x619464304031432143104210603240212130))).map Grid.toRows)
private def box12112_26_gram1075_run0 : Option (Grid 12) := box12112_26_gram1075_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1075_run0_eq : (box12112_26_gram1074_left.bind (run row12112Orientation.signs 9 0x619464304031432143104210603240212130)) = box12112_26_gram1075_run0 := by decide +kernel

private theorem box12112_26_gram1075_run : box12112_26_gram1074_left.bind (run row12112Orientation.signs 9 0x619464304031432143104210603240212130) = box12112_26_gram1075_run0 :=
  box12112_26_gram1075_run0_eq

def box12112_26_gram1075 : Tree 12 := .close 9 0x619464304031432143104210603240212130
private theorem box12112_26_gram1075_checked : box12112_26_gram1075.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1074_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1075_run (by decide +kernel)

private def box12112_26_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1074_right.bind (run row12112Orientation.signs 8 0x61946132643040314321431040212130))).map Grid.toRows)
private def box12112_26_gram1076_run0 : Option (Grid 12) := box12112_26_gram1076_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1076_run0_eq : (box12112_26_gram1074_right.bind (run row12112Orientation.signs 8 0x61946132643040314321431040212130)) = box12112_26_gram1076_run0 := by decide +kernel

private theorem box12112_26_gram1076_run : box12112_26_gram1074_right.bind (run row12112Orientation.signs 8 0x61946132643040314321431040212130) = box12112_26_gram1076_run0 :=
  box12112_26_gram1076_run0_eq

def box12112_26_gram1076 : Tree 12 := .close 8 0x61946132643040314321431040212130
private theorem box12112_26_gram1076_checked : box12112_26_gram1076.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1074_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1076_run (by decide +kernel)

def box12112_26_gram1074 : Tree 12 := .split 0 0x0 2 3 (97719750826099) box12112_26_gram1075 box12112_26_gram1076
private theorem box12112_26_gram1074_checked : box12112_26_gram1074.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1072_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1074_run box12112_26_gram1074_left_eq box12112_26_gram1074_right_eq box12112_26_gram1075_checked box12112_26_gram1076_checked

def box12112_26_gram1072 : Tree 12 := .split 6 0x421040314391936291626132 2 8 (-106910469005981) box12112_26_gram1073 box12112_26_gram1074
private theorem box12112_26_gram1072_checked : box12112_26_gram1072.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1066_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1072_run box12112_26_gram1072_left_eq box12112_26_gram1072_right_eq box12112_26_gram1073_checked box12112_26_gram1074_checked

def box12112_26_gram1066 : Tree 12 := .split 4 0x9271752172838132 3 6 (55482367131839) box12112_26_gram1067 box12112_26_gram1072
private theorem box12112_26_gram1066_checked : box12112_26_gram1066.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1065_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1066_run box12112_26_gram1066_left_eq box12112_26_gram1066_right_eq box12112_26_gram1067_checked box12112_26_gram1072_checked

private def box12112_26_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1065_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_26_gram1077_run0 : Option (Grid 12) := box12112_26_gram1077_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1077_run0_eq : (box12112_26_gram1065_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_26_gram1077_run0 := by decide +kernel

private theorem box12112_26_gram1077_run : box12112_26_gram1065_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_26_gram1077_run0 :=
  box12112_26_gram1077_run0_eq

private def box12112_26_gram1077_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1077_run0 0 0 3 6 (55482367131839) false).map Grid.toRows)
private def box12112_26_gram1077_left : Option (Grid 12) := box12112_26_gram1077_leftRows.map Grid.ofRows
private theorem box12112_26_gram1077_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1077_run0 0 0 3 6 (55482367131839) false = box12112_26_gram1077_left := by decide +kernel

private def box12112_26_gram1077_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1077_run0 0 0 3 6 (55482367131839) true).map Grid.toRows)
private def box12112_26_gram1077_right : Option (Grid 12) := box12112_26_gram1077_rightRows.map Grid.ofRows
private theorem box12112_26_gram1077_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1077_run0 0 0 3 6 (55482367131839) true = box12112_26_gram1077_right := by decide +kernel

private theorem box12112_26_gram1078_run : box12112_26_gram1077_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram1077_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram1077_left

private def box12112_26_gram1078_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1077_left 0 0 2 8 (-84273847033509) false).map Grid.toRows)
private def box12112_26_gram1078_left : Option (Grid 12) := box12112_26_gram1078_leftRows.map Grid.ofRows
private theorem box12112_26_gram1078_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1077_left 0 0 2 8 (-84273847033509) false = box12112_26_gram1078_left := by decide +kernel

private def box12112_26_gram1078_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1077_left 0 0 2 8 (-84273847033509) true).map Grid.toRows)
private def box12112_26_gram1078_right : Option (Grid 12) := box12112_26_gram1078_rightRows.map Grid.ofRows
private theorem box12112_26_gram1078_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1077_left 0 0 2 8 (-84273847033509) true = box12112_26_gram1078_right := by decide +kernel

private theorem box12112_26_gram1079_run : box12112_26_gram1078_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram1078_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram1078_left

private def box12112_26_gram1079_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1078_left 0 0 2 3 (97719750826099) false).map Grid.toRows)
private def box12112_26_gram1079_left : Option (Grid 12) := box12112_26_gram1079_leftRows.map Grid.ofRows
private theorem box12112_26_gram1079_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1078_left 0 0 2 3 (97719750826099) false = box12112_26_gram1079_left := by decide +kernel

private def box12112_26_gram1079_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1078_left 0 0 2 3 (97719750826099) true).map Grid.toRows)
private def box12112_26_gram1079_right : Option (Grid 12) := box12112_26_gram1079_rightRows.map Grid.ofRows
private theorem box12112_26_gram1079_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1078_left 0 0 2 3 (97719750826099) true = box12112_26_gram1079_right := by decide +kernel

private def box12112_26_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1079_left.bind (run row12112Orientation.signs 12 0x619464818431862143214310916286528132613240212130))).map Grid.toRows)
private def box12112_26_gram1080_run0 : Option (Grid 12) := box12112_26_gram1080_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1080_run0_eq : (box12112_26_gram1079_left.bind (run row12112Orientation.signs 12 0x619464818431862143214310916286528132613240212130)) = box12112_26_gram1080_run0 := by decide +kernel

private theorem box12112_26_gram1080_run : box12112_26_gram1079_left.bind (run row12112Orientation.signs 12 0x619464818431862143214310916286528132613240212130) = box12112_26_gram1080_run0 :=
  box12112_26_gram1080_run0_eq

def box12112_26_gram1080 : Tree 12 := .close 12 0x619464818431862143214310916286528132613240212130
private theorem box12112_26_gram1080_checked : box12112_26_gram1080.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1079_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1080_run (by decide +kernel)

private def box12112_26_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1079_right.bind (run row12112Orientation.signs 10 0x6194916261326430321040314321431040212130))).map Grid.toRows)
private def box12112_26_gram1081_run0 : Option (Grid 12) := box12112_26_gram1081_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1081_run0_eq : (box12112_26_gram1079_right.bind (run row12112Orientation.signs 10 0x6194916261326430321040314321431040212130)) = box12112_26_gram1081_run0 := by decide +kernel

private theorem box12112_26_gram1081_run : box12112_26_gram1079_right.bind (run row12112Orientation.signs 10 0x6194916261326430321040314321431040212130) = box12112_26_gram1081_run0 :=
  box12112_26_gram1081_run0_eq

def box12112_26_gram1081 : Tree 12 := .close 10 0x6194916261326430321040314321431040212130
private theorem box12112_26_gram1081_checked : box12112_26_gram1081.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1079_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1081_run (by decide +kernel)

def box12112_26_gram1079 : Tree 12 := .split 0 0x0 2 3 (97719750826099) box12112_26_gram1080 box12112_26_gram1081
private theorem box12112_26_gram1079_checked : box12112_26_gram1079.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1078_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1079_run box12112_26_gram1079_left_eq box12112_26_gram1079_right_eq box12112_26_gram1080_checked box12112_26_gram1081_checked

private def box12112_26_gram1082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1078_right.bind (run row12112Orientation.signs 25 0x1043408284624362845264324281408142518431432143105496958681638063618286324021862042855182865281328032))).map Grid.toRows)
private def box12112_26_gram1082_run0 : Option (Grid 12) := box12112_26_gram1082_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1082_run0_eq : (box12112_26_gram1078_right.bind (run row12112Orientation.signs 25 0x1043408284624362845264324281408142518431432143105496958681638063618286324021862042855182865281328032)) = box12112_26_gram1082_run0 := by decide +kernel

private theorem box12112_26_gram1082_run : box12112_26_gram1078_right.bind (run row12112Orientation.signs 25 0x1043408284624362845264324281408142518431432143105496958681638063618286324021862042855182865281328032) = box12112_26_gram1082_run0 :=
  box12112_26_gram1082_run0_eq

def box12112_26_gram1082 : Tree 12 := .close 25 0x1043408284624362845264324281408142518431432143105496958681638063618286324021862042855182865281328032
private theorem box12112_26_gram1082_checked : box12112_26_gram1082.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1078_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1082_run (by decide +kernel)

def box12112_26_gram1078 : Tree 12 := .split 0 0x0 2 8 (-84273847033509) box12112_26_gram1079 box12112_26_gram1082
private theorem box12112_26_gram1078_checked : box12112_26_gram1078.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1077_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1078_run box12112_26_gram1078_left_eq box12112_26_gram1078_right_eq box12112_26_gram1079_checked box12112_26_gram1082_checked

private def box12112_26_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1077_right.bind (run row12112Orientation.signs 11 0x40314391936292717263916292717683916265326132))).map Grid.toRows)
private def box12112_26_gram1083_run0 : Option (Grid 12) := box12112_26_gram1083_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1083_run0_eq : (box12112_26_gram1077_right.bind (run row12112Orientation.signs 11 0x40314391936292717263916292717683916265326132)) = box12112_26_gram1083_run0 := by decide +kernel

private theorem box12112_26_gram1083_run : box12112_26_gram1077_right.bind (run row12112Orientation.signs 11 0x40314391936292717263916292717683916265326132) = box12112_26_gram1083_run0 :=
  box12112_26_gram1083_run0_eq

private def box12112_26_gram1083_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1083_run0 0 0 2 8 (-84273847033509) false).map Grid.toRows)
private def box12112_26_gram1083_left : Option (Grid 12) := box12112_26_gram1083_leftRows.map Grid.ofRows
private theorem box12112_26_gram1083_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1083_run0 0 0 2 8 (-84273847033509) false = box12112_26_gram1083_left := by decide +kernel

private def box12112_26_gram1083_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1083_run0 0 0 2 8 (-84273847033509) true).map Grid.toRows)
private def box12112_26_gram1083_right : Option (Grid 12) := box12112_26_gram1083_rightRows.map Grid.ofRows
private theorem box12112_26_gram1083_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1083_run0 0 0 2 8 (-84273847033509) true = box12112_26_gram1083_right := by decide +kernel

private theorem box12112_26_gram1084_run : box12112_26_gram1083_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram1083_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram1083_left

private def box12112_26_gram1084_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1083_left 0 0 2 3 (97719750826099) false).map Grid.toRows)
private def box12112_26_gram1084_left : Option (Grid 12) := box12112_26_gram1084_leftRows.map Grid.ofRows
private theorem box12112_26_gram1084_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1083_left 0 0 2 3 (97719750826099) false = box12112_26_gram1084_left := by decide +kernel

private def box12112_26_gram1084_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1083_left 0 0 2 3 (97719750826099) true).map Grid.toRows)
private def box12112_26_gram1084_right : Option (Grid 12) := box12112_26_gram1084_rightRows.map Grid.ofRows
private theorem box12112_26_gram1084_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1083_left 0 0 2 3 (97719750826099) true = box12112_26_gram1084_right := by decide +kernel

private def box12112_26_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1084_left.bind (run row12112Orientation.signs 21 0x615451435482846243626532648142818431432143104210816353825182865265328132613240212130))).map Grid.toRows)
private def box12112_26_gram1085_run0 : Option (Grid 12) := box12112_26_gram1085_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1085_run0_eq : (box12112_26_gram1084_left.bind (run row12112Orientation.signs 21 0x615451435482846243626532648142818431432143104210816353825182865265328132613240212130)) = box12112_26_gram1085_run0 := by decide +kernel

private theorem box12112_26_gram1085_run : box12112_26_gram1084_left.bind (run row12112Orientation.signs 21 0x615451435482846243626532648142818431432143104210816353825182865265328132613240212130) = box12112_26_gram1085_run0 :=
  box12112_26_gram1085_run0_eq

def box12112_26_gram1085 : Tree 12 := .close 21 0x615451435482846243626532648142818431432143104210816353825182865265328132613240212130
private theorem box12112_26_gram1085_checked : box12112_26_gram1085.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1084_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1085_run (by decide +kernel)

private def box12112_26_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1084_right.bind (run row12112Orientation.signs 8 0x61946132643040314321431040212130))).map Grid.toRows)
private def box12112_26_gram1086_run0 : Option (Grid 12) := box12112_26_gram1086_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1086_run0_eq : (box12112_26_gram1084_right.bind (run row12112Orientation.signs 8 0x61946132643040314321431040212130)) = box12112_26_gram1086_run0 := by decide +kernel

private theorem box12112_26_gram1086_run : box12112_26_gram1084_right.bind (run row12112Orientation.signs 8 0x61946132643040314321431040212130) = box12112_26_gram1086_run0 :=
  box12112_26_gram1086_run0_eq

def box12112_26_gram1086 : Tree 12 := .close 8 0x61946132643040314321431040212130
private theorem box12112_26_gram1086_checked : box12112_26_gram1086.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1084_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1086_run (by decide +kernel)

def box12112_26_gram1084 : Tree 12 := .split 0 0x0 2 3 (97719750826099) box12112_26_gram1085 box12112_26_gram1086
private theorem box12112_26_gram1084_checked : box12112_26_gram1084.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1083_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1084_run box12112_26_gram1084_left_eq box12112_26_gram1084_right_eq box12112_26_gram1085_checked box12112_26_gram1086_checked

private def box12112_26_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1083_right.bind (run row12112Orientation.signs 16 0x8462845242818471742174204285728371838163706361826082865281328032))).map Grid.toRows)
private def box12112_26_gram1087_run0 : Option (Grid 12) := box12112_26_gram1087_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1087_run0_eq : (box12112_26_gram1083_right.bind (run row12112Orientation.signs 16 0x8462845242818471742174204285728371838163706361826082865281328032)) = box12112_26_gram1087_run0 := by decide +kernel

private theorem box12112_26_gram1087_run : box12112_26_gram1083_right.bind (run row12112Orientation.signs 16 0x8462845242818471742174204285728371838163706361826082865281328032) = box12112_26_gram1087_run0 :=
  box12112_26_gram1087_run0_eq

def box12112_26_gram1087 : Tree 12 := .close 16 0x8462845242818471742174204285728371838163706361826082865281328032
private theorem box12112_26_gram1087_checked : box12112_26_gram1087.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1083_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1087_run (by decide +kernel)

def box12112_26_gram1083 : Tree 12 := .split 11 0x40314391936292717263916292717683916265326132 2 8 (-84273847033509) box12112_26_gram1084 box12112_26_gram1087
private theorem box12112_26_gram1083_checked : box12112_26_gram1083.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1077_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1083_run box12112_26_gram1083_left_eq box12112_26_gram1083_right_eq box12112_26_gram1084_checked box12112_26_gram1087_checked

def box12112_26_gram1077 : Tree 12 := .split 1 0x4285 3 6 (55482367131839) box12112_26_gram1078 box12112_26_gram1083
private theorem box12112_26_gram1077_checked : box12112_26_gram1077.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1065_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1077_run box12112_26_gram1077_left_eq box12112_26_gram1077_right_eq box12112_26_gram1078_checked box12112_26_gram1083_checked

def box12112_26_gram1065 : Tree 12 := .split 10 0x4251916393625132927151205062653261326032 2 8 (-95592158019745) box12112_26_gram1066 box12112_26_gram1077
private theorem box12112_26_gram1065_checked : box12112_26_gram1065.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1041_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1065_run box12112_26_gram1065_left_eq box12112_26_gram1065_right_eq box12112_26_gram1066_checked box12112_26_gram1077_checked

def box12112_26_gram1041 : Tree 12 := .split 1 0x7283 3 6 (43690605535665) box12112_26_gram1042 box12112_26_gram1065
private theorem box12112_26_gram1041_checked : box12112_26_gram1041.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1040_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1041_run box12112_26_gram1041_left_eq box12112_26_gram1041_right_eq box12112_26_gram1042_checked box12112_26_gram1065_checked

private def box12112_26_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1040_right.bind (run row12112Orientation.signs 8 0x84318421432142858163618286528132))).map Grid.toRows)
private def box12112_26_gram1088_run0 : Option (Grid 12) := box12112_26_gram1088_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1088_run0_eq : (box12112_26_gram1040_right.bind (run row12112Orientation.signs 8 0x84318421432142858163618286528132)) = box12112_26_gram1088_run0 := by decide +kernel

private theorem box12112_26_gram1088_run : box12112_26_gram1040_right.bind (run row12112Orientation.signs 8 0x84318421432142858163618286528132) = box12112_26_gram1088_run0 :=
  box12112_26_gram1088_run0_eq

def box12112_26_gram1088 : Tree 12 := .close 8 0x84318421432142858163618286528132
private theorem box12112_26_gram1088_checked : box12112_26_gram1088.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1040_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1088_run (by decide +kernel)

def box12112_26_gram1040 : Tree 12 := .split 1 0x6532 2 8 (-72955536047273) box12112_26_gram1041 box12112_26_gram1088
private theorem box12112_26_gram1040_checked : box12112_26_gram1040.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1039_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1040_run box12112_26_gram1040_left_eq box12112_26_gram1040_right_eq box12112_26_gram1041_checked box12112_26_gram1088_checked

private def box12112_26_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1039_right.bind (run row12112Orientation.signs 4 0x7683867376326032))).map Grid.toRows)
private def box12112_26_gram1089_run0 : Option (Grid 12) := box12112_26_gram1089_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1089_run0_eq : (box12112_26_gram1039_right.bind (run row12112Orientation.signs 4 0x7683867376326032)) = box12112_26_gram1089_run0 := by decide +kernel

private theorem box12112_26_gram1089_run : box12112_26_gram1039_right.bind (run row12112Orientation.signs 4 0x7683867376326032) = box12112_26_gram1089_run0 :=
  box12112_26_gram1089_run0_eq

private def box12112_26_gram1089_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1089_run0 0 0 2 8 (-72955536047273) false).map Grid.toRows)
private def box12112_26_gram1089_left : Option (Grid 12) := box12112_26_gram1089_leftRows.map Grid.ofRows
private theorem box12112_26_gram1089_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1089_run0 0 0 2 8 (-72955536047273) false = box12112_26_gram1089_left := by decide +kernel

private def box12112_26_gram1089_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1089_run0 0 0 2 8 (-72955536047273) true).map Grid.toRows)
private def box12112_26_gram1089_right : Option (Grid 12) := box12112_26_gram1089_rightRows.map Grid.ofRows
private theorem box12112_26_gram1089_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1089_run0 0 0 2 8 (-72955536047273) true = box12112_26_gram1089_right := by decide +kernel

private def box12112_26_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1089_left.bind (run row12112Orientation.signs 3 0x927172836582))).map Grid.toRows)
private def box12112_26_gram1090_run0 : Option (Grid 12) := box12112_26_gram1090_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1090_run0_eq : (box12112_26_gram1089_left.bind (run row12112Orientation.signs 3 0x927172836582)) = box12112_26_gram1090_run0 := by decide +kernel

private theorem box12112_26_gram1090_run : box12112_26_gram1089_left.bind (run row12112Orientation.signs 3 0x927172836582) = box12112_26_gram1090_run0 :=
  box12112_26_gram1090_run0_eq

private def box12112_26_gram1090_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1090_run0 0 0 3 6 (90857651920362) false).map Grid.toRows)
private def box12112_26_gram1090_left : Option (Grid 12) := box12112_26_gram1090_leftRows.map Grid.ofRows
private theorem box12112_26_gram1090_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1090_run0 0 0 3 6 (90857651920362) false = box12112_26_gram1090_left := by decide +kernel

private def box12112_26_gram1090_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1090_run0 0 0 3 6 (90857651920362) true).map Grid.toRows)
private def box12112_26_gram1090_right : Option (Grid 12) := box12112_26_gram1090_rightRows.map Grid.ofRows
private theorem box12112_26_gram1090_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1090_run0 0 0 3 6 (90857651920362) true = box12112_26_gram1090_right := by decide +kernel

private def box12112_26_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1090_left.bind (run row12112Orientation.signs 18 0x4210403143919362927191629271425172635132b120512076839163b063506365326132))).map Grid.toRows)
private def box12112_26_gram1091_run0 : Option (Grid 12) := box12112_26_gram1091_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1091_run0_eq : (box12112_26_gram1090_left.bind (run row12112Orientation.signs 18 0x4210403143919362927191629271425172635132b120512076839163b063506365326132)) = box12112_26_gram1091_run0 := by decide +kernel

private theorem box12112_26_gram1091_run : box12112_26_gram1090_left.bind (run row12112Orientation.signs 18 0x4210403143919362927191629271425172635132b120512076839163b063506365326132) = box12112_26_gram1091_run0 :=
  box12112_26_gram1091_run0_eq

private def box12112_26_gram1091_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1091_run0 0 0 2 8 (-95592158019745) false).map Grid.toRows)
private def box12112_26_gram1091_left : Option (Grid 12) := box12112_26_gram1091_leftRows.map Grid.ofRows
private theorem box12112_26_gram1091_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1091_run0 0 0 2 8 (-95592158019745) false = box12112_26_gram1091_left := by decide +kernel

private def box12112_26_gram1091_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1091_run0 0 0 2 8 (-95592158019745) true).map Grid.toRows)
private def box12112_26_gram1091_right : Option (Grid 12) := box12112_26_gram1091_rightRows.map Grid.ofRows
private theorem box12112_26_gram1091_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1091_run0 0 0 2 8 (-95592158019745) true = box12112_26_gram1091_right := by decide +kernel

private theorem box12112_26_gram1092_run : box12112_26_gram1091_left.bind (run row12112Orientation.signs 0 0x0) = box12112_26_gram1091_left :=
  run_from_zero row12112Orientation.signs 0 box12112_26_gram1091_left

private def box12112_26_gram1092_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1091_left 0 0 3 6 (79065890324188) false).map Grid.toRows)
private def box12112_26_gram1092_left : Option (Grid 12) := box12112_26_gram1092_leftRows.map Grid.ofRows
private theorem box12112_26_gram1092_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1091_left 0 0 3 6 (79065890324188) false = box12112_26_gram1092_left := by decide +kernel

private def box12112_26_gram1092_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1091_left 0 0 3 6 (79065890324188) true).map Grid.toRows)
private def box12112_26_gram1092_right : Option (Grid 12) := box12112_26_gram1092_rightRows.map Grid.ofRows
private theorem box12112_26_gram1092_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1091_left 0 0 3 6 (79065890324188) true = box12112_26_gram1092_right := by decide +kernel

private def box12112_26_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1092_left.bind (run row12112Orientation.signs 20 0x60316321619464324261432164304230619442634031432164304230403143214391916261326032))).map Grid.toRows)
private def box12112_26_gram1093_run0 : Option (Grid 12) := box12112_26_gram1093_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1093_run0_eq : (box12112_26_gram1092_left.bind (run row12112Orientation.signs 20 0x60316321619464324261432164304230619442634031432164304230403143214391916261326032)) = box12112_26_gram1093_run0 := by decide +kernel

private theorem box12112_26_gram1093_run : box12112_26_gram1092_left.bind (run row12112Orientation.signs 20 0x60316321619464324261432164304230619442634031432164304230403143214391916261326032) = box12112_26_gram1093_run0 :=
  box12112_26_gram1093_run0_eq

def box12112_26_gram1093 : Tree 12 := .close 20 0x60316321619464324261432164304230619442634031432164304230403143214391916261326032
private theorem box12112_26_gram1093_checked : box12112_26_gram1093.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1092_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1093_run (by decide +kernel)

private def box12112_26_gram1094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1092_right.bind (run row12112Orientation.signs 32 0x71b2b142b432b2614261432164304230b387b1a46194b873b342a142b43240314321643042304296b2634063b1724031432164304230b3877285b863403175214321b26372634391b387a1947683b863916261326032))).map Grid.toRows)
private def box12112_26_gram1094_run0 : Option (Grid 12) := box12112_26_gram1094_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1094_run0_eq : (box12112_26_gram1092_right.bind (run row12112Orientation.signs 32 0x71b2b142b432b2614261432164304230b387b1a46194b873b342a142b43240314321643042304296b2634063b1724031432164304230b3877285b863403175214321b26372634391b387a1947683b863916261326032)) = box12112_26_gram1094_run0 := by decide +kernel

private def box12112_26_gram1094_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1094_run0.bind (run row12112Orientation.signs 11 0x71b2b142b432b2614261432164304230b387b1a46194))).map Grid.toRows)
private def box12112_26_gram1094_run32 : Option (Grid 12) := box12112_26_gram1094_run32Rows.map Grid.ofRows
private theorem box12112_26_gram1094_run32_eq : (box12112_26_gram1094_run0.bind (run row12112Orientation.signs 11 0x71b2b142b432b2614261432164304230b387b1a46194)) = box12112_26_gram1094_run32 := by decide +kernel

private theorem box12112_26_gram1094_run : box12112_26_gram1092_right.bind (run row12112Orientation.signs 43 0x71b2b142b432b2614261432164304230b387b1a46194b873b342a142b43240314321643042304296b2634063b1724031432164304230b3877285b863403175214321b26372634391b387a1947683b863916261326032) = box12112_26_gram1094_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x71b2b142b432b2614261432164304230b387b1a46194b873b342a142b43240314321643042304296b2634063b1724031432164304230b3877285b863403175214321b26372634391b387a1947683b863916261326032 box12112_26_gram1094_run0_eq (box12112_26_gram1094_run32_eq)

def box12112_26_gram1094 : Tree 12 := .close 43 0x71b2b142b432b2614261432164304230b387b1a46194b873b342a142b43240314321643042304296b2634063b1724031432164304230b3877285b863403175214321b26372634391b387a1947683b863916261326032
private theorem box12112_26_gram1094_checked : box12112_26_gram1094.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1092_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1094_run (by decide +kernel)

def box12112_26_gram1092 : Tree 12 := .split 0 0x0 3 6 (79065890324188) box12112_26_gram1093 box12112_26_gram1094
private theorem box12112_26_gram1092_checked : box12112_26_gram1092.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1091_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1092_run box12112_26_gram1092_left_eq box12112_26_gram1092_right_eq box12112_26_gram1093_checked box12112_26_gram1094_checked

private def box12112_26_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1091_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_26_gram1095_run0 : Option (Grid 12) := box12112_26_gram1095_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1095_run0_eq : (box12112_26_gram1091_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_26_gram1095_run0 := by decide +kernel

private theorem box12112_26_gram1095_run : box12112_26_gram1091_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_26_gram1095_run0 :=
  box12112_26_gram1095_run0_eq

private def box12112_26_gram1095_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1095_run0 0 0 3 6 (79065890324188) false).map Grid.toRows)
private def box12112_26_gram1095_left : Option (Grid 12) := box12112_26_gram1095_leftRows.map Grid.ofRows
private theorem box12112_26_gram1095_left_eq : splitChild? row12112Orientation.signs box12112_26_gram1095_run0 0 0 3 6 (79065890324188) false = box12112_26_gram1095_left := by decide +kernel

private def box12112_26_gram1095_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_26_gram1095_run0 0 0 3 6 (79065890324188) true).map Grid.toRows)
private def box12112_26_gram1095_right : Option (Grid 12) := box12112_26_gram1095_rightRows.map Grid.ofRows
private theorem box12112_26_gram1095_right_eq : splitChild? row12112Orientation.signs box12112_26_gram1095_run0 0 0 3 6 (79065890324188) true = box12112_26_gram1095_right := by decide +kernel

private def box12112_26_gram1096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1095_left.bind (run row12112Orientation.signs 32 0x71b2b142b432b261426143214230b1a4a194619491644263b172a142b4324031432164304230b2634063403143217280b387726370634391b8607683b063936261326032))).map Grid.toRows)
private def box12112_26_gram1096_run0 : Option (Grid 12) := box12112_26_gram1096_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1096_run0_eq : (box12112_26_gram1095_left.bind (run row12112Orientation.signs 32 0x71b2b142b432b261426143214230b1a4a194619491644263b172a142b4324031432164304230b2634063403143217280b387726370634391b8607683b063936261326032)) = box12112_26_gram1096_run0 := by decide +kernel

private def box12112_26_gram1096_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1096_run0.bind (run row12112Orientation.signs 2 0x71b2b142))).map Grid.toRows)
private def box12112_26_gram1096_run32 : Option (Grid 12) := box12112_26_gram1096_run32Rows.map Grid.ofRows
private theorem box12112_26_gram1096_run32_eq : (box12112_26_gram1096_run0.bind (run row12112Orientation.signs 2 0x71b2b142)) = box12112_26_gram1096_run32 := by decide +kernel

private theorem box12112_26_gram1096_run : box12112_26_gram1095_left.bind (run row12112Orientation.signs 34 0x71b2b142b432b261426143214230b1a4a194619491644263b172a142b4324031432164304230b2634063403143217280b387726370634391b8607683b063936261326032) = box12112_26_gram1096_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x71b2b142b432b261426143214230b1a4a194619491644263b172a142b4324031432164304230b2634063403143217280b387726370634391b8607683b063936261326032 box12112_26_gram1096_run0_eq (box12112_26_gram1096_run32_eq)

def box12112_26_gram1096 : Tree 12 := .close 34 0x71b2b142b432b261426143214230b1a4a194619491644263b172a142b4324031432164304230b2634063403143217280b387726370634391b8607683b063936261326032
private theorem box12112_26_gram1096_checked : box12112_26_gram1096.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1095_left = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1096_run (by decide +kernel)

private def box12112_26_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1095_right.bind (run row12112Orientation.signs 32 0xb241b421b1a4a1949164b2634263b172b342a142432164304230b2634263b372b4324031432164304230b263b372403143217280b263726370634391b3877683b86393626032))).map Grid.toRows)
private def box12112_26_gram1097_run0 : Option (Grid 12) := box12112_26_gram1097_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1097_run0_eq : (box12112_26_gram1095_right.bind (run row12112Orientation.signs 32 0xb241b421b1a4a1949164b2634263b172b342a142432164304230b2634263b372b4324031432164304230b263b372403143217280b263726370634391b3877683b86393626032)) = box12112_26_gram1097_run0 := by decide +kernel

private def box12112_26_gram1097_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1097_run0.bind (run row12112Orientation.signs 3 0xb241b421b1a4))).map Grid.toRows)
private def box12112_26_gram1097_run32 : Option (Grid 12) := box12112_26_gram1097_run32Rows.map Grid.ofRows
private theorem box12112_26_gram1097_run32_eq : (box12112_26_gram1097_run0.bind (run row12112Orientation.signs 3 0xb241b421b1a4)) = box12112_26_gram1097_run32 := by decide +kernel

private theorem box12112_26_gram1097_run : box12112_26_gram1095_right.bind (run row12112Orientation.signs 35 0xb241b421b1a4a1949164b2634263b172b342a142432164304230b2634263b372b4324031432164304230b263b372403143217280b263726370634391b3877683b86393626032) = box12112_26_gram1097_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb241b421b1a4a1949164b2634263b172b342a142432164304230b2634263b372b4324031432164304230b263b372403143217280b263726370634391b3877683b86393626032 box12112_26_gram1097_run0_eq (box12112_26_gram1097_run32_eq)

def box12112_26_gram1097 : Tree 12 := .close 35 0xb241b421b1a4a1949164b2634263b172b342a142432164304230b2634263b372b4324031432164304230b263b372403143217280b263726370634391b3877683b86393626032
private theorem box12112_26_gram1097_checked : box12112_26_gram1097.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1095_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1097_run (by decide +kernel)

def box12112_26_gram1095 : Tree 12 := .split 1 0x4285 3 6 (79065890324188) box12112_26_gram1096 box12112_26_gram1097
private theorem box12112_26_gram1095_checked : box12112_26_gram1095.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1091_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1095_run box12112_26_gram1095_left_eq box12112_26_gram1095_right_eq box12112_26_gram1096_checked box12112_26_gram1097_checked

def box12112_26_gram1091 : Tree 12 := .split 18 0x4210403143919362927191629271425172635132b120512076839163b063506365326132 2 8 (-95592158019745) box12112_26_gram1092 box12112_26_gram1095
private theorem box12112_26_gram1091_checked : box12112_26_gram1091.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1090_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1091_run box12112_26_gram1091_left_eq box12112_26_gram1091_right_eq box12112_26_gram1092_checked box12112_26_gram1095_checked

private def box12112_26_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1090_right.bind (run row12112Orientation.signs 32 0xb362b271b2417231b3874296b87371b2b172b342b142b4326432b26143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4a142b4326432403143214230b3874296b863b263b1726432403143214230403143214210b387439142514031b863b263726393629162513243919271b1205120b387a1947683b8637263b06350639362916265326132))).map Grid.toRows)
private def box12112_26_gram1098_run0 : Option (Grid 12) := box12112_26_gram1098_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1098_run0_eq : (box12112_26_gram1090_right.bind (run row12112Orientation.signs 32 0xb362b271b2417231b3874296b87371b2b172b342b142b4326432b26143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4a142b4326432403143214230b3874296b863b263b1726432403143214230403143214210b387439142514031b863b263726393629162513243919271b1205120b387a1947683b8637263b06350639362916265326132)) = box12112_26_gram1098_run0 := by decide +kernel

private def box12112_26_gram1098_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1098_run0.bind (run row12112Orientation.signs 32 0xb362b271b2417231b3874296b87371b2b172b342b142b4326432b26143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4a142b4326432403143214230b3874296b863b263b172))).map Grid.toRows)
private def box12112_26_gram1098_run32 : Option (Grid 12) := box12112_26_gram1098_run32Rows.map Grid.ofRows
private theorem box12112_26_gram1098_run32_eq : (box12112_26_gram1098_run0.bind (run row12112Orientation.signs 32 0xb362b271b2417231b3874296b87371b2b172b342b142b4326432b26143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4a142b4326432403143214230b3874296b863b263b172)) = box12112_26_gram1098_run32 := by decide +kernel

private def box12112_26_gram1098_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1098_run32.bind (run row12112Orientation.signs 11 0xb362b271b2417231b3874296b87371b2b172b342b142))).map Grid.toRows)
private def box12112_26_gram1098_run64 : Option (Grid 12) := box12112_26_gram1098_run64Rows.map Grid.ofRows
private theorem box12112_26_gram1098_run64_eq : (box12112_26_gram1098_run32.bind (run row12112Orientation.signs 11 0xb362b271b2417231b3874296b87371b2b172b342b142)) = box12112_26_gram1098_run64 := by decide +kernel

private theorem box12112_26_gram1098_run : box12112_26_gram1090_right.bind (run row12112Orientation.signs 75 0xb362b271b2417231b3874296b87371b2b172b342b142b4326432b26143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4a142b4326432403143214230b3874296b863b263b1726432403143214230403143214210b387439142514031b863b263726393629162513243919271b1205120b387a1947683b8637263b06350639362916265326132) = box12112_26_gram1098_run64 :=
  run_from_eq row12112Orientation.signs 32 43 0xb362b271b2417231b3874296b87371b2b172b342b142b4326432b26143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4a142b4326432403143214230b3874296b863b263b1726432403143214230403143214210b387439142514031b863b263726393629162513243919271b1205120b387a1947683b8637263b06350639362916265326132 box12112_26_gram1098_run0_eq (run_from_eq row12112Orientation.signs 32 11 0xb362b271b2417231b3874296b87371b2b172b342b142b4326432b26143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4a142b4326432403143214230b3874296b863b263b172 box12112_26_gram1098_run32_eq (box12112_26_gram1098_run64_eq))

def box12112_26_gram1098 : Tree 12 := .close 75 0xb362b271b2417231b3874296b87371b2b172b342b142b4326432b26143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a4a142b4326432403143214230b3874296b863b263b1726432403143214230403143214210b387439142514031b863b263726393629162513243919271b1205120b387a1947683b8637263b06350639362916265326132
private theorem box12112_26_gram1098_checked : box12112_26_gram1098.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1090_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1098_run (by decide +kernel)

def box12112_26_gram1090 : Tree 12 := .split 3 0x927172836582 3 6 (90857651920362) box12112_26_gram1091 box12112_26_gram1098
private theorem box12112_26_gram1090_checked : box12112_26_gram1090.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1089_left = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1090_run box12112_26_gram1090_left_eq box12112_26_gram1090_right_eq box12112_26_gram1091_checked box12112_26_gram1098_checked

private def box12112_26_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_26_gram1089_right.bind (run row12112Orientation.signs 9 0x816086106183816361826082806286328132))).map Grid.toRows)
private def box12112_26_gram1099_run0 : Option (Grid 12) := box12112_26_gram1099_run0Rows.map Grid.ofRows
private theorem box12112_26_gram1099_run0_eq : (box12112_26_gram1089_right.bind (run row12112Orientation.signs 9 0x816086106183816361826082806286328132)) = box12112_26_gram1099_run0 := by decide +kernel

private theorem box12112_26_gram1099_run : box12112_26_gram1089_right.bind (run row12112Orientation.signs 9 0x816086106183816361826082806286328132) = box12112_26_gram1099_run0 :=
  box12112_26_gram1099_run0_eq

def box12112_26_gram1099 : Tree 12 := .close 9 0x816086106183816361826082806286328132
private theorem box12112_26_gram1099_checked : box12112_26_gram1099.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1089_right = true :=
  Tree.checkToFrom_close_eq box12112_26_gram1099_run (by decide +kernel)

def box12112_26_gram1089 : Tree 12 := .split 4 0x7683867376326032 2 8 (-72955536047273) box12112_26_gram1090 box12112_26_gram1099
private theorem box12112_26_gram1089_checked : box12112_26_gram1089.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram1039_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1089_run box12112_26_gram1089_left_eq box12112_26_gram1089_right_eq box12112_26_gram1090_checked box12112_26_gram1099_checked

def box12112_26_gram1039 : Tree 12 := .split 16 0x2130421032107283213032102130321021303210613021303210603272302130 3 6 (67274128728014) box12112_26_gram1040 box12112_26_gram1089
theorem box12112_26_gram1039_checked : box12112_26_gram1039.checkToFrom row12112Orientation.signs (fun _ => false) box12112_26_gram921_right = true :=
  Tree.checkToFrom_split_eq box12112_26_gram1039_run box12112_26_gram1039_left_eq box12112_26_gram1039_right_eq box12112_26_gram1040_checked box12112_26_gram1089_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
