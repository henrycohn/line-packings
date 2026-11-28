module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12157 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12157_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12157Pattern row12157Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box12157_9_start : Option (Grid 12) := box12157_9_startRows.map Grid.ofRows
private theorem box12157_9_start_eq : (some (angleStart row12157Pattern row12157Cuts (207112806300908, 207482242207841))) = box12157_9_start := by decide +kernel

private def box12157_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_9_start.bind (run row12157Orientation.signs 12 0x97b672966052321064b9b69797b6b4a6b296506221303210))).map Grid.toRows)
private def box12157_9_gram0_run0 : Option (Grid 12) := box12157_9_gram0_run0Rows.map Grid.ofRows
private theorem box12157_9_gram0_run0_eq : (box12157_9_start.bind (run row12157Orientation.signs 12 0x97b672966052321064b9b69797b6b4a6b296506221303210)) = box12157_9_gram0_run0 := by decide +kernel

private theorem box12157_9_gram0_run : box12157_9_start.bind (run row12157Orientation.signs 12 0x97b672966052321064b9b69797b6b4a6b296506221303210) = box12157_9_gram0_run0 :=
  box12157_9_gram0_run0_eq

private def box12157_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_9_gram0_run0 0 0 5 11 (-129338373257750) false).map Grid.toRows)
private def box12157_9_gram0_left : Option (Grid 12) := box12157_9_gram0_leftRows.map Grid.ofRows
private theorem box12157_9_gram0_left_eq : splitChild? row12157Orientation.signs box12157_9_gram0_run0 0 0 5 11 (-129338373257750) false = box12157_9_gram0_left := by decide +kernel

private def box12157_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_9_gram0_run0 0 0 5 11 (-129338373257750) true).map Grid.toRows)
private def box12157_9_gram0_right : Option (Grid 12) := box12157_9_gram0_rightRows.map Grid.ofRows
private theorem box12157_9_gram0_right_eq : splitChild? row12157Orientation.signs box12157_9_gram0_run0 0 0 5 11 (-129338373257750) true = box12157_9_gram0_right := by decide +kernel

private def box12157_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_9_gram0_left.bind (run row12157Orientation.signs 2 0xb173b375))).map Grid.toRows)
private def box12157_9_gram1_run0 : Option (Grid 12) := box12157_9_gram1_run0Rows.map Grid.ofRows
private theorem box12157_9_gram1_run0_eq : (box12157_9_gram0_left.bind (run row12157Orientation.signs 2 0xb173b375)) = box12157_9_gram1_run0 := by decide +kernel

private theorem box12157_9_gram1_run : box12157_9_gram0_left.bind (run row12157Orientation.signs 2 0xb173b375) = box12157_9_gram1_run0 :=
  box12157_9_gram1_run0_eq

private def box12157_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_9_gram1_run0 0 0 5 11 (-168410307732796) false).map Grid.toRows)
private def box12157_9_gram1_left : Option (Grid 12) := box12157_9_gram1_leftRows.map Grid.ofRows
private theorem box12157_9_gram1_left_eq : splitChild? row12157Orientation.signs box12157_9_gram1_run0 0 0 5 11 (-168410307732796) false = box12157_9_gram1_left := by decide +kernel

private def box12157_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_9_gram1_run0 0 0 5 11 (-168410307732796) true).map Grid.toRows)
private def box12157_9_gram1_right : Option (Grid 12) := box12157_9_gram1_rightRows.map Grid.ofRows
private theorem box12157_9_gram1_right_eq : splitChild? row12157Orientation.signs box12157_9_gram1_run0 0 0 5 11 (-168410307732796) true = box12157_9_gram1_right := by decide +kernel

private def box12157_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_9_gram1_left.bind (run row12157Orientation.signs 24 0x30626352324121304310321032b842b64086b2a5a29542958465b26560822130b4a964a932b8a9b695b686b5b6a5b265))).map Grid.toRows)
private def box12157_9_gram2_run0 : Option (Grid 12) := box12157_9_gram2_run0Rows.map Grid.ofRows
private theorem box12157_9_gram2_run0_eq : (box12157_9_gram1_left.bind (run row12157Orientation.signs 24 0x30626352324121304310321032b842b64086b2a5a29542958465b26560822130b4a964a932b8a9b695b686b5b6a5b265)) = box12157_9_gram2_run0 := by decide +kernel

private theorem box12157_9_gram2_run : box12157_9_gram1_left.bind (run row12157Orientation.signs 24 0x30626352324121304310321032b842b64086b2a5a29542958465b26560822130b4a964a932b8a9b695b686b5b6a5b265) = box12157_9_gram2_run0 :=
  box12157_9_gram2_run0_eq

def box12157_9_gram2 : Tree 12 := .close 24 0x30626352324121304310321032b842b64086b2a5a29542958465b26560822130b4a964a932b8a9b695b686b5b6a5b265
private theorem box12157_9_gram2_checked : box12157_9_gram2.checkToFrom row12157Orientation.signs (fun _ => false) box12157_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box12157_9_gram2_run (by decide +kernel)

private def box12157_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_9_gram1_right.bind (run row12157Orientation.signs 1 0x53b8))).map Grid.toRows)
private def box12157_9_gram3_run0 : Option (Grid 12) := box12157_9_gram3_run0Rows.map Grid.ofRows
private theorem box12157_9_gram3_run0_eq : (box12157_9_gram1_right.bind (run row12157Orientation.signs 1 0x53b8)) = box12157_9_gram3_run0 := by decide +kernel

private theorem box12157_9_gram3_run : box12157_9_gram1_right.bind (run row12157Orientation.signs 1 0x53b8) = box12157_9_gram3_run0 :=
  box12157_9_gram3_run0_eq

private def box12157_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_9_gram3_run0 0 0 6 11 (53777430387087) false).map Grid.toRows)
private def box12157_9_gram3_left : Option (Grid 12) := box12157_9_gram3_leftRows.map Grid.ofRows
private theorem box12157_9_gram3_left_eq : splitChild? row12157Orientation.signs box12157_9_gram3_run0 0 0 6 11 (53777430387087) false = box12157_9_gram3_left := by decide +kernel

private def box12157_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_9_gram3_run0 0 0 6 11 (53777430387087) true).map Grid.toRows)
private def box12157_9_gram3_right : Option (Grid 12) := box12157_9_gram3_rightRows.map Grid.ofRows
private theorem box12157_9_gram3_right_eq : splitChild? row12157Orientation.signs box12157_9_gram3_run0 0 0 6 11 (53777430387087) true = box12157_9_gram3_right := by decide +kernel

private def box12157_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_9_gram3_left.bind (run row12157Orientation.signs 4 0xb4a964a9a9b695b6))).map Grid.toRows)
private def box12157_9_gram4_run0 : Option (Grid 12) := box12157_9_gram4_run0Rows.map Grid.ofRows
private theorem box12157_9_gram4_run0_eq : (box12157_9_gram3_left.bind (run row12157Orientation.signs 4 0xb4a964a9a9b695b6)) = box12157_9_gram4_run0 := by decide +kernel

private theorem box12157_9_gram4_run : box12157_9_gram3_left.bind (run row12157Orientation.signs 4 0xb4a964a9a9b695b6) = box12157_9_gram4_run0 :=
  box12157_9_gram4_run0_eq

private def box12157_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_9_gram4_run0 0 0 5 11 (-148874340495273) false).map Grid.toRows)
private def box12157_9_gram4_left : Option (Grid 12) := box12157_9_gram4_leftRows.map Grid.ofRows
private theorem box12157_9_gram4_left_eq : splitChild? row12157Orientation.signs box12157_9_gram4_run0 0 0 5 11 (-148874340495273) false = box12157_9_gram4_left := by decide +kernel

private def box12157_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_9_gram4_run0 0 0 5 11 (-148874340495273) true).map Grid.toRows)
private def box12157_9_gram4_right : Option (Grid 12) := box12157_9_gram4_rightRows.map Grid.ofRows
private theorem box12157_9_gram4_right_eq : splitChild? row12157Orientation.signs box12157_9_gram4_run0 0 0 5 11 (-148874340495273) true = box12157_9_gram4_right := by decide +kernel

private def box12157_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_9_gram4_left.bind (run row12157Orientation.signs 32 0x21b9b2a5b164b293a293b183816361b2b3929382936263522130612032106194b183817391b22130321032b887a586a563a5b2a5a2852130a3b853b832b8a8b5b375b265))).map Grid.toRows)
private def box12157_9_gram5_run0 : Option (Grid 12) := box12157_9_gram5_run0Rows.map Grid.ofRows
private theorem box12157_9_gram5_run0_eq : (box12157_9_gram4_left.bind (run row12157Orientation.signs 32 0x21b9b2a5b164b293a293b183816361b2b3929382936263522130612032106194b183817391b22130321032b887a586a563a5b2a5a2852130a3b853b832b8a8b5b375b265)) = box12157_9_gram5_run0 := by decide +kernel

private def box12157_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_9_gram5_run0.bind (run row12157Orientation.signs 2 0x21b9b2a5))).map Grid.toRows)
private def box12157_9_gram5_run32 : Option (Grid 12) := box12157_9_gram5_run32Rows.map Grid.ofRows
private theorem box12157_9_gram5_run32_eq : (box12157_9_gram5_run0.bind (run row12157Orientation.signs 2 0x21b9b2a5)) = box12157_9_gram5_run32 := by decide +kernel

private theorem box12157_9_gram5_run : box12157_9_gram4_left.bind (run row12157Orientation.signs 34 0x21b9b2a5b164b293a293b183816361b2b3929382936263522130612032106194b183817391b22130321032b887a586a563a5b2a5a2852130a3b853b832b8a8b5b375b265) = box12157_9_gram5_run32 :=
  run_from_eq row12157Orientation.signs 32 2 0x21b9b2a5b164b293a293b183816361b2b3929382936263522130612032106194b183817391b22130321032b887a586a563a5b2a5a2852130a3b853b832b8a8b5b375b265 box12157_9_gram5_run0_eq (box12157_9_gram5_run32_eq)

def box12157_9_gram5 : Tree 12 := .close 34 0x21b9b2a5b164b293a293b183816361b2b3929382936263522130612032106194b183817391b22130321032b887a586a563a5b2a5a2852130a3b853b832b8a8b5b375b265
private theorem box12157_9_gram5_checked : box12157_9_gram5.checkToFrom row12157Orientation.signs (fun _ => false) box12157_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box12157_9_gram5_run (by decide +kernel)

private def box12157_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_9_gram4_right.bind (run row12157Orientation.signs 32 0x21b99265b164b293b1839563816361b2b39263929382935263526120321053b893656194b183b173b3926352913221303210936591b2635221303210b18381732130329893b587a5b295936595ba86a9a8b5b265))).map Grid.toRows)
private def box12157_9_gram6_run0 : Option (Grid 12) := box12157_9_gram6_run0Rows.map Grid.ofRows
private theorem box12157_9_gram6_run0_eq : (box12157_9_gram4_right.bind (run row12157Orientation.signs 32 0x21b99265b164b293b1839563816361b2b39263929382935263526120321053b893656194b183b173b3926352913221303210936591b2635221303210b18381732130329893b587a5b295936595ba86a9a8b5b265)) = box12157_9_gram6_run0 := by decide +kernel

private def box12157_9_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_9_gram6_run0.bind (run row12157Orientation.signs 10 0x21b99265b164b293b1839563816361b2b3926392))).map Grid.toRows)
private def box12157_9_gram6_run32 : Option (Grid 12) := box12157_9_gram6_run32Rows.map Grid.ofRows
private theorem box12157_9_gram6_run32_eq : (box12157_9_gram6_run0.bind (run row12157Orientation.signs 10 0x21b99265b164b293b1839563816361b2b3926392)) = box12157_9_gram6_run32 := by decide +kernel

private theorem box12157_9_gram6_run : box12157_9_gram4_right.bind (run row12157Orientation.signs 42 0x21b99265b164b293b1839563816361b2b39263929382935263526120321053b893656194b183b173b3926352913221303210936591b2635221303210b18381732130329893b587a5b295936595ba86a9a8b5b265) = box12157_9_gram6_run32 :=
  run_from_eq row12157Orientation.signs 32 10 0x21b99265b164b293b1839563816361b2b39263929382935263526120321053b893656194b183b173b3926352913221303210936591b2635221303210b18381732130329893b587a5b295936595ba86a9a8b5b265 box12157_9_gram6_run0_eq (box12157_9_gram6_run32_eq)

def box12157_9_gram6 : Tree 12 := .close 42 0x21b99265b164b293b1839563816361b2b39263929382935263526120321053b893656194b183b173b3926352913221303210936591b2635221303210b18381732130329893b587a5b295936595ba86a9a8b5b265
private theorem box12157_9_gram6_checked : box12157_9_gram6.checkToFrom row12157Orientation.signs (fun _ => false) box12157_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box12157_9_gram6_run (by decide +kernel)

def box12157_9_gram4 : Tree 12 := .split 4 0xb4a964a9a9b695b6 5 11 (-148874340495273) box12157_9_gram5 box12157_9_gram6
private theorem box12157_9_gram4_checked : box12157_9_gram4.checkToFrom row12157Orientation.signs (fun _ => false) box12157_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box12157_9_gram4_run box12157_9_gram4_left_eq box12157_9_gram4_right_eq box12157_9_gram5_checked box12157_9_gram6_checked

private def box12157_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_9_gram3_right.bind (run row12157Orientation.signs 13 0x3120219797b672969265326595bab6a963b7a9b697b695b6b9a6))).map Grid.toRows)
private def box12157_9_gram7_run0 : Option (Grid 12) := box12157_9_gram7_run0Rows.map Grid.ofRows
private theorem box12157_9_gram7_run0_eq : (box12157_9_gram3_right.bind (run row12157Orientation.signs 13 0x3120219797b672969265326595bab6a963b7a9b697b695b6b9a6)) = box12157_9_gram7_run0 := by decide +kernel

private theorem box12157_9_gram7_run : box12157_9_gram3_right.bind (run row12157Orientation.signs 13 0x3120219797b672969265326595bab6a963b7a9b697b695b6b9a6) = box12157_9_gram7_run0 :=
  box12157_9_gram7_run0_eq

def box12157_9_gram7 : Tree 12 := .close 13 0x3120219797b672969265326595bab6a963b7a9b697b695b6b9a6
private theorem box12157_9_gram7_checked : box12157_9_gram7.checkToFrom row12157Orientation.signs (fun _ => false) box12157_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box12157_9_gram7_run (by decide +kernel)

def box12157_9_gram3 : Tree 12 := .split 1 0x53b8 6 11 (53777430387087) box12157_9_gram4 box12157_9_gram7
private theorem box12157_9_gram3_checked : box12157_9_gram3.checkToFrom row12157Orientation.signs (fun _ => false) box12157_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box12157_9_gram3_run box12157_9_gram3_left_eq box12157_9_gram3_right_eq box12157_9_gram4_checked box12157_9_gram7_checked

def box12157_9_gram1 : Tree 12 := .split 2 0xb173b375 5 11 (-168410307732796) box12157_9_gram2 box12157_9_gram3
private theorem box12157_9_gram1_checked : box12157_9_gram1.checkToFrom row12157Orientation.signs (fun _ => false) box12157_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box12157_9_gram1_run box12157_9_gram1_left_eq box12157_9_gram1_right_eq box12157_9_gram2_checked box12157_9_gram3_checked

private def box12157_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_9_gram0_right.bind (run row12157Orientation.signs 26 0x81638192635291328132613221306120321032988695936563929172635293212130321091722130329893b5936595bab5a995b8))).map Grid.toRows)
private def box12157_9_gram8_run0 : Option (Grid 12) := box12157_9_gram8_run0Rows.map Grid.ofRows
private theorem box12157_9_gram8_run0_eq : (box12157_9_gram0_right.bind (run row12157Orientation.signs 26 0x81638192635291328132613221306120321032988695936563929172635293212130321091722130329893b5936595bab5a995b8)) = box12157_9_gram8_run0 := by decide +kernel

private theorem box12157_9_gram8_run : box12157_9_gram0_right.bind (run row12157Orientation.signs 26 0x81638192635291328132613221306120321032988695936563929172635293212130321091722130329893b5936595bab5a995b8) = box12157_9_gram8_run0 :=
  box12157_9_gram8_run0_eq

def box12157_9_gram8 : Tree 12 := .close 26 0x81638192635291328132613221306120321032988695936563929172635293212130321091722130329893b5936595bab5a995b8
private theorem box12157_9_gram8_checked : box12157_9_gram8.checkToFrom row12157Orientation.signs (fun _ => false) box12157_9_gram0_right = true :=
  Tree.checkToFrom_close_eq box12157_9_gram8_run (by decide +kernel)

def box12157_9_gram0 : Tree 12 := .split 12 0x97b672966052321064b9b69797b6b4a6b296506221303210 5 11 (-129338373257750) box12157_9_gram1 box12157_9_gram8
private theorem box12157_9_gram0_checked : box12157_9_gram0.checkToFrom row12157Orientation.signs (fun _ => false) box12157_9_start = true :=
  Tree.checkToFrom_split_eq box12157_9_gram0_run box12157_9_gram0_left_eq box12157_9_gram0_right_eq box12157_9_gram1_checked box12157_9_gram8_checked

def box12157_9 : CoherenceTree 12 := .box box12157_9_gram0

theorem box12157_9_checked : box12157_9.withAngles row12157Pattern row12157Orientation.signs row12157Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12157Pattern) (s := row12157Orientation.signs) (cuts := row12157Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box12157_9_gram0)
    box12157_9_start_eq box12157_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
