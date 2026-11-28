module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box13.Bounds

/-! # Gram checks for row 12112 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_13_gram64_run : box12112_13_gram63_left.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram63_left :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram63_left

private def box12112_13_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram63_left 0 0 2 8 (-159931728949548) false).map Grid.toRows)
private def box12112_13_gram64_left : Option (Grid 12) := box12112_13_gram64_leftRows.map Grid.ofRows
private theorem box12112_13_gram64_left_eq : splitChild? row12112Orientation.signs box12112_13_gram63_left 0 0 2 8 (-159931728949548) false = box12112_13_gram64_left := by decide +kernel

private def box12112_13_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram63_left 0 0 2 8 (-159931728949548) true).map Grid.toRows)
private def box12112_13_gram64_right : Option (Grid 12) := box12112_13_gram64_rightRows.map Grid.ofRows
private theorem box12112_13_gram64_right_eq : splitChild? row12112Orientation.signs box12112_13_gram63_left 0 0 2 8 (-159931728949548) true = box12112_13_gram64_right := by decide +kernel

private theorem box12112_13_gram65_run : box12112_13_gram64_left.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram64_left :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram64_left

private def box12112_13_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram64_left 0 0 2 3 (47749254982126) false).map Grid.toRows)
private def box12112_13_gram65_left : Option (Grid 12) := box12112_13_gram65_leftRows.map Grid.ofRows
private theorem box12112_13_gram65_left_eq : splitChild? row12112Orientation.signs box12112_13_gram64_left 0 0 2 3 (47749254982126) false = box12112_13_gram65_left := by decide +kernel

private def box12112_13_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram64_left 0 0 2 3 (47749254982126) true).map Grid.toRows)
private def box12112_13_gram65_right : Option (Grid 12) := box12112_13_gram65_rightRows.map Grid.ofRows
private theorem box12112_13_gram65_right_eq : splitChild? row12112Orientation.signs box12112_13_gram64_left 0 0 2 3 (47749254982126) true = box12112_13_gram65_right := by decide +kernel

private def box12112_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram65_left.bind (run row12112Orientation.signs 4 0x7683863260322130))).map Grid.toRows)
private def box12112_13_gram66_run0 : Option (Grid 12) := box12112_13_gram66_run0Rows.map Grid.ofRows
private theorem box12112_13_gram66_run0_eq : (box12112_13_gram65_left.bind (run row12112Orientation.signs 4 0x7683863260322130)) = box12112_13_gram66_run0 := by decide +kernel

private theorem box12112_13_gram66_run : box12112_13_gram65_left.bind (run row12112Orientation.signs 4 0x7683863260322130) = box12112_13_gram66_run0 :=
  box12112_13_gram66_run0_eq

private def box12112_13_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram66_run0 0 0 3 6 (-57183195583917) false).map Grid.toRows)
private def box12112_13_gram66_left : Option (Grid 12) := box12112_13_gram66_leftRows.map Grid.ofRows
private theorem box12112_13_gram66_left_eq : splitChild? row12112Orientation.signs box12112_13_gram66_run0 0 0 3 6 (-57183195583917) false = box12112_13_gram66_left := by decide +kernel

private def box12112_13_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram66_run0 0 0 3 6 (-57183195583917) true).map Grid.toRows)
private def box12112_13_gram66_right : Option (Grid 12) := box12112_13_gram66_rightRows.map Grid.ofRows
private theorem box12112_13_gram66_right_eq : splitChild? row12112Orientation.signs box12112_13_gram66_run0 0 0 3 6 (-57183195583917) true = box12112_13_gram66_right := by decide +kernel

private def box12112_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram66_left.bind (run row12112Orientation.signs 9 0x729892767298928676838673827372638632))).map Grid.toRows)
private def box12112_13_gram67_run0 : Option (Grid 12) := box12112_13_gram67_run0Rows.map Grid.ofRows
private theorem box12112_13_gram67_run0_eq : (box12112_13_gram66_left.bind (run row12112Orientation.signs 9 0x729892767298928676838673827372638632)) = box12112_13_gram67_run0 := by decide +kernel

private theorem box12112_13_gram67_run : box12112_13_gram66_left.bind (run row12112Orientation.signs 9 0x729892767298928676838673827372638632) = box12112_13_gram67_run0 :=
  box12112_13_gram67_run0_eq

private def box12112_13_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram67_run0 0 0 2 8 (-178305577170559) false).map Grid.toRows)
private def box12112_13_gram67_left : Option (Grid 12) := box12112_13_gram67_leftRows.map Grid.ofRows
private theorem box12112_13_gram67_left_eq : splitChild? row12112Orientation.signs box12112_13_gram67_run0 0 0 2 8 (-178305577170559) false = box12112_13_gram67_left := by decide +kernel

private def box12112_13_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram67_run0 0 0 2 8 (-178305577170559) true).map Grid.toRows)
private def box12112_13_gram67_right : Option (Grid 12) := box12112_13_gram67_rightRows.map Grid.ofRows
private theorem box12112_13_gram67_right_eq : splitChild? row12112Orientation.signs box12112_13_gram67_run0 0 0 2 8 (-178305577170559) true = box12112_13_gram67_right := by decide +kernel

private def box12112_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram67_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_13_gram68_run0 : Option (Grid 12) := box12112_13_gram68_run0Rows.map Grid.ofRows
private theorem box12112_13_gram68_run0_eq : (box12112_13_gram67_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_13_gram68_run0 := by decide +kernel

private theorem box12112_13_gram68_run : box12112_13_gram67_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_13_gram68_run0 :=
  box12112_13_gram68_run0_eq

def box12112_13_gram68 : Tree 12 := .close 1 0x8120
private theorem box12112_13_gram68_checked : box12112_13_gram68.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram67_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram68_run (by decide +kernel)

private def box12112_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram67_right.bind (run row12112Orientation.signs 10 0x3296639592656593956353969365958265329271))).map Grid.toRows)
private def box12112_13_gram69_run0 : Option (Grid 12) := box12112_13_gram69_run0Rows.map Grid.ofRows
private theorem box12112_13_gram69_run0_eq : (box12112_13_gram67_right.bind (run row12112Orientation.signs 10 0x3296639592656593956353969365958265329271)) = box12112_13_gram69_run0 := by decide +kernel

private theorem box12112_13_gram69_run : box12112_13_gram67_right.bind (run row12112Orientation.signs 10 0x3296639592656593956353969365958265329271) = box12112_13_gram69_run0 :=
  box12112_13_gram69_run0_eq

def box12112_13_gram69 : Tree 12 := .close 10 0x3296639592656593956353969365958265329271
private theorem box12112_13_gram69_checked : box12112_13_gram69.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram67_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram69_run (by decide +kernel)

def box12112_13_gram67 : Tree 12 := .split 9 0x729892767298928676838673827372638632 2 8 (-178305577170559) box12112_13_gram68 box12112_13_gram69
private theorem box12112_13_gram67_checked : box12112_13_gram67.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram66_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram67_run box12112_13_gram67_left_eq box12112_13_gram67_right_eq box12112_13_gram68_checked box12112_13_gram69_checked

private def box12112_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram66_right.bind (run row12112Orientation.signs 4 0x7563726365326130))).map Grid.toRows)
private def box12112_13_gram70_run0 : Option (Grid 12) := box12112_13_gram70_run0Rows.map Grid.ofRows
private theorem box12112_13_gram70_run0_eq : (box12112_13_gram66_right.bind (run row12112Orientation.signs 4 0x7563726365326130)) = box12112_13_gram70_run0 := by decide +kernel

private theorem box12112_13_gram70_run : box12112_13_gram66_right.bind (run row12112Orientation.signs 4 0x7563726365326130) = box12112_13_gram70_run0 :=
  box12112_13_gram70_run0_eq

private def box12112_13_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram70_run0 0 0 2 8 (-183050836762584) false).map Grid.toRows)
private def box12112_13_gram70_left : Option (Grid 12) := box12112_13_gram70_leftRows.map Grid.ofRows
private theorem box12112_13_gram70_left_eq : splitChild? row12112Orientation.signs box12112_13_gram70_run0 0 0 2 8 (-183050836762584) false = box12112_13_gram70_left := by decide +kernel

private def box12112_13_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram70_run0 0 0 2 8 (-183050836762584) true).map Grid.toRows)
private def box12112_13_gram70_right : Option (Grid 12) := box12112_13_gram70_rightRows.map Grid.ofRows
private theorem box12112_13_gram70_right_eq : splitChild? row12112Orientation.signs box12112_13_gram70_run0 0 0 2 8 (-183050836762584) true = box12112_13_gram70_right := by decide +kernel

private def box12112_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram70_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_13_gram71_run0 : Option (Grid 12) := box12112_13_gram71_run0Rows.map Grid.ofRows
private theorem box12112_13_gram71_run0_eq : (box12112_13_gram70_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_13_gram71_run0 := by decide +kernel

private theorem box12112_13_gram71_run : box12112_13_gram70_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_13_gram71_run0 :=
  box12112_13_gram71_run0_eq

def box12112_13_gram71 : Tree 12 := .close 1 0x8120
private theorem box12112_13_gram71_checked : box12112_13_gram71.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram70_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram71_run (by decide +kernel)

private theorem box12112_13_gram72_run : box12112_13_gram70_right.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram70_right :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram70_right

private def box12112_13_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram70_right 0 0 2 3 (34177183659594) false).map Grid.toRows)
private def box12112_13_gram72_left : Option (Grid 12) := box12112_13_gram72_leftRows.map Grid.ofRows
private theorem box12112_13_gram72_left_eq : splitChild? row12112Orientation.signs box12112_13_gram70_right 0 0 2 3 (34177183659594) false = box12112_13_gram72_left := by decide +kernel

private def box12112_13_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram70_right 0 0 2 3 (34177183659594) true).map Grid.toRows)
private def box12112_13_gram72_right : Option (Grid 12) := box12112_13_gram72_rightRows.map Grid.ofRows
private theorem box12112_13_gram72_right_eq : splitChild? row12112Orientation.signs box12112_13_gram70_right 0 0 2 3 (34177183659594) true = box12112_13_gram72_right := by decide +kernel

private def box12112_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram72_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_13_gram73_run0 : Option (Grid 12) := box12112_13_gram73_run0Rows.map Grid.ofRows
private theorem box12112_13_gram73_run0_eq : (box12112_13_gram72_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_13_gram73_run0 := by decide +kernel

private theorem box12112_13_gram73_run : box12112_13_gram72_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_13_gram73_run0 :=
  box12112_13_gram73_run0_eq

private def box12112_13_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram73_run0 0 0 3 6 (-45203326035237) false).map Grid.toRows)
private def box12112_13_gram73_left : Option (Grid 12) := box12112_13_gram73_leftRows.map Grid.ofRows
private theorem box12112_13_gram73_left_eq : splitChild? row12112Orientation.signs box12112_13_gram73_run0 0 0 3 6 (-45203326035237) false = box12112_13_gram73_left := by decide +kernel

private def box12112_13_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram73_run0 0 0 3 6 (-45203326035237) true).map Grid.toRows)
private def box12112_13_gram73_right : Option (Grid 12) := box12112_13_gram73_rightRows.map Grid.ofRows
private theorem box12112_13_gram73_right_eq : splitChild? row12112Orientation.signs box12112_13_gram73_run0 0 0 3 6 (-45203326035237) true = box12112_13_gram73_right := by decide +kernel

private def box12112_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram73_left.bind (run row12112Orientation.signs 32 0x2193926391632163613292719361213032106197719697839163216361979176936576839582927192868693978393659582927192769176917271329286768386737263863265326132))).map Grid.toRows)
private def box12112_13_gram74_run0 : Option (Grid 12) := box12112_13_gram74_run0Rows.map Grid.ofRows
private theorem box12112_13_gram74_run0_eq : (box12112_13_gram73_left.bind (run row12112Orientation.signs 32 0x2193926391632163613292719361213032106197719697839163216361979176936576839582927192868693978393659582927192769176917271329286768386737263863265326132)) = box12112_13_gram74_run0 := by decide +kernel

private def box12112_13_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram74_run0.bind (run row12112Orientation.signs 5 0x21939263916321636132))).map Grid.toRows)
private def box12112_13_gram74_run32 : Option (Grid 12) := box12112_13_gram74_run32Rows.map Grid.ofRows
private theorem box12112_13_gram74_run32_eq : (box12112_13_gram74_run0.bind (run row12112Orientation.signs 5 0x21939263916321636132)) = box12112_13_gram74_run32 := by decide +kernel

private theorem box12112_13_gram74_run : box12112_13_gram73_left.bind (run row12112Orientation.signs 37 0x2193926391632163613292719361213032106197719697839163216361979176936576839582927192868693978393659582927192769176917271329286768386737263863265326132) = box12112_13_gram74_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x2193926391632163613292719361213032106197719697839163216361979176936576839582927192868693978393659582927192769176917271329286768386737263863265326132 box12112_13_gram74_run0_eq (box12112_13_gram74_run32_eq)

def box12112_13_gram74 : Tree 12 := .close 37 0x2193926391632163613292719361213032106197719697839163216361979176936576839582927192868693978393659582927192769176917271329286768386737263863265326132
private theorem box12112_13_gram74_checked : box12112_13_gram74.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram73_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram74_run (by decide +kernel)

private def box12112_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram73_right.bind (run row12112Orientation.signs 5 0x93659582927165326132))).map Grid.toRows)
private def box12112_13_gram75_run0 : Option (Grid 12) := box12112_13_gram75_run0Rows.map Grid.ofRows
private theorem box12112_13_gram75_run0_eq : (box12112_13_gram73_right.bind (run row12112Orientation.signs 5 0x93659582927165326132)) = box12112_13_gram75_run0 := by decide +kernel

private theorem box12112_13_gram75_run : box12112_13_gram73_right.bind (run row12112Orientation.signs 5 0x93659582927165326132) = box12112_13_gram75_run0 :=
  box12112_13_gram75_run0_eq

private def box12112_13_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram75_run0 0 0 2 8 (-171491282856066) false).map Grid.toRows)
private def box12112_13_gram75_left : Option (Grid 12) := box12112_13_gram75_leftRows.map Grid.ofRows
private theorem box12112_13_gram75_left_eq : splitChild? row12112Orientation.signs box12112_13_gram75_run0 0 0 2 8 (-171491282856066) false = box12112_13_gram75_left := by decide +kernel

private def box12112_13_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram75_run0 0 0 2 8 (-171491282856066) true).map Grid.toRows)
private def box12112_13_gram75_right : Option (Grid 12) := box12112_13_gram75_rightRows.map Grid.ofRows
private theorem box12112_13_gram75_right_eq : splitChild? row12112Orientation.signs box12112_13_gram75_run0 0 0 2 8 (-171491282856066) true = box12112_13_gram75_right := by decide +kernel

private def box12112_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram75_left.bind (run row12112Orientation.signs 20 0x63212130619732969263927197616197719692769176728576837583728391837563538286328132))).map Grid.toRows)
private def box12112_13_gram76_run0 : Option (Grid 12) := box12112_13_gram76_run0Rows.map Grid.ofRows
private theorem box12112_13_gram76_run0_eq : (box12112_13_gram75_left.bind (run row12112Orientation.signs 20 0x63212130619732969263927197616197719692769176728576837583728391837563538286328132)) = box12112_13_gram76_run0 := by decide +kernel

private theorem box12112_13_gram76_run : box12112_13_gram75_left.bind (run row12112Orientation.signs 20 0x63212130619732969263927197616197719692769176728576837583728391837563538286328132) = box12112_13_gram76_run0 :=
  box12112_13_gram76_run0_eq

def box12112_13_gram76 : Tree 12 := .close 20 0x63212130619732969263927197616197719692769176728576837583728391837563538286328132
private theorem box12112_13_gram76_checked : box12112_13_gram76.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram75_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram76_run (by decide +kernel)

private def box12112_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram75_right.bind (run row12112Orientation.signs 12 0x7285978375327132728593659582917275329286a2858652))).map Grid.toRows)
private def box12112_13_gram77_run0 : Option (Grid 12) := box12112_13_gram77_run0Rows.map Grid.ofRows
private theorem box12112_13_gram77_run0_eq : (box12112_13_gram75_right.bind (run row12112Orientation.signs 12 0x7285978375327132728593659582917275329286a2858652)) = box12112_13_gram77_run0 := by decide +kernel

private theorem box12112_13_gram77_run : box12112_13_gram75_right.bind (run row12112Orientation.signs 12 0x7285978375327132728593659582917275329286a2858652) = box12112_13_gram77_run0 :=
  box12112_13_gram77_run0_eq

private def box12112_13_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram77_run0 0 0 2 3 (27391147998328) false).map Grid.toRows)
private def box12112_13_gram77_left : Option (Grid 12) := box12112_13_gram77_leftRows.map Grid.ofRows
private theorem box12112_13_gram77_left_eq : splitChild? row12112Orientation.signs box12112_13_gram77_run0 0 0 2 3 (27391147998328) false = box12112_13_gram77_left := by decide +kernel

private def box12112_13_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram77_run0 0 0 2 3 (27391147998328) true).map Grid.toRows)
private def box12112_13_gram77_right : Option (Grid 12) := box12112_13_gram77_rightRows.map Grid.ofRows
private theorem box12112_13_gram77_right_eq : splitChild? row12112Orientation.signs box12112_13_gram77_run0 0 0 2 3 (27391147998328) true = box12112_13_gram77_right := by decide +kernel

private def box12112_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram77_left.bind (run row12112Orientation.signs 32 0xa253a243a372a742a34274324231a721432143989365748342632163a253a341849042104398a3b764814081436184904310958290628491408192719071603140314398619781969286b3769176869397839062763281327132703284916197917672859365a1949783816321639582763275327132927161979286917672859365768372839582865286327632753265328132713261328032603292712130))).map Grid.toRows)
private def box12112_13_gram78_run0 : Option (Grid 12) := box12112_13_gram78_run0Rows.map Grid.ofRows
private theorem box12112_13_gram78_run0_eq : (box12112_13_gram77_left.bind (run row12112Orientation.signs 32 0xa253a243a372a742a34274324231a721432143989365748342632163a253a341849042104398a3b764814081436184904310958290628491408192719071603140314398619781969286b3769176869397839062763281327132703284916197917672859365a1949783816321639582763275327132927161979286917672859365768372839582865286327632753265328132713261328032603292712130)) = box12112_13_gram78_run0 := by decide +kernel

private def box12112_13_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram78_run0.bind (run row12112Orientation.signs 32 0xa253a243a372a742a34274324231a721432143989365748342632163a253a341849042104398a3b764814081436184904310958290628491408192719071603140314398619781969286b3769176869397839062763281327132703284916197))).map Grid.toRows)
private def box12112_13_gram78_run32 : Option (Grid 12) := box12112_13_gram78_run32Rows.map Grid.ofRows
private theorem box12112_13_gram78_run32_eq : (box12112_13_gram78_run0.bind (run row12112Orientation.signs 32 0xa253a243a372a742a34274324231a721432143989365748342632163a253a341849042104398a3b764814081436184904310958290628491408192719071603140314398619781969286b3769176869397839062763281327132703284916197)) = box12112_13_gram78_run32 := by decide +kernel

private def box12112_13_gram78_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram78_run32.bind (run row12112Orientation.signs 16 0xa253a243a372a742a34274324231a721432143989365748342632163a253a341))).map Grid.toRows)
private def box12112_13_gram78_run64 : Option (Grid 12) := box12112_13_gram78_run64Rows.map Grid.ofRows
private theorem box12112_13_gram78_run64_eq : (box12112_13_gram78_run32.bind (run row12112Orientation.signs 16 0xa253a243a372a742a34274324231a721432143989365748342632163a253a341)) = box12112_13_gram78_run64 := by decide +kernel

private theorem box12112_13_gram78_run : box12112_13_gram77_left.bind (run row12112Orientation.signs 80 0xa253a243a372a742a34274324231a721432143989365748342632163a253a341849042104398a3b764814081436184904310958290628491408192719071603140314398619781969286b3769176869397839062763281327132703284916197917672859365a1949783816321639582763275327132927161979286917672859365768372839582865286327632753265328132713261328032603292712130) = box12112_13_gram78_run64 :=
  run_from_eq row12112Orientation.signs 32 48 0xa253a243a372a742a34274324231a721432143989365748342632163a253a341849042104398a3b764814081436184904310958290628491408192719071603140314398619781969286b3769176869397839062763281327132703284916197917672859365a1949783816321639582763275327132927161979286917672859365768372839582865286327632753265328132713261328032603292712130 box12112_13_gram78_run0_eq (run_from_eq row12112Orientation.signs 32 16 0xa253a243a372a742a34274324231a721432143989365748342632163a253a341849042104398a3b764814081436184904310958290628491408192719071603140314398619781969286b3769176869397839062763281327132703284916197 box12112_13_gram78_run32_eq (box12112_13_gram78_run64_eq))

def box12112_13_gram78 : Tree 12 := .close 80 0xa253a243a372a742a34274324231a721432143989365748342632163a253a341849042104398a3b764814081436184904310958290628491408192719071603140314398619781969286b3769176869397839062763281327132703284916197917672859365a1949783816321639582763275327132927161979286917672859365768372839582865286327632753265328132713261328032603292712130
private theorem box12112_13_gram78_checked : box12112_13_gram78.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram77_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram78_run (by decide +kernel)

private def box12112_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram77_right.bind (run row12112Orientation.signs 6 0x719676839172863261322130))).map Grid.toRows)
private def box12112_13_gram79_run0 : Option (Grid 12) := box12112_13_gram79_run0Rows.map Grid.ofRows
private theorem box12112_13_gram79_run0_eq : (box12112_13_gram77_right.bind (run row12112Orientation.signs 6 0x719676839172863261322130)) = box12112_13_gram79_run0 := by decide +kernel

private theorem box12112_13_gram79_run : box12112_13_gram77_right.bind (run row12112Orientation.signs 6 0x719676839172863261322130) = box12112_13_gram79_run0 :=
  box12112_13_gram79_run0_eq

def box12112_13_gram79 : Tree 12 := .close 6 0x719676839172863261322130
private theorem box12112_13_gram79_checked : box12112_13_gram79.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram77_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram79_run (by decide +kernel)

def box12112_13_gram77 : Tree 12 := .split 12 0x7285978375327132728593659582917275329286a2858652 2 3 (27391147998328) box12112_13_gram78 box12112_13_gram79
private theorem box12112_13_gram77_checked : box12112_13_gram77.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram75_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram77_run box12112_13_gram77_left_eq box12112_13_gram77_right_eq box12112_13_gram78_checked box12112_13_gram79_checked

def box12112_13_gram75 : Tree 12 := .split 5 0x93659582927165326132 2 8 (-171491282856066) box12112_13_gram76 box12112_13_gram77
private theorem box12112_13_gram75_checked : box12112_13_gram75.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram73_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram75_run box12112_13_gram75_left_eq box12112_13_gram75_right_eq box12112_13_gram76_checked box12112_13_gram77_checked

def box12112_13_gram73 : Tree 12 := .split 2 0x72832130 3 6 (-45203326035237) box12112_13_gram74 box12112_13_gram75
private theorem box12112_13_gram73_checked : box12112_13_gram73.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram72_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram73_run box12112_13_gram73_left_eq box12112_13_gram73_right_eq box12112_13_gram74_checked box12112_13_gram75_checked

private def box12112_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram72_right.bind (run row12112Orientation.signs 9 0x719676839183936286328132613292712130))).map Grid.toRows)
private def box12112_13_gram80_run0 : Option (Grid 12) := box12112_13_gram80_run0Rows.map Grid.ofRows
private theorem box12112_13_gram80_run0_eq : (box12112_13_gram72_right.bind (run row12112Orientation.signs 9 0x719676839183936286328132613292712130)) = box12112_13_gram80_run0 := by decide +kernel

private theorem box12112_13_gram80_run : box12112_13_gram72_right.bind (run row12112Orientation.signs 9 0x719676839183936286328132613292712130) = box12112_13_gram80_run0 :=
  box12112_13_gram80_run0_eq

def box12112_13_gram80 : Tree 12 := .close 9 0x719676839183936286328132613292712130
private theorem box12112_13_gram80_checked : box12112_13_gram80.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram72_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram80_run (by decide +kernel)

def box12112_13_gram72 : Tree 12 := .split 0 0x0 2 3 (34177183659594) box12112_13_gram73 box12112_13_gram80
private theorem box12112_13_gram72_checked : box12112_13_gram72.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram70_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram72_run box12112_13_gram72_left_eq box12112_13_gram72_right_eq box12112_13_gram73_checked box12112_13_gram80_checked

def box12112_13_gram70 : Tree 12 := .split 4 0x7563726365326130 2 8 (-183050836762584) box12112_13_gram71 box12112_13_gram72
private theorem box12112_13_gram70_checked : box12112_13_gram70.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram66_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram70_run box12112_13_gram70_left_eq box12112_13_gram70_right_eq box12112_13_gram71_checked box12112_13_gram72_checked

def box12112_13_gram66 : Tree 12 := .split 4 0x7683863260322130 3 6 (-57183195583917) box12112_13_gram67 box12112_13_gram70
private theorem box12112_13_gram66_checked : box12112_13_gram66.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram65_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram66_run box12112_13_gram66_left_eq box12112_13_gram66_right_eq box12112_13_gram67_checked box12112_13_gram70_checked

private def box12112_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram65_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_13_gram81_run0 : Option (Grid 12) := box12112_13_gram81_run0Rows.map Grid.ofRows
private theorem box12112_13_gram81_run0_eq : (box12112_13_gram65_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_13_gram81_run0 := by decide +kernel

private theorem box12112_13_gram81_run : box12112_13_gram65_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_13_gram81_run0 :=
  box12112_13_gram81_run0_eq

def box12112_13_gram81 : Tree 12 := .close 1 0x8032
private theorem box12112_13_gram81_checked : box12112_13_gram81.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram65_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram81_run (by decide +kernel)

def box12112_13_gram65 : Tree 12 := .split 0 0x0 2 3 (47749254982126) box12112_13_gram66 box12112_13_gram81
private theorem box12112_13_gram65_checked : box12112_13_gram65.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram64_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram65_run box12112_13_gram65_left_eq box12112_13_gram65_right_eq box12112_13_gram66_checked box12112_13_gram81_checked

private theorem box12112_13_gram82_run : box12112_13_gram64_right.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram64_right :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram64_right

private def box12112_13_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram64_right 0 0 2 3 (49146459321842) false).map Grid.toRows)
private def box12112_13_gram82_left : Option (Grid 12) := box12112_13_gram82_leftRows.map Grid.ofRows
private theorem box12112_13_gram82_left_eq : splitChild? row12112Orientation.signs box12112_13_gram64_right 0 0 2 3 (49146459321842) false = box12112_13_gram82_left := by decide +kernel

private def box12112_13_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram64_right 0 0 2 3 (49146459321842) true).map Grid.toRows)
private def box12112_13_gram82_right : Option (Grid 12) := box12112_13_gram82_rightRows.map Grid.ofRows
private theorem box12112_13_gram82_right_eq : splitChild? row12112Orientation.signs box12112_13_gram64_right 0 0 2 3 (49146459321842) true = box12112_13_gram82_right := by decide +kernel

private def box12112_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram82_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_13_gram83_run0 : Option (Grid 12) := box12112_13_gram83_run0Rows.map Grid.ofRows
private theorem box12112_13_gram83_run0_eq : (box12112_13_gram82_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_13_gram83_run0 := by decide +kernel

private theorem box12112_13_gram83_run : box12112_13_gram82_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_13_gram83_run0 :=
  box12112_13_gram83_run0_eq

private def box12112_13_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram83_run0 0 0 3 6 (-57183195583917) false).map Grid.toRows)
private def box12112_13_gram83_left : Option (Grid 12) := box12112_13_gram83_leftRows.map Grid.ofRows
private theorem box12112_13_gram83_left_eq : splitChild? row12112Orientation.signs box12112_13_gram83_run0 0 0 3 6 (-57183195583917) false = box12112_13_gram83_left := by decide +kernel

private def box12112_13_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram83_run0 0 0 3 6 (-57183195583917) true).map Grid.toRows)
private def box12112_13_gram83_right : Option (Grid 12) := box12112_13_gram83_rightRows.map Grid.ofRows
private theorem box12112_13_gram83_right_eq : splitChild? row12112Orientation.signs box12112_13_gram83_run0 0 0 3 6 (-57183195583917) true = box12112_13_gram83_right := by decide +kernel

private def box12112_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram83_left.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_13_gram84_run0 : Option (Grid 12) := box12112_13_gram84_run0Rows.map Grid.ofRows
private theorem box12112_13_gram84_run0_eq : (box12112_13_gram83_left.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_13_gram84_run0 := by decide +kernel

private theorem box12112_13_gram84_run : box12112_13_gram83_left.bind (run row12112Orientation.signs 2 0x86737263) = box12112_13_gram84_run0 :=
  box12112_13_gram84_run0_eq

private def box12112_13_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram84_run0 0 0 2 8 (-136710626180801) false).map Grid.toRows)
private def box12112_13_gram84_left : Option (Grid 12) := box12112_13_gram84_leftRows.map Grid.ofRows
private theorem box12112_13_gram84_left_eq : splitChild? row12112Orientation.signs box12112_13_gram84_run0 0 0 2 8 (-136710626180801) false = box12112_13_gram84_left := by decide +kernel

private def box12112_13_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram84_run0 0 0 2 8 (-136710626180801) true).map Grid.toRows)
private def box12112_13_gram84_right : Option (Grid 12) := box12112_13_gram84_rightRows.map Grid.ofRows
private theorem box12112_13_gram84_right_eq : splitChild? row12112Orientation.signs box12112_13_gram84_run0 0 0 2 8 (-136710626180801) true = box12112_13_gram84_right := by decide +kernel

private def box12112_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram84_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_13_gram85_run0 : Option (Grid 12) := box12112_13_gram85_run0Rows.map Grid.ofRows
private theorem box12112_13_gram85_run0_eq : (box12112_13_gram84_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_13_gram85_run0 := by decide +kernel

private theorem box12112_13_gram85_run : box12112_13_gram84_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_13_gram85_run0 :=
  box12112_13_gram85_run0_eq

private def box12112_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram85_run0 0 0 2 3 (34875785829452) false).map Grid.toRows)
private def box12112_13_gram85_left : Option (Grid 12) := box12112_13_gram85_leftRows.map Grid.ofRows
private theorem box12112_13_gram85_left_eq : splitChild? row12112Orientation.signs box12112_13_gram85_run0 0 0 2 3 (34875785829452) false = box12112_13_gram85_left := by decide +kernel

private def box12112_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram85_run0 0 0 2 3 (34875785829452) true).map Grid.toRows)
private def box12112_13_gram85_right : Option (Grid 12) := box12112_13_gram85_rightRows.map Grid.ofRows
private theorem box12112_13_gram85_right_eq : splitChild? row12112Orientation.signs box12112_13_gram85_run0 0 0 2 3 (34875785829452) true = box12112_13_gram85_right := by decide +kernel

private def box12112_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram85_left.bind (run row12112Orientation.signs 3 0x958292712130))).map Grid.toRows)
private def box12112_13_gram86_run0 : Option (Grid 12) := box12112_13_gram86_run0Rows.map Grid.ofRows
private theorem box12112_13_gram86_run0_eq : (box12112_13_gram85_left.bind (run row12112Orientation.signs 3 0x958292712130)) = box12112_13_gram86_run0 := by decide +kernel

private theorem box12112_13_gram86_run : box12112_13_gram85_left.bind (run row12112Orientation.signs 3 0x958292712130) = box12112_13_gram86_run0 :=
  box12112_13_gram86_run0_eq

private def box12112_13_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram86_run0 0 0 3 6 (-69163065132597) false).map Grid.toRows)
private def box12112_13_gram86_left : Option (Grid 12) := box12112_13_gram86_leftRows.map Grid.ofRows
private theorem box12112_13_gram86_left_eq : splitChild? row12112Orientation.signs box12112_13_gram86_run0 0 0 3 6 (-69163065132597) false = box12112_13_gram86_left := by decide +kernel

private def box12112_13_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram86_run0 0 0 3 6 (-69163065132597) true).map Grid.toRows)
private def box12112_13_gram86_right : Option (Grid 12) := box12112_13_gram86_rightRows.map Grid.ofRows
private theorem box12112_13_gram86_right_eq : splitChild? row12112Orientation.signs box12112_13_gram86_run0 0 0 3 6 (-69163065132597) true = box12112_13_gram86_right := by decide +kernel

private def box12112_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram86_left.bind (run row12112Orientation.signs 7 0x9286869592859563936286326532))).map Grid.toRows)
private def box12112_13_gram87_run0 : Option (Grid 12) := box12112_13_gram87_run0Rows.map Grid.ofRows
private theorem box12112_13_gram87_run0_eq : (box12112_13_gram86_left.bind (run row12112Orientation.signs 7 0x9286869592859563936286326532)) = box12112_13_gram87_run0 := by decide +kernel

private theorem box12112_13_gram87_run : box12112_13_gram86_left.bind (run row12112Orientation.signs 7 0x9286869592859563936286326532) = box12112_13_gram87_run0 :=
  box12112_13_gram87_run0_eq

def box12112_13_gram87 : Tree 12 := .close 7 0x9286869592859563936286326532
private theorem box12112_13_gram87_checked : box12112_13_gram87.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram86_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram87_run (by decide +kernel)

private def box12112_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram86_right.bind (run row12112Orientation.signs 6 0x829692859563936286526532))).map Grid.toRows)
private def box12112_13_gram88_run0 : Option (Grid 12) := box12112_13_gram88_run0Rows.map Grid.ofRows
private theorem box12112_13_gram88_run0_eq : (box12112_13_gram86_right.bind (run row12112Orientation.signs 6 0x829692859563936286526532)) = box12112_13_gram88_run0 := by decide +kernel

private theorem box12112_13_gram88_run : box12112_13_gram86_right.bind (run row12112Orientation.signs 6 0x829692859563936286526532) = box12112_13_gram88_run0 :=
  box12112_13_gram88_run0_eq

def box12112_13_gram88 : Tree 12 := .close 6 0x829692859563936286526532
private theorem box12112_13_gram88_checked : box12112_13_gram88.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram86_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram88_run (by decide +kernel)

def box12112_13_gram86 : Tree 12 := .split 3 0x958292712130 3 6 (-69163065132597) box12112_13_gram87 box12112_13_gram88
private theorem box12112_13_gram86_checked : box12112_13_gram86.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram85_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram86_run box12112_13_gram86_left_eq box12112_13_gram86_right_eq box12112_13_gram87_checked box12112_13_gram88_checked

private def box12112_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram85_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130))).map Grid.toRows)
private def box12112_13_gram89_run0 : Option (Grid 12) := box12112_13_gram89_run0Rows.map Grid.ofRows
private theorem box12112_13_gram89_run0_eq : (box12112_13_gram85_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130)) = box12112_13_gram89_run0 := by decide +kernel

private theorem box12112_13_gram89_run : box12112_13_gram85_right.bind (run row12112Orientation.signs 6 0x829692639362863292712130) = box12112_13_gram89_run0 :=
  box12112_13_gram89_run0_eq

def box12112_13_gram89 : Tree 12 := .close 6 0x829692639362863292712130
private theorem box12112_13_gram89_checked : box12112_13_gram89.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram85_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram89_run (by decide +kernel)

def box12112_13_gram85 : Tree 12 := .split 1 0x7283 2 3 (34875785829452) box12112_13_gram86 box12112_13_gram89
private theorem box12112_13_gram85_checked : box12112_13_gram85.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram84_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram85_run box12112_13_gram85_left_eq box12112_13_gram85_right_eq box12112_13_gram86_checked box12112_13_gram89_checked

private theorem box12112_13_gram90_run : box12112_13_gram84_right.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram84_right :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram84_right

private def box12112_13_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram84_right 0 0 2 3 (34875785829452) false).map Grid.toRows)
private def box12112_13_gram90_left : Option (Grid 12) := box12112_13_gram90_leftRows.map Grid.ofRows
private theorem box12112_13_gram90_left_eq : splitChild? row12112Orientation.signs box12112_13_gram84_right 0 0 2 3 (34875785829452) false = box12112_13_gram90_left := by decide +kernel

private def box12112_13_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram84_right 0 0 2 3 (34875785829452) true).map Grid.toRows)
private def box12112_13_gram90_right : Option (Grid 12) := box12112_13_gram90_rightRows.map Grid.ofRows
private theorem box12112_13_gram90_right_eq : splitChild? row12112Orientation.signs box12112_13_gram84_right 0 0 2 3 (34875785829452) true = box12112_13_gram90_right := by decide +kernel

private def box12112_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram90_left.bind (run row12112Orientation.signs 3 0x928772835382))).map Grid.toRows)
private def box12112_13_gram91_run0 : Option (Grid 12) := box12112_13_gram91_run0Rows.map Grid.ofRows
private theorem box12112_13_gram91_run0_eq : (box12112_13_gram90_left.bind (run row12112Orientation.signs 3 0x928772835382)) = box12112_13_gram91_run0 := by decide +kernel

private theorem box12112_13_gram91_run : box12112_13_gram90_left.bind (run row12112Orientation.signs 3 0x928772835382) = box12112_13_gram91_run0 :=
  box12112_13_gram91_run0_eq

private def box12112_13_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram91_run0 0 0 3 6 (-69163065132597) false).map Grid.toRows)
private def box12112_13_gram91_left : Option (Grid 12) := box12112_13_gram91_leftRows.map Grid.ofRows
private theorem box12112_13_gram91_left_eq : splitChild? row12112Orientation.signs box12112_13_gram91_run0 0 0 3 6 (-69163065132597) false = box12112_13_gram91_left := by decide +kernel

private def box12112_13_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram91_run0 0 0 3 6 (-69163065132597) true).map Grid.toRows)
private def box12112_13_gram91_right : Option (Grid 12) := box12112_13_gram91_rightRows.map Grid.ofRows
private theorem box12112_13_gram91_right_eq : splitChild? row12112Orientation.signs box12112_13_gram91_run0 0 0 3 6 (-69163065132597) true = box12112_13_gram91_right := by decide +kernel

private def box12112_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram91_left.bind (run row12112Orientation.signs 6 0x829692859563936286326532))).map Grid.toRows)
private def box12112_13_gram92_run0 : Option (Grid 12) := box12112_13_gram92_run0Rows.map Grid.ofRows
private theorem box12112_13_gram92_run0_eq : (box12112_13_gram91_left.bind (run row12112Orientation.signs 6 0x829692859563936286326532)) = box12112_13_gram92_run0 := by decide +kernel

private theorem box12112_13_gram92_run : box12112_13_gram91_left.bind (run row12112Orientation.signs 6 0x829692859563936286326532) = box12112_13_gram92_run0 :=
  box12112_13_gram92_run0_eq

def box12112_13_gram92 : Tree 12 := .close 6 0x829692859563936286326532
private theorem box12112_13_gram92_checked : box12112_13_gram92.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram91_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram92_run (by decide +kernel)

private def box12112_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram91_right.bind (run row12112Orientation.signs 11 0x82969276928576838652659895869563936286326532))).map Grid.toRows)
private def box12112_13_gram93_run0 : Option (Grid 12) := box12112_13_gram93_run0Rows.map Grid.ofRows
private theorem box12112_13_gram93_run0_eq : (box12112_13_gram91_right.bind (run row12112Orientation.signs 11 0x82969276928576838652659895869563936286326532)) = box12112_13_gram93_run0 := by decide +kernel

private theorem box12112_13_gram93_run : box12112_13_gram91_right.bind (run row12112Orientation.signs 11 0x82969276928576838652659895869563936286326532) = box12112_13_gram93_run0 :=
  box12112_13_gram93_run0_eq

def box12112_13_gram93 : Tree 12 := .close 11 0x82969276928576838652659895869563936286326532
private theorem box12112_13_gram93_checked : box12112_13_gram93.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram91_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram93_run (by decide +kernel)

def box12112_13_gram91 : Tree 12 := .split 3 0x928772835382 3 6 (-69163065132597) box12112_13_gram92 box12112_13_gram93
private theorem box12112_13_gram91_checked : box12112_13_gram91.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram90_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram91_run box12112_13_gram91_left_eq box12112_13_gram91_right_eq box12112_13_gram92_checked box12112_13_gram93_checked

private def box12112_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram90_right.bind (run row12112Orientation.signs 15 0x986286528632659882969285956395629263936286526532927172832130))).map Grid.toRows)
private def box12112_13_gram94_run0 : Option (Grid 12) := box12112_13_gram94_run0Rows.map Grid.ofRows
private theorem box12112_13_gram94_run0_eq : (box12112_13_gram90_right.bind (run row12112Orientation.signs 15 0x986286528632659882969285956395629263936286526532927172832130)) = box12112_13_gram94_run0 := by decide +kernel

private theorem box12112_13_gram94_run : box12112_13_gram90_right.bind (run row12112Orientation.signs 15 0x986286528632659882969285956395629263936286526532927172832130) = box12112_13_gram94_run0 :=
  box12112_13_gram94_run0_eq

def box12112_13_gram94 : Tree 12 := .close 15 0x986286528632659882969285956395629263936286526532927172832130
private theorem box12112_13_gram94_checked : box12112_13_gram94.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram90_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram94_run (by decide +kernel)

def box12112_13_gram90 : Tree 12 := .split 0 0x0 2 3 (34875785829452) box12112_13_gram91 box12112_13_gram94
private theorem box12112_13_gram90_checked : box12112_13_gram90.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram84_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram90_run box12112_13_gram90_left_eq box12112_13_gram90_right_eq box12112_13_gram91_checked box12112_13_gram94_checked

def box12112_13_gram84 : Tree 12 := .split 2 0x86737263 2 8 (-136710626180801) box12112_13_gram85 box12112_13_gram90
private theorem box12112_13_gram84_checked : box12112_13_gram84.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram83_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram84_run box12112_13_gram84_left_eq box12112_13_gram84_right_eq box12112_13_gram85_checked box12112_13_gram90_checked

private def box12112_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram83_right.bind (run row12112Orientation.signs 3 0x726365326130))).map Grid.toRows)
private def box12112_13_gram95_run0 : Option (Grid 12) := box12112_13_gram95_run0Rows.map Grid.ofRows
private theorem box12112_13_gram95_run0_eq : (box12112_13_gram83_right.bind (run row12112Orientation.signs 3 0x726365326130)) = box12112_13_gram95_run0 := by decide +kernel

private theorem box12112_13_gram95_run : box12112_13_gram83_right.bind (run row12112Orientation.signs 3 0x726365326130) = box12112_13_gram95_run0 :=
  box12112_13_gram95_run0_eq

private def box12112_13_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram95_run0 0 0 2 8 (-136710626180801) false).map Grid.toRows)
private def box12112_13_gram95_left : Option (Grid 12) := box12112_13_gram95_leftRows.map Grid.ofRows
private theorem box12112_13_gram95_left_eq : splitChild? row12112Orientation.signs box12112_13_gram95_run0 0 0 2 8 (-136710626180801) false = box12112_13_gram95_left := by decide +kernel

private def box12112_13_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram95_run0 0 0 2 8 (-136710626180801) true).map Grid.toRows)
private def box12112_13_gram95_right : Option (Grid 12) := box12112_13_gram95_rightRows.map Grid.ofRows
private theorem box12112_13_gram95_right_eq : splitChild? row12112Orientation.signs box12112_13_gram95_run0 0 0 2 8 (-136710626180801) true = box12112_13_gram95_right := by decide +kernel

private def box12112_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram95_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_13_gram96_run0 : Option (Grid 12) := box12112_13_gram96_run0Rows.map Grid.ofRows
private theorem box12112_13_gram96_run0_eq : (box12112_13_gram95_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_13_gram96_run0 := by decide +kernel

private theorem box12112_13_gram96_run : box12112_13_gram95_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_13_gram96_run0 :=
  box12112_13_gram96_run0_eq

private def box12112_13_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram96_run0 0 0 2 3 (34875785829452) false).map Grid.toRows)
private def box12112_13_gram96_left : Option (Grid 12) := box12112_13_gram96_leftRows.map Grid.ofRows
private theorem box12112_13_gram96_left_eq : splitChild? row12112Orientation.signs box12112_13_gram96_run0 0 0 2 3 (34875785829452) false = box12112_13_gram96_left := by decide +kernel

private def box12112_13_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram96_run0 0 0 2 3 (34875785829452) true).map Grid.toRows)
private def box12112_13_gram96_right : Option (Grid 12) := box12112_13_gram96_rightRows.map Grid.ofRows
private theorem box12112_13_gram96_right_eq : splitChild? row12112Orientation.signs box12112_13_gram96_run0 0 0 2 3 (34875785829452) true = box12112_13_gram96_right := by decide +kernel

private def box12112_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram96_left.bind (run row12112Orientation.signs 3 0x865265322130))).map Grid.toRows)
private def box12112_13_gram97_run0 : Option (Grid 12) := box12112_13_gram97_run0Rows.map Grid.ofRows
private theorem box12112_13_gram97_run0_eq : (box12112_13_gram96_left.bind (run row12112Orientation.signs 3 0x865265322130)) = box12112_13_gram97_run0 := by decide +kernel

private theorem box12112_13_gram97_run : box12112_13_gram96_left.bind (run row12112Orientation.signs 3 0x865265322130) = box12112_13_gram97_run0 :=
  box12112_13_gram97_run0_eq

private def box12112_13_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram97_run0 0 0 3 6 (-45203326035237) false).map Grid.toRows)
private def box12112_13_gram97_left : Option (Grid 12) := box12112_13_gram97_leftRows.map Grid.ofRows
private theorem box12112_13_gram97_left_eq : splitChild? row12112Orientation.signs box12112_13_gram97_run0 0 0 3 6 (-45203326035237) false = box12112_13_gram97_left := by decide +kernel

private def box12112_13_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram97_run0 0 0 3 6 (-45203326035237) true).map Grid.toRows)
private def box12112_13_gram97_right : Option (Grid 12) := box12112_13_gram97_rightRows.map Grid.ofRows
private theorem box12112_13_gram97_right_eq : splitChild? row12112Orientation.signs box12112_13_gram97_run0 0 0 3 6 (-45203326035237) true = box12112_13_gram97_right := by decide +kernel

private def box12112_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram97_left.bind (run row12112Orientation.signs 2 0x93629271))).map Grid.toRows)
private def box12112_13_gram98_run0 : Option (Grid 12) := box12112_13_gram98_run0Rows.map Grid.ofRows
private theorem box12112_13_gram98_run0_eq : (box12112_13_gram97_left.bind (run row12112Orientation.signs 2 0x93629271)) = box12112_13_gram98_run0 := by decide +kernel

private theorem box12112_13_gram98_run : box12112_13_gram97_left.bind (run row12112Orientation.signs 2 0x93629271) = box12112_13_gram98_run0 :=
  box12112_13_gram98_run0_eq

private def box12112_13_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram98_run0 0 0 2 8 (-148321177565175) false).map Grid.toRows)
private def box12112_13_gram98_left : Option (Grid 12) := box12112_13_gram98_leftRows.map Grid.ofRows
private theorem box12112_13_gram98_left_eq : splitChild? row12112Orientation.signs box12112_13_gram98_run0 0 0 2 8 (-148321177565175) false = box12112_13_gram98_left := by decide +kernel

private def box12112_13_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram98_run0 0 0 2 8 (-148321177565175) true).map Grid.toRows)
private def box12112_13_gram98_right : Option (Grid 12) := box12112_13_gram98_rightRows.map Grid.ofRows
private theorem box12112_13_gram98_right_eq : splitChild? row12112Orientation.signs box12112_13_gram98_run0 0 0 2 8 (-148321177565175) true = box12112_13_gram98_right := by decide +kernel

private def box12112_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram98_left.bind (run row12112Orientation.signs 6 0x917292769286768372838632))).map Grid.toRows)
private def box12112_13_gram99_run0 : Option (Grid 12) := box12112_13_gram99_run0Rows.map Grid.ofRows
private theorem box12112_13_gram99_run0_eq : (box12112_13_gram98_left.bind (run row12112Orientation.signs 6 0x917292769286768372838632)) = box12112_13_gram99_run0 := by decide +kernel

private theorem box12112_13_gram99_run : box12112_13_gram98_left.bind (run row12112Orientation.signs 6 0x917292769286768372838632) = box12112_13_gram99_run0 :=
  box12112_13_gram99_run0_eq

private def box12112_13_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram99_run0 0 0 2 3 (27740449083257) false).map Grid.toRows)
private def box12112_13_gram99_left : Option (Grid 12) := box12112_13_gram99_leftRows.map Grid.ofRows
private theorem box12112_13_gram99_left_eq : splitChild? row12112Orientation.signs box12112_13_gram99_run0 0 0 2 3 (27740449083257) false = box12112_13_gram99_left := by decide +kernel

private def box12112_13_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram99_run0 0 0 2 3 (27740449083257) true).map Grid.toRows)
private def box12112_13_gram99_right : Option (Grid 12) := box12112_13_gram99_rightRows.map Grid.ofRows
private theorem box12112_13_gram99_right_eq : splitChild? row12112Orientation.signs box12112_13_gram99_run0 0 0 2 3 (27740449083257) true = box12112_13_gram99_right := by decide +kernel

private def box12112_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram99_left.bind (run row12112Orientation.signs 4 0x9285956353826532))).map Grid.toRows)
private def box12112_13_gram100_run0 : Option (Grid 12) := box12112_13_gram100_run0Rows.map Grid.ofRows
private theorem box12112_13_gram100_run0_eq : (box12112_13_gram99_left.bind (run row12112Orientation.signs 4 0x9285956353826532)) = box12112_13_gram100_run0 := by decide +kernel

private theorem box12112_13_gram100_run : box12112_13_gram99_left.bind (run row12112Orientation.signs 4 0x9285956353826532) = box12112_13_gram100_run0 :=
  box12112_13_gram100_run0_eq

def box12112_13_gram100 : Tree 12 := .close 4 0x9285956353826532
private theorem box12112_13_gram100_checked : box12112_13_gram100.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram99_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram100_run (by decide +kernel)

private def box12112_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram99_right.bind (run row12112Orientation.signs 5 0x98639362863292712130))).map Grid.toRows)
private def box12112_13_gram101_run0 : Option (Grid 12) := box12112_13_gram101_run0Rows.map Grid.ofRows
private theorem box12112_13_gram101_run0_eq : (box12112_13_gram99_right.bind (run row12112Orientation.signs 5 0x98639362863292712130)) = box12112_13_gram101_run0 := by decide +kernel

private theorem box12112_13_gram101_run : box12112_13_gram99_right.bind (run row12112Orientation.signs 5 0x98639362863292712130) = box12112_13_gram101_run0 :=
  box12112_13_gram101_run0_eq

def box12112_13_gram101 : Tree 12 := .close 5 0x98639362863292712130
private theorem box12112_13_gram101_checked : box12112_13_gram101.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram99_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram101_run (by decide +kernel)

def box12112_13_gram99 : Tree 12 := .split 6 0x917292769286768372838632 2 3 (27740449083257) box12112_13_gram100 box12112_13_gram101
private theorem box12112_13_gram99_checked : box12112_13_gram99.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram98_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram99_run box12112_13_gram99_left_eq box12112_13_gram99_right_eq box12112_13_gram100_checked box12112_13_gram101_checked

private def box12112_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram98_right.bind (run row12112Orientation.signs 8 0x92869276928576837283956353828632))).map Grid.toRows)
private def box12112_13_gram102_run0 : Option (Grid 12) := box12112_13_gram102_run0Rows.map Grid.ofRows
private theorem box12112_13_gram102_run0_eq : (box12112_13_gram98_right.bind (run row12112Orientation.signs 8 0x92869276928576837283956353828632)) = box12112_13_gram102_run0 := by decide +kernel

private theorem box12112_13_gram102_run : box12112_13_gram98_right.bind (run row12112Orientation.signs 8 0x92869276928576837283956353828632) = box12112_13_gram102_run0 :=
  box12112_13_gram102_run0_eq

def box12112_13_gram102 : Tree 12 := .close 8 0x92869276928576837283956353828632
private theorem box12112_13_gram102_checked : box12112_13_gram102.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram98_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram102_run (by decide +kernel)

def box12112_13_gram98 : Tree 12 := .split 2 0x93629271 2 8 (-148321177565175) box12112_13_gram99 box12112_13_gram102
private theorem box12112_13_gram98_checked : box12112_13_gram98.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram97_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram98_run box12112_13_gram98_left_eq box12112_13_gram98_right_eq box12112_13_gram99_checked box12112_13_gram102_checked

private def box12112_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram97_right.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_13_gram103_run0 : Option (Grid 12) := box12112_13_gram103_run0Rows.map Grid.ofRows
private theorem box12112_13_gram103_run0_eq : (box12112_13_gram97_right.bind (run row12112Orientation.signs 1 0x6132)) = box12112_13_gram103_run0 := by decide +kernel

private theorem box12112_13_gram103_run : box12112_13_gram97_right.bind (run row12112Orientation.signs 1 0x6132) = box12112_13_gram103_run0 :=
  box12112_13_gram103_run0_eq

private def box12112_13_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram103_run0 0 0 2 8 (-148321177565175) false).map Grid.toRows)
private def box12112_13_gram103_left : Option (Grid 12) := box12112_13_gram103_leftRows.map Grid.ofRows
private theorem box12112_13_gram103_left_eq : splitChild? row12112Orientation.signs box12112_13_gram103_run0 0 0 2 8 (-148321177565175) false = box12112_13_gram103_left := by decide +kernel

private def box12112_13_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram103_run0 0 0 2 8 (-148321177565175) true).map Grid.toRows)
private def box12112_13_gram103_right : Option (Grid 12) := box12112_13_gram103_rightRows.map Grid.ofRows
private theorem box12112_13_gram103_right_eq : splitChild? row12112Orientation.signs box12112_13_gram103_run0 0 0 2 8 (-148321177565175) true = box12112_13_gram103_right := by decide +kernel

private def box12112_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram103_left.bind (run row12112Orientation.signs 2 0x71327283))).map Grid.toRows)
private def box12112_13_gram104_run0 : Option (Grid 12) := box12112_13_gram104_run0Rows.map Grid.ofRows
private theorem box12112_13_gram104_run0_eq : (box12112_13_gram103_left.bind (run row12112Orientation.signs 2 0x71327283)) = box12112_13_gram104_run0 := by decide +kernel

private theorem box12112_13_gram104_run : box12112_13_gram103_left.bind (run row12112Orientation.signs 2 0x71327283) = box12112_13_gram104_run0 :=
  box12112_13_gram104_run0_eq

private def box12112_13_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram104_run0 0 0 2 3 (27740449083257) false).map Grid.toRows)
private def box12112_13_gram104_left : Option (Grid 12) := box12112_13_gram104_leftRows.map Grid.ofRows
private theorem box12112_13_gram104_left_eq : splitChild? row12112Orientation.signs box12112_13_gram104_run0 0 0 2 3 (27740449083257) false = box12112_13_gram104_left := by decide +kernel

private def box12112_13_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram104_run0 0 0 2 3 (27740449083257) true).map Grid.toRows)
private def box12112_13_gram104_right : Option (Grid 12) := box12112_13_gram104_rightRows.map Grid.ofRows
private theorem box12112_13_gram104_right_eq : splitChild? row12112Orientation.signs box12112_13_gram104_run0 0 0 2 3 (27740449083257) true = box12112_13_gram104_right := by decide +kernel

private def box12112_13_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram104_left.bind (run row12112Orientation.signs 10 0x9862863282969263928692839362863292712130))).map Grid.toRows)
private def box12112_13_gram105_run0 : Option (Grid 12) := box12112_13_gram105_run0Rows.map Grid.ofRows
private theorem box12112_13_gram105_run0_eq : (box12112_13_gram104_left.bind (run row12112Orientation.signs 10 0x9862863282969263928692839362863292712130)) = box12112_13_gram105_run0 := by decide +kernel

private theorem box12112_13_gram105_run : box12112_13_gram104_left.bind (run row12112Orientation.signs 10 0x9862863282969263928692839362863292712130) = box12112_13_gram105_run0 :=
  box12112_13_gram105_run0_eq

def box12112_13_gram105 : Tree 12 := .close 10 0x9862863282969263928692839362863292712130
private theorem box12112_13_gram105_checked : box12112_13_gram105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram104_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram105_run (by decide +kernel)

private def box12112_13_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram104_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130))).map Grid.toRows)
private def box12112_13_gram106_run0 : Option (Grid 12) := box12112_13_gram106_run0Rows.map Grid.ofRows
private theorem box12112_13_gram106_run0_eq : (box12112_13_gram104_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130)) = box12112_13_gram106_run0 := by decide +kernel

private theorem box12112_13_gram106_run : box12112_13_gram104_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130) = box12112_13_gram106_run0 :=
  box12112_13_gram106_run0_eq

def box12112_13_gram106 : Tree 12 := .close 7 0x8296928692639362863292712130
private theorem box12112_13_gram106_checked : box12112_13_gram106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram104_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram106_run (by decide +kernel)

def box12112_13_gram104 : Tree 12 := .split 2 0x71327283 2 3 (27740449083257) box12112_13_gram105 box12112_13_gram106
private theorem box12112_13_gram104_checked : box12112_13_gram104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram103_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram104_run box12112_13_gram104_left_eq box12112_13_gram104_right_eq box12112_13_gram105_checked box12112_13_gram106_checked

private def box12112_13_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram103_right.bind (run row12112Orientation.signs 24 0xb194b983b873b963b3729172b9629362b132729676b3b2639263b3729283b263b163b37293629286b276768372838632))).map Grid.toRows)
private def box12112_13_gram107_run0 : Option (Grid 12) := box12112_13_gram107_run0Rows.map Grid.ofRows
private theorem box12112_13_gram107_run0_eq : (box12112_13_gram103_right.bind (run row12112Orientation.signs 24 0xb194b983b873b963b3729172b9629362b132729676b3b2639263b3729283b263b163b37293629286b276768372838632)) = box12112_13_gram107_run0 := by decide +kernel

private theorem box12112_13_gram107_run : box12112_13_gram103_right.bind (run row12112Orientation.signs 24 0xb194b983b873b963b3729172b9629362b132729676b3b2639263b3729283b263b163b37293629286b276768372838632) = box12112_13_gram107_run0 :=
  box12112_13_gram107_run0_eq

def box12112_13_gram107 : Tree 12 := .close 24 0xb194b983b873b963b3729172b9629362b132729676b3b2639263b3729283b263b163b37293629286b276768372838632
private theorem box12112_13_gram107_checked : box12112_13_gram107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram103_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram107_run (by decide +kernel)

def box12112_13_gram103 : Tree 12 := .split 1 0x6132 2 8 (-148321177565175) box12112_13_gram104 box12112_13_gram107
private theorem box12112_13_gram103_checked : box12112_13_gram103.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram97_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram103_run box12112_13_gram103_left_eq box12112_13_gram103_right_eq box12112_13_gram104_checked box12112_13_gram107_checked

def box12112_13_gram97 : Tree 12 := .split 3 0x865265322130 3 6 (-45203326035237) box12112_13_gram98 box12112_13_gram103
private theorem box12112_13_gram97_checked : box12112_13_gram97.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram96_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram97_run box12112_13_gram97_left_eq box12112_13_gram97_right_eq box12112_13_gram98_checked box12112_13_gram103_checked

private def box12112_13_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram96_right.bind (run row12112Orientation.signs 12 0x926395829271713272839183726393628632813292712130))).map Grid.toRows)
private def box12112_13_gram108_run0 : Option (Grid 12) := box12112_13_gram108_run0Rows.map Grid.ofRows
private theorem box12112_13_gram108_run0_eq : (box12112_13_gram96_right.bind (run row12112Orientation.signs 12 0x926395829271713272839183726393628632813292712130)) = box12112_13_gram108_run0 := by decide +kernel

private theorem box12112_13_gram108_run : box12112_13_gram96_right.bind (run row12112Orientation.signs 12 0x926395829271713272839183726393628632813292712130) = box12112_13_gram108_run0 :=
  box12112_13_gram108_run0_eq

private def box12112_13_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram108_run0 0 0 3 6 (-45203326035237) false).map Grid.toRows)
private def box12112_13_gram108_left : Option (Grid 12) := box12112_13_gram108_leftRows.map Grid.ofRows
private theorem box12112_13_gram108_left_eq : splitChild? row12112Orientation.signs box12112_13_gram108_run0 0 0 3 6 (-45203326035237) false = box12112_13_gram108_left := by decide +kernel

private def box12112_13_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram108_run0 0 0 3 6 (-45203326035237) true).map Grid.toRows)
private def box12112_13_gram108_right : Option (Grid 12) := box12112_13_gram108_rightRows.map Grid.ofRows
private theorem box12112_13_gram108_right_eq : splitChild? row12112Orientation.signs box12112_13_gram108_run0 0 0 3 6 (-45203326035237) true = box12112_13_gram108_right := by decide +kernel

private def box12112_13_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram108_left.bind (run row12112Orientation.signs 7 0x9286869592859563956286326532))).map Grid.toRows)
private def box12112_13_gram109_run0 : Option (Grid 12) := box12112_13_gram109_run0Rows.map Grid.ofRows
private theorem box12112_13_gram109_run0_eq : (box12112_13_gram108_left.bind (run row12112Orientation.signs 7 0x9286869592859563956286326532)) = box12112_13_gram109_run0 := by decide +kernel

private theorem box12112_13_gram109_run : box12112_13_gram108_left.bind (run row12112Orientation.signs 7 0x9286869592859563956286326532) = box12112_13_gram109_run0 :=
  box12112_13_gram109_run0_eq

def box12112_13_gram109 : Tree 12 := .close 7 0x9286869592859563956286326532
private theorem box12112_13_gram109_checked : box12112_13_gram109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram108_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram109_run (by decide +kernel)

private def box12112_13_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram108_right.bind (run row12112Orientation.signs 3 0x926386526532))).map Grid.toRows)
private def box12112_13_gram110_run0 : Option (Grid 12) := box12112_13_gram110_run0Rows.map Grid.ofRows
private theorem box12112_13_gram110_run0_eq : (box12112_13_gram108_right.bind (run row12112Orientation.signs 3 0x926386526532)) = box12112_13_gram110_run0 := by decide +kernel

private theorem box12112_13_gram110_run : box12112_13_gram108_right.bind (run row12112Orientation.signs 3 0x926386526532) = box12112_13_gram110_run0 :=
  box12112_13_gram110_run0_eq

private def box12112_13_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram110_run0 0 0 2 8 (-148321177565175) false).map Grid.toRows)
private def box12112_13_gram110_left : Option (Grid 12) := box12112_13_gram110_leftRows.map Grid.ofRows
private theorem box12112_13_gram110_left_eq : splitChild? row12112Orientation.signs box12112_13_gram110_run0 0 0 2 8 (-148321177565175) false = box12112_13_gram110_left := by decide +kernel

private def box12112_13_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram110_run0 0 0 2 8 (-148321177565175) true).map Grid.toRows)
private def box12112_13_gram110_right : Option (Grid 12) := box12112_13_gram110_rightRows.map Grid.ofRows
private theorem box12112_13_gram110_right_eq : splitChild? row12112Orientation.signs box12112_13_gram110_run0 0 0 2 8 (-148321177565175) true = box12112_13_gram110_right := by decide +kernel

private def box12112_13_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram110_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_13_gram111_run0 : Option (Grid 12) := box12112_13_gram111_run0Rows.map Grid.ofRows
private theorem box12112_13_gram111_run0_eq : (box12112_13_gram110_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_13_gram111_run0 := by decide +kernel

private theorem box12112_13_gram111_run : box12112_13_gram110_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_13_gram111_run0 :=
  box12112_13_gram111_run0_eq

def box12112_13_gram111 : Tree 12 := .close 2 0x82968632
private theorem box12112_13_gram111_checked : box12112_13_gram111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram110_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram111_run (by decide +kernel)

private def box12112_13_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram110_right.bind (run row12112Orientation.signs 13 0x9286928595638692658295629362863282969286869292868652))).map Grid.toRows)
private def box12112_13_gram112_run0 : Option (Grid 12) := box12112_13_gram112_run0Rows.map Grid.ofRows
private theorem box12112_13_gram112_run0_eq : (box12112_13_gram110_right.bind (run row12112Orientation.signs 13 0x9286928595638692658295629362863282969286869292868652)) = box12112_13_gram112_run0 := by decide +kernel

private theorem box12112_13_gram112_run : box12112_13_gram110_right.bind (run row12112Orientation.signs 13 0x9286928595638692658295629362863282969286869292868652) = box12112_13_gram112_run0 :=
  box12112_13_gram112_run0_eq

def box12112_13_gram112 : Tree 12 := .close 13 0x9286928595638692658295629362863282969286869292868652
private theorem box12112_13_gram112_checked : box12112_13_gram112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram110_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram112_run (by decide +kernel)

def box12112_13_gram110 : Tree 12 := .split 3 0x926386526532 2 8 (-148321177565175) box12112_13_gram111 box12112_13_gram112
private theorem box12112_13_gram110_checked : box12112_13_gram110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram108_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram110_run box12112_13_gram110_left_eq box12112_13_gram110_right_eq box12112_13_gram111_checked box12112_13_gram112_checked

def box12112_13_gram108 : Tree 12 := .split 12 0x926395829271713272839183726393628632813292712130 3 6 (-45203326035237) box12112_13_gram109 box12112_13_gram110
private theorem box12112_13_gram108_checked : box12112_13_gram108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram96_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram108_run box12112_13_gram108_left_eq box12112_13_gram108_right_eq box12112_13_gram109_checked box12112_13_gram110_checked

def box12112_13_gram96 : Tree 12 := .split 1 0x7283 2 3 (34875785829452) box12112_13_gram97 box12112_13_gram108
private theorem box12112_13_gram96_checked : box12112_13_gram96.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram95_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram96_run box12112_13_gram96_left_eq box12112_13_gram96_right_eq box12112_13_gram97_checked box12112_13_gram108_checked

private def box12112_13_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram95_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_13_gram113_run0 : Option (Grid 12) := box12112_13_gram113_run0Rows.map Grid.ofRows
private theorem box12112_13_gram113_run0_eq : (box12112_13_gram95_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_13_gram113_run0 := by decide +kernel

private theorem box12112_13_gram113_run : box12112_13_gram95_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_13_gram113_run0 :=
  box12112_13_gram113_run0_eq

private def box12112_13_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram113_run0 0 0 2 3 (34875785829452) false).map Grid.toRows)
private def box12112_13_gram113_left : Option (Grid 12) := box12112_13_gram113_leftRows.map Grid.ofRows
private theorem box12112_13_gram113_left_eq : splitChild? row12112Orientation.signs box12112_13_gram113_run0 0 0 2 3 (34875785829452) false = box12112_13_gram113_left := by decide +kernel

private def box12112_13_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram113_run0 0 0 2 3 (34875785829452) true).map Grid.toRows)
private def box12112_13_gram113_right : Option (Grid 12) := box12112_13_gram113_rightRows.map Grid.ofRows
private theorem box12112_13_gram113_right_eq : splitChild? row12112Orientation.signs box12112_13_gram113_run0 0 0 2 3 (34875785829452) true = box12112_13_gram113_right := by decide +kernel

private def box12112_13_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram113_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a154b873b832b532b432b132423154bab3874296b873b263b453645343b24251431054bab387b832b532b43242514031431054bab387b873b263b832b532b43240314310b387b873b263b372b83240314310b263b37240314298b2639263b37243819283b263b37293628132513242109286b276b165768372838163516353825162863261322130))).map Grid.toRows)
private def box12112_13_gram114_run0 : Option (Grid 12) := box12112_13_gram114_run0Rows.map Grid.ofRows
private theorem box12112_13_gram114_run0_eq : (box12112_13_gram113_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a154b873b832b532b432b132423154bab3874296b873b263b453645343b24251431054bab387b832b532b43242514031431054bab387b873b263b832b532b43240314310b387b873b263b372b83240314310b263b37240314298b2639263b37243819283b263b37293628132513242109286b276b165768372838163516353825162863261322130)) = box12112_13_gram114_run0 := by decide +kernel

private def box12112_13_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram114_run0.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a154b873b832b532b432b132423154bab3874296b873b263b453645343b24251431054bab387b832b532b43242514031431054bab387b873b263b832b532b43240314310b387b873))).map Grid.toRows)
private def box12112_13_gram114_run32 : Option (Grid 12) := box12112_13_gram114_run32Rows.map Grid.ofRows
private theorem box12112_13_gram114_run32_eq : (box12112_13_gram114_run0.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a4a154b873b832b532b432b132423154bab3874296b873b263b453645343b24251431054bab387b832b532b43242514031431054bab387b873b263b832b532b43240314310b387b873)) = box12112_13_gram114_run32 := by decide +kernel

private def box12112_13_gram114_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram114_run32.bind (run row12112Orientation.signs 8 0x51baa1b8a8b5b1a4a154b873b832b532))).map Grid.toRows)
private def box12112_13_gram114_run64 : Option (Grid 12) := box12112_13_gram114_run64Rows.map Grid.ofRows
private theorem box12112_13_gram114_run64_eq : (box12112_13_gram114_run32.bind (run row12112Orientation.signs 8 0x51baa1b8a8b5b1a4a154b873b832b532)) = box12112_13_gram114_run64 := by decide +kernel

private theorem box12112_13_gram114_run : box12112_13_gram113_left.bind (run row12112Orientation.signs 72 0x51baa1b8a8b5b1a4a154b873b832b532b432b132423154bab3874296b873b263b453645343b24251431054bab387b832b532b43242514031431054bab387b873b263b832b532b43240314310b387b873b263b372b83240314310b263b37240314298b2639263b37243819283b263b37293628132513242109286b276b165768372838163516353825162863261322130) = box12112_13_gram114_run64 :=
  run_from_eq row12112Orientation.signs 32 40 0x51baa1b8a8b5b1a4a154b873b832b532b432b132423154bab3874296b873b263b453645343b24251431054bab387b832b532b43242514031431054bab387b873b263b832b532b43240314310b387b873b263b372b83240314310b263b37240314298b2639263b37243819283b263b37293628132513242109286b276b165768372838163516353825162863261322130 box12112_13_gram114_run0_eq (run_from_eq row12112Orientation.signs 32 8 0x51baa1b8a8b5b1a4a154b873b832b532b432b132423154bab3874296b873b263b453645343b24251431054bab387b832b532b43242514031431054bab387b873b263b832b532b43240314310b387b873 box12112_13_gram114_run32_eq (box12112_13_gram114_run64_eq))

def box12112_13_gram114 : Tree 12 := .close 72 0x51baa1b8a8b5b1a4a154b873b832b532b432b132423154bab3874296b873b263b453645343b24251431054bab387b832b532b43242514031431054bab387b873b263b832b532b43240314310b387b873b263b372b83240314310b263b37240314298b2639263b37243819283b263b37293628132513242109286b276b165768372838163516353825162863261322130
private theorem box12112_13_gram114_checked : box12112_13_gram114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram113_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram114_run (by decide +kernel)

private def box12112_13_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram113_right.bind (run row12112Orientation.signs 7 0x9271728381635162863261322130))).map Grid.toRows)
private def box12112_13_gram115_run0 : Option (Grid 12) := box12112_13_gram115_run0Rows.map Grid.ofRows
private theorem box12112_13_gram115_run0_eq : (box12112_13_gram113_right.bind (run row12112Orientation.signs 7 0x9271728381635162863261322130)) = box12112_13_gram115_run0 := by decide +kernel

private theorem box12112_13_gram115_run : box12112_13_gram113_right.bind (run row12112Orientation.signs 7 0x9271728381635162863261322130) = box12112_13_gram115_run0 :=
  box12112_13_gram115_run0_eq

private def box12112_13_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram115_run0 0 0 3 6 (-45203326035237) false).map Grid.toRows)
private def box12112_13_gram115_left : Option (Grid 12) := box12112_13_gram115_leftRows.map Grid.ofRows
private theorem box12112_13_gram115_left_eq : splitChild? row12112Orientation.signs box12112_13_gram115_run0 0 0 3 6 (-45203326035237) false = box12112_13_gram115_left := by decide +kernel

private def box12112_13_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram115_run0 0 0 3 6 (-45203326035237) true).map Grid.toRows)
private def box12112_13_gram115_right : Option (Grid 12) := box12112_13_gram115_rightRows.map Grid.ofRows
private theorem box12112_13_gram115_right_eq : splitChild? row12112Orientation.signs box12112_13_gram115_run0 0 0 3 6 (-45203326035237) true = box12112_13_gram115_right := by decide +kernel

private def box12112_13_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram115_left.bind (run row12112Orientation.signs 16 0x8296928692859563865265985398956395829562936292869263936286326532))).map Grid.toRows)
private def box12112_13_gram116_run0 : Option (Grid 12) := box12112_13_gram116_run0Rows.map Grid.ofRows
private theorem box12112_13_gram116_run0_eq : (box12112_13_gram115_left.bind (run row12112Orientation.signs 16 0x8296928692859563865265985398956395829562936292869263936286326532)) = box12112_13_gram116_run0 := by decide +kernel

private theorem box12112_13_gram116_run : box12112_13_gram115_left.bind (run row12112Orientation.signs 16 0x8296928692859563865265985398956395829562936292869263936286326532) = box12112_13_gram116_run0 :=
  box12112_13_gram116_run0_eq

def box12112_13_gram116 : Tree 12 := .close 16 0x8296928692859563865265985398956395829562936292869263936286326532
private theorem box12112_13_gram116_checked : box12112_13_gram116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram115_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram116_run (by decide +kernel)

private def box12112_13_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram115_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b276b16576838632))).map Grid.toRows)
private def box12112_13_gram117_run0 : Option (Grid 12) := box12112_13_gram117_run0Rows.map Grid.ofRows
private theorem box12112_13_gram117_run0_eq : (box12112_13_gram115_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b276b16576838632)) = box12112_13_gram117_run0 := by decide +kernel

private theorem box12112_13_gram117_run : box12112_13_gram115_right.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b276b16576838632) = box12112_13_gram117_run0 :=
  box12112_13_gram117_run0_eq

private def box12112_13_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram117_run0 0 0 2 8 (-125100074796427) false).map Grid.toRows)
private def box12112_13_gram117_left : Option (Grid 12) := box12112_13_gram117_leftRows.map Grid.ofRows
private theorem box12112_13_gram117_left_eq : splitChild? row12112Orientation.signs box12112_13_gram117_run0 0 0 2 8 (-125100074796427) false = box12112_13_gram117_left := by decide +kernel

private def box12112_13_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram117_run0 0 0 2 8 (-125100074796427) true).map Grid.toRows)
private def box12112_13_gram117_right : Option (Grid 12) := box12112_13_gram117_rightRows.map Grid.ofRows
private theorem box12112_13_gram117_right_eq : splitChild? row12112Orientation.signs box12112_13_gram117_run0 0 0 2 8 (-125100074796427) true = box12112_13_gram117_right := by decide +kernel

private def box12112_13_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram117_left.bind (run row12112Orientation.signs 12 0xb1a5a194b563b37291726532b13251329286728353828632))).map Grid.toRows)
private def box12112_13_gram118_run0 : Option (Grid 12) := box12112_13_gram118_run0Rows.map Grid.ofRows
private theorem box12112_13_gram118_run0_eq : (box12112_13_gram117_left.bind (run row12112Orientation.signs 12 0xb1a5a194b563b37291726532b13251329286728353828632)) = box12112_13_gram118_run0 := by decide +kernel

private theorem box12112_13_gram118_run : box12112_13_gram117_left.bind (run row12112Orientation.signs 12 0xb1a5a194b563b37291726532b13251329286728353828632) = box12112_13_gram118_run0 :=
  box12112_13_gram118_run0_eq

def box12112_13_gram118 : Tree 12 := .close 12 0xb1a5a194b563b37291726532b13251329286728353828632
private theorem box12112_13_gram118_checked : box12112_13_gram118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram117_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram118_run (by decide +kernel)

private def box12112_13_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram117_right.bind (run row12112Orientation.signs 17 0xb1a5a194b5639182b3726532b1325132b38792867283b8735382b372b83286328132))).map Grid.toRows)
private def box12112_13_gram119_run0 : Option (Grid 12) := box12112_13_gram119_run0Rows.map Grid.ofRows
private theorem box12112_13_gram119_run0_eq : (box12112_13_gram117_right.bind (run row12112Orientation.signs 17 0xb1a5a194b5639182b3726532b1325132b38792867283b8735382b372b83286328132)) = box12112_13_gram119_run0 := by decide +kernel

private theorem box12112_13_gram119_run : box12112_13_gram117_right.bind (run row12112Orientation.signs 17 0xb1a5a194b5639182b3726532b1325132b38792867283b8735382b372b83286328132) = box12112_13_gram119_run0 :=
  box12112_13_gram119_run0_eq

def box12112_13_gram119 : Tree 12 := .close 17 0xb1a5a194b5639182b3726532b1325132b38792867283b8735382b372b83286328132
private theorem box12112_13_gram119_checked : box12112_13_gram119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram117_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram119_run (by decide +kernel)

def box12112_13_gram117 : Tree 12 := .split 10 0xb263b372b263b372b263b372b276b16576838632 2 8 (-125100074796427) box12112_13_gram118 box12112_13_gram119
private theorem box12112_13_gram117_checked : box12112_13_gram117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram115_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram117_run box12112_13_gram117_left_eq box12112_13_gram117_right_eq box12112_13_gram118_checked box12112_13_gram119_checked

def box12112_13_gram115 : Tree 12 := .split 7 0x9271728381635162863261322130 3 6 (-45203326035237) box12112_13_gram116 box12112_13_gram117
private theorem box12112_13_gram115_checked : box12112_13_gram115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram113_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram115_run box12112_13_gram115_left_eq box12112_13_gram115_right_eq box12112_13_gram116_checked box12112_13_gram117_checked

def box12112_13_gram113 : Tree 12 := .split 1 0x8652 2 3 (34875785829452) box12112_13_gram114 box12112_13_gram115
private theorem box12112_13_gram113_checked : box12112_13_gram113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram95_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram113_run box12112_13_gram113_left_eq box12112_13_gram113_right_eq box12112_13_gram114_checked box12112_13_gram115_checked

def box12112_13_gram95 : Tree 12 := .split 3 0x726365326130 2 8 (-136710626180801) box12112_13_gram96 box12112_13_gram113
private theorem box12112_13_gram95_checked : box12112_13_gram95.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram83_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram95_run box12112_13_gram95_left_eq box12112_13_gram95_right_eq box12112_13_gram96_checked box12112_13_gram113_checked

def box12112_13_gram83 : Tree 12 := .split 1 0x6032 3 6 (-57183195583917) box12112_13_gram84 box12112_13_gram95
private theorem box12112_13_gram83_checked : box12112_13_gram83.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram82_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram83_run box12112_13_gram83_left_eq box12112_13_gram83_right_eq box12112_13_gram84_checked box12112_13_gram95_checked

private def box12112_13_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram82_right.bind (run row12112Orientation.signs 5 0x92719172728372632130))).map Grid.toRows)
private def box12112_13_gram120_run0 : Option (Grid 12) := box12112_13_gram120_run0Rows.map Grid.ofRows
private theorem box12112_13_gram120_run0_eq : (box12112_13_gram82_right.bind (run row12112Orientation.signs 5 0x92719172728372632130)) = box12112_13_gram120_run0 := by decide +kernel

private theorem box12112_13_gram120_run : box12112_13_gram82_right.bind (run row12112Orientation.signs 5 0x92719172728372632130) = box12112_13_gram120_run0 :=
  box12112_13_gram120_run0_eq

private def box12112_13_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram120_run0 0 0 3 6 (-57183195583917) false).map Grid.toRows)
private def box12112_13_gram120_left : Option (Grid 12) := box12112_13_gram120_leftRows.map Grid.ofRows
private theorem box12112_13_gram120_left_eq : splitChild? row12112Orientation.signs box12112_13_gram120_run0 0 0 3 6 (-57183195583917) false = box12112_13_gram120_left := by decide +kernel

private def box12112_13_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram120_run0 0 0 3 6 (-57183195583917) true).map Grid.toRows)
private def box12112_13_gram120_right : Option (Grid 12) := box12112_13_gram120_rightRows.map Grid.ofRows
private theorem box12112_13_gram120_right_eq : splitChild? row12112Orientation.signs box12112_13_gram120_run0 0 0 3 6 (-57183195583917) true = box12112_13_gram120_right := by decide +kernel

private def box12112_13_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram120_left.bind (run row12112Orientation.signs 22 0x9285926595639582658295626598829692868632927182967283917286328296867372639562936286326532))).map Grid.toRows)
private def box12112_13_gram121_run0 : Option (Grid 12) := box12112_13_gram121_run0Rows.map Grid.ofRows
private theorem box12112_13_gram121_run0_eq : (box12112_13_gram120_left.bind (run row12112Orientation.signs 22 0x9285926595639582658295626598829692868632927182967283917286328296867372639562936286326532)) = box12112_13_gram121_run0 := by decide +kernel

private theorem box12112_13_gram121_run : box12112_13_gram120_left.bind (run row12112Orientation.signs 22 0x9285926595639582658295626598829692868632927182967283917286328296867372639562936286326532) = box12112_13_gram121_run0 :=
  box12112_13_gram121_run0_eq

def box12112_13_gram121 : Tree 12 := .close 22 0x9285926595639582658295626598829692868632927182967283917286328296867372639562936286326532
private theorem box12112_13_gram121_checked : box12112_13_gram121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram120_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram121_run (by decide +kernel)

private def box12112_13_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram120_right.bind (run row12112Orientation.signs 5 0x61308673506265326032))).map Grid.toRows)
private def box12112_13_gram122_run0 : Option (Grid 12) := box12112_13_gram122_run0Rows.map Grid.ofRows
private theorem box12112_13_gram122_run0_eq : (box12112_13_gram120_right.bind (run row12112Orientation.signs 5 0x61308673506265326032)) = box12112_13_gram122_run0 := by decide +kernel

private theorem box12112_13_gram122_run : box12112_13_gram120_right.bind (run row12112Orientation.signs 5 0x61308673506265326032) = box12112_13_gram122_run0 :=
  box12112_13_gram122_run0_eq

private def box12112_13_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram122_run0 0 0 2 8 (-136710626180801) false).map Grid.toRows)
private def box12112_13_gram122_left : Option (Grid 12) := box12112_13_gram122_leftRows.map Grid.ofRows
private theorem box12112_13_gram122_left_eq : splitChild? row12112Orientation.signs box12112_13_gram122_run0 0 0 2 8 (-136710626180801) false = box12112_13_gram122_left := by decide +kernel

private def box12112_13_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram122_run0 0 0 2 8 (-136710626180801) true).map Grid.toRows)
private def box12112_13_gram122_right : Option (Grid 12) := box12112_13_gram122_rightRows.map Grid.ofRows
private theorem box12112_13_gram122_right_eq : splitChild? row12112Orientation.signs box12112_13_gram122_run0 0 0 2 8 (-136710626180801) true = box12112_13_gram122_right := by decide +kernel

private def box12112_13_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram122_left.bind (run row12112Orientation.signs 8 0x92868692863292718296928672838632))).map Grid.toRows)
private def box12112_13_gram123_run0 : Option (Grid 12) := box12112_13_gram123_run0Rows.map Grid.ofRows
private theorem box12112_13_gram123_run0_eq : (box12112_13_gram122_left.bind (run row12112Orientation.signs 8 0x92868692863292718296928672838632)) = box12112_13_gram123_run0 := by decide +kernel

private theorem box12112_13_gram123_run : box12112_13_gram122_left.bind (run row12112Orientation.signs 8 0x92868692863292718296928672838632) = box12112_13_gram123_run0 :=
  box12112_13_gram123_run0_eq

def box12112_13_gram123 : Tree 12 := .close 8 0x92868692863292718296928672838632
private theorem box12112_13_gram123_checked : box12112_13_gram123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram122_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram123_run (by decide +kernel)

private theorem box12112_13_gram124_run : box12112_13_gram122_right.bind (run row12112Orientation.signs 0 0x0) = box12112_13_gram122_right :=
  run_from_zero row12112Orientation.signs 0 box12112_13_gram122_right

private def box12112_13_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram122_right 0 0 2 3 (63417132814232) false).map Grid.toRows)
private def box12112_13_gram124_left : Option (Grid 12) := box12112_13_gram124_leftRows.map Grid.ofRows
private theorem box12112_13_gram124_left_eq : splitChild? row12112Orientation.signs box12112_13_gram122_right 0 0 2 3 (63417132814232) false = box12112_13_gram124_left := by decide +kernel

private def box12112_13_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram122_right 0 0 2 3 (63417132814232) true).map Grid.toRows)
private def box12112_13_gram124_right : Option (Grid 12) := box12112_13_gram124_rightRows.map Grid.ofRows
private theorem box12112_13_gram124_right_eq : splitChild? row12112Orientation.signs box12112_13_gram122_right 0 0 2 3 (63417132814232) true = box12112_13_gram124_right := by decide +kernel

private def box12112_13_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram124_left.bind (run row12112Orientation.signs 4 0x9271728381322130))).map Grid.toRows)
private def box12112_13_gram125_run0 : Option (Grid 12) := box12112_13_gram125_run0Rows.map Grid.ofRows
private theorem box12112_13_gram125_run0_eq : (box12112_13_gram124_left.bind (run row12112Orientation.signs 4 0x9271728381322130)) = box12112_13_gram125_run0 := by decide +kernel

private theorem box12112_13_gram125_run : box12112_13_gram124_left.bind (run row12112Orientation.signs 4 0x9271728381322130) = box12112_13_gram125_run0 :=
  box12112_13_gram125_run0_eq

private def box12112_13_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram125_run0 0 0 3 6 (-45203326035237) false).map Grid.toRows)
private def box12112_13_gram125_left : Option (Grid 12) := box12112_13_gram125_leftRows.map Grid.ofRows
private theorem box12112_13_gram125_left_eq : splitChild? row12112Orientation.signs box12112_13_gram125_run0 0 0 3 6 (-45203326035237) false = box12112_13_gram125_left := by decide +kernel

private def box12112_13_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram125_run0 0 0 3 6 (-45203326035237) true).map Grid.toRows)
private def box12112_13_gram125_right : Option (Grid 12) := box12112_13_gram125_rightRows.map Grid.ofRows
private theorem box12112_13_gram125_right_eq : splitChild? row12112Orientation.signs box12112_13_gram125_run0 0 0 3 6 (-45203326035237) true = box12112_13_gram125_right := by decide +kernel

private def box12112_13_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram125_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532))).map Grid.toRows)
private def box12112_13_gram126_run0 : Option (Grid 12) := box12112_13_gram126_run0Rows.map Grid.ofRows
private theorem box12112_13_gram126_run0_eq : (box12112_13_gram125_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532)) = box12112_13_gram126_run0 := by decide +kernel

private theorem box12112_13_gram126_run : box12112_13_gram125_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532) = box12112_13_gram126_run0 :=
  box12112_13_gram126_run0_eq

def box12112_13_gram126 : Tree 12 := .close 7 0x8296928595639562936286326532
private theorem box12112_13_gram126_checked : box12112_13_gram126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram125_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram126_run (by decide +kernel)

private def box12112_13_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram125_right.bind (run row12112Orientation.signs 15 0x956292718673817376327132703272839183726393629062653261326032))).map Grid.toRows)
private def box12112_13_gram127_run0 : Option (Grid 12) := box12112_13_gram127_run0Rows.map Grid.ofRows
private theorem box12112_13_gram127_run0_eq : (box12112_13_gram125_right.bind (run row12112Orientation.signs 15 0x956292718673817376327132703272839183726393629062653261326032)) = box12112_13_gram127_run0 := by decide +kernel

private theorem box12112_13_gram127_run : box12112_13_gram125_right.bind (run row12112Orientation.signs 15 0x956292718673817376327132703272839183726393629062653261326032) = box12112_13_gram127_run0 :=
  box12112_13_gram127_run0_eq

private def box12112_13_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram127_run0 0 0 2 8 (-125100074796427) false).map Grid.toRows)
private def box12112_13_gram127_left : Option (Grid 12) := box12112_13_gram127_leftRows.map Grid.ofRows
private theorem box12112_13_gram127_left_eq : splitChild? row12112Orientation.signs box12112_13_gram127_run0 0 0 2 8 (-125100074796427) false = box12112_13_gram127_left := by decide +kernel

private def box12112_13_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_13_gram127_run0 0 0 2 8 (-125100074796427) true).map Grid.toRows)
private def box12112_13_gram127_right : Option (Grid 12) := box12112_13_gram127_rightRows.map Grid.ofRows
private theorem box12112_13_gram127_right_eq : splitChild? row12112Orientation.signs box12112_13_gram127_run0 0 0 2 8 (-125100074796427) true = box12112_13_gram127_right := by decide +kernel

private def box12112_13_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram127_left.bind (run row12112Orientation.signs 10 0x9276928576839562863292718296928672838632))).map Grid.toRows)
private def box12112_13_gram128_run0 : Option (Grid 12) := box12112_13_gram128_run0Rows.map Grid.ofRows
private theorem box12112_13_gram128_run0_eq : (box12112_13_gram127_left.bind (run row12112Orientation.signs 10 0x9276928576839562863292718296928672838632)) = box12112_13_gram128_run0 := by decide +kernel

private theorem box12112_13_gram128_run : box12112_13_gram127_left.bind (run row12112Orientation.signs 10 0x9276928576839562863292718296928672838632) = box12112_13_gram128_run0 :=
  box12112_13_gram128_run0_eq

def box12112_13_gram128 : Tree 12 := .close 10 0x9276928576839562863292718296928672838632
private theorem box12112_13_gram128_checked : box12112_13_gram128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram127_left = true :=
  Tree.checkToFrom_close_eq box12112_13_gram128_run (by decide +kernel)

private def box12112_13_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram127_right.bind (run row12112Orientation.signs 31 0x8643869284914391438184618690619881969286908692859183956386929082936290528032907161989586928692859563806365825382918286328132))).map Grid.toRows)
private def box12112_13_gram129_run0 : Option (Grid 12) := box12112_13_gram129_run0Rows.map Grid.ofRows
private theorem box12112_13_gram129_run0_eq : (box12112_13_gram127_right.bind (run row12112Orientation.signs 31 0x8643869284914391438184618690619881969286908692859183956386929082936290528032907161989586928692859563806365825382918286328132)) = box12112_13_gram129_run0 := by decide +kernel

private theorem box12112_13_gram129_run : box12112_13_gram127_right.bind (run row12112Orientation.signs 31 0x8643869284914391438184618690619881969286908692859183956386929082936290528032907161989586928692859563806365825382918286328132) = box12112_13_gram129_run0 :=
  box12112_13_gram129_run0_eq

def box12112_13_gram129 : Tree 12 := .close 31 0x8643869284914391438184618690619881969286908692859183956386929082936290528032907161989586928692859563806365825382918286328132
private theorem box12112_13_gram129_checked : box12112_13_gram129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram127_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram129_run (by decide +kernel)

def box12112_13_gram127 : Tree 12 := .split 15 0x956292718673817376327132703272839183726393629062653261326032 2 8 (-125100074796427) box12112_13_gram128 box12112_13_gram129
private theorem box12112_13_gram127_checked : box12112_13_gram127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram125_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram127_run box12112_13_gram127_left_eq box12112_13_gram127_right_eq box12112_13_gram128_checked box12112_13_gram129_checked

def box12112_13_gram125 : Tree 12 := .split 4 0x9271728381322130 3 6 (-45203326035237) box12112_13_gram126 box12112_13_gram127
private theorem box12112_13_gram125_checked : box12112_13_gram125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram124_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram125_run box12112_13_gram125_left_eq box12112_13_gram125_right_eq box12112_13_gram126_checked box12112_13_gram127_checked

private def box12112_13_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_13_gram124_right.bind (run row12112Orientation.signs 20 0x65939563958293825382936292716598829692869285728391839562936286326532813292712130))).map Grid.toRows)
private def box12112_13_gram130_run0 : Option (Grid 12) := box12112_13_gram130_run0Rows.map Grid.ofRows
private theorem box12112_13_gram130_run0_eq : (box12112_13_gram124_right.bind (run row12112Orientation.signs 20 0x65939563958293825382936292716598829692869285728391839562936286326532813292712130)) = box12112_13_gram130_run0 := by decide +kernel

private theorem box12112_13_gram130_run : box12112_13_gram124_right.bind (run row12112Orientation.signs 20 0x65939563958293825382936292716598829692869285728391839562936286326532813292712130) = box12112_13_gram130_run0 :=
  box12112_13_gram130_run0_eq

def box12112_13_gram130 : Tree 12 := .close 20 0x65939563958293825382936292716598829692869285728391839562936286326532813292712130
private theorem box12112_13_gram130_checked : box12112_13_gram130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram124_right = true :=
  Tree.checkToFrom_close_eq box12112_13_gram130_run (by decide +kernel)

def box12112_13_gram124 : Tree 12 := .split 0 0x0 2 3 (63417132814232) box12112_13_gram125 box12112_13_gram130
private theorem box12112_13_gram124_checked : box12112_13_gram124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram122_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram124_run box12112_13_gram124_left_eq box12112_13_gram124_right_eq box12112_13_gram125_checked box12112_13_gram130_checked

def box12112_13_gram122 : Tree 12 := .split 5 0x61308673506265326032 2 8 (-136710626180801) box12112_13_gram123 box12112_13_gram124
private theorem box12112_13_gram122_checked : box12112_13_gram122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram120_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram122_run box12112_13_gram122_left_eq box12112_13_gram122_right_eq box12112_13_gram123_checked box12112_13_gram124_checked

def box12112_13_gram120 : Tree 12 := .split 5 0x92719172728372632130 3 6 (-57183195583917) box12112_13_gram121 box12112_13_gram122
private theorem box12112_13_gram120_checked : box12112_13_gram120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram82_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram120_run box12112_13_gram120_left_eq box12112_13_gram120_right_eq box12112_13_gram121_checked box12112_13_gram122_checked

def box12112_13_gram82 : Tree 12 := .split 0 0x0 2 3 (49146459321842) box12112_13_gram83 box12112_13_gram120
private theorem box12112_13_gram82_checked : box12112_13_gram82.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram64_right = true :=
  Tree.checkToFrom_split_eq box12112_13_gram82_run box12112_13_gram82_left_eq box12112_13_gram82_right_eq box12112_13_gram83_checked box12112_13_gram120_checked

def box12112_13_gram64 : Tree 12 := .split 0 0x0 2 8 (-159931728949548) box12112_13_gram65 box12112_13_gram82
theorem box12112_13_gram64_checked : box12112_13_gram64.checkToFrom row12112Orientation.signs (fun _ => false) box12112_13_gram63_left = true :=
  Tree.checkToFrom_split_eq box12112_13_gram64_run box12112_13_gram64_left_eq box12112_13_gram64_right_eq box12112_13_gram65_checked box12112_13_gram82_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
